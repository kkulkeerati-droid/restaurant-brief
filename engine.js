// นายทองดี Ops OS engine: pure functions, no I/O, no clock, no dependencies.
// Standard ESM. Works with Node (`import`) and browsers (`<script type="module">`).
// Missing data returns 'N/A' or null with a reason. It is never turned into 0.

export const ENGINE_VERSION = '2.0';
export const NA = 'N/A';
export const TRACKED_COST_LABEL = 'ต้นทุนเฉพาะ 5 รายการที่ติดตาม';
export const INGEST_STAGES = Object.freeze([
  'Received', 'Raw', 'Staging', 'Validate', 'Reconcile', 'Atomic Publish', 'Audit Log',
]);

const COST_TOLERANCE_THB = 0.01;
const MIN_BASELINE_DAYS = 3;
const MIN_PORTION_SAMPLE = 20;
const FLOAT_EPS = 1e-9;

// ---------------------------------------------------------------------------
// Shared helpers
// ---------------------------------------------------------------------------

function roundTo(value, digits) {
  const scale = 10 ** digits;
  return (Math.sign(value) * Math.round(Math.abs(value) * scale * (1 + Number.EPSILON))) / scale || 0;
}
const round2 = (value) => roundTo(value, 2);
const round6 = (value) => roundTo(value, 6);
const sumBy = (list, pick) => list.reduce((total, entry) => total + pick(entry), 0);
const isNumber = (value) => typeof value === 'number' && Number.isFinite(value);

function requireNumber(value, name, { min = -Infinity } = {}) {
  if (!isNumber(value) || value < min) {
    throw new RangeError(`${name} must be a finite number${min > -Infinity ? ` >= ${min}` : ''}`);
  }
  return value;
}

const SHA_K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);

/** Synchronous SHA-256 (the browser's crypto.subtle is async only). Accepts a string or Uint8Array. */
export function sha256Hex(input) {
  const bytes = typeof input === 'string' ? new TextEncoder().encode(input) : input;
  const padded = new Uint8Array((((bytes.length + 8) >> 6) + 1) << 6);
  padded.set(bytes);
  padded[bytes.length] = 0x80;
  const view = new DataView(padded.buffer);
  view.setUint32(padded.length - 8, Math.floor(bytes.length / 0x20000000));
  view.setUint32(padded.length - 4, (bytes.length << 3) >>> 0);

  const state = new Uint32Array([
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
  ]);
  const w = new Uint32Array(64);
  const rotr = (x, n) => (x >>> n) | (x << (32 - n));
  for (let offset = 0; offset < padded.length; offset += 64) {
    for (let i = 0; i < 16; i += 1) w[i] = view.getUint32(offset + i * 4);
    for (let i = 16; i < 64; i += 1) {
      const s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
      const s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
      w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    let [a, b, c, d, e, f, g, h] = state;
    for (let i = 0; i < 64; i += 1) {
      const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      const t1 = (h + S1 + ((e & f) ^ (~e & g)) + SHA_K[i] + w[i]) | 0;
      const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      const t2 = (S0 + ((a & b) ^ (a & c) ^ (b & c))) | 0;
      h = g; g = f; f = e; e = (d + t1) | 0; d = c; c = b; b = a; a = (t1 + t2) | 0;
    }
    [a, b, c, d, e, f, g, h].forEach((value, i) => { state[i] += value; });
  }
  return Array.from(state, (word) => word.toString(16).padStart(8, '0')).join('');
}

// ---------------------------------------------------------------------------
// a. Ingestion
// ---------------------------------------------------------------------------

class QuarantineError extends Error {
  constructor(stage, code, detail) {
    super(detail);
    this.stage = stage;
    this.code = code;
  }
}

const WIN874_PUNCTUATION = {
  0x80: 0x20ac, 0x85: 0x2026, 0x91: 0x2018, 0x92: 0x2019, 0x93: 0x201c,
  0x94: 0x201d, 0x95: 0x2022, 0x96: 0x2013, 0x97: 0x2014, 0xa0: 0x00a0,
};

// TIS-620 is a subset of Windows-874. Returns null on any byte the code page does not define.
function decodeWindows874(bytes) {
  const out = [];
  for (const byte of bytes) {
    if (byte < 0x80) out.push(byte);
    else if ((byte >= 0xa1 && byte <= 0xda) || (byte >= 0xdf && byte <= 0xfb)) out.push(byte + 0x0d60);
    else if (WIN874_PUNCTUATION[byte]) out.push(WIN874_PUNCTUATION[byte]);
    else return null;
  }
  let text = '';
  for (let i = 0; i < out.length; i += 8192) text += String.fromCharCode(...out.slice(i, i + 8192));
  return text;
}

// A truncated UTF-8 Thai file also "decodes" as Windows-874, but into garbage like "เธเธธเนเธ".
function looksLikeDamagedUtf8(bytes) {
  let high = 0;
  let inThaiTriplets = 0;
  for (let i = 0; i < bytes.length; i += 1) {
    if (bytes[i] >= 0x80) high += 1;
    if (bytes[i] === 0xe0 && (bytes[i + 1] === 0xb8 || bytes[i + 1] === 0xb9)
      && bytes[i + 2] >= 0x80 && bytes[i + 2] <= 0xbf) inThaiTriplets += 3;
  }
  return high > 0 && inThaiTriplets / high > 0.5;
}

function decodeStrict(raw) {
  const fail = (code, detail) => { throw new QuarantineError('Staging', code, detail); };
  let text;
  let encoding;
  if (typeof raw === 'string') {
    encoding = raw.startsWith('\uFEFF') ? 'utf-8-bom' : 'utf-8';
    text = raw.replace(/^\uFEFF/, '');
  } else {
    if ((raw[0] === 0xff && raw[1] === 0xfe) || (raw[0] === 0xfe && raw[1] === 0xff)) {
      fail('unsupported_encoding', 'ไฟล์เป็น UTF-16 กรุณาบันทึกเป็น CSV UTF-8');
    }
    const hasBom = raw[0] === 0xef && raw[1] === 0xbb && raw[2] === 0xbf;
    const body = hasBom ? raw.subarray(3) : raw;
    try {
      text = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(body);
      encoding = hasBom ? 'utf-8-bom' : 'utf-8';
    } catch {
      text = hasBom || looksLikeDamagedUtf8(body) ? null : decodeWindows874(body);
      encoding = 'windows-874';
      if (text === null) fail('decode_failed', 'ถอดรหัสตัวอักษรแบบ strict ไม่ผ่าน จึงพักไฟล์ไว้');
    }
  }
  if (text.includes('\uFFFD')) fail('replacement_character', 'พบตัวอักษรเสีย U+FFFD ในไฟล์');
  if (text.includes('\u0000')) fail('binary_content', 'พบข้อมูลไบนารีในไฟล์ CSV');
  return { text, encoding };
}

function parseCsvRecords(text, delimiter) {
  const records = [];
  let record = [];
  let field = '';
  let quoted = false;
  let afterQuote = false;
  const endField = () => { record.push(field); field = ''; afterQuote = false; };
  const endRecord = () => {
    endField();
    if (record.some((cell) => cell.trim() !== '')) records.push(record);
    record = [];
  };
  for (let i = 0; i < text.length; i += 1) {
    const char = text[i];
    if (quoted) {
      if (char !== '"') field += char;
      else if (text[i + 1] === '"') { field += '"'; i += 1; } else { quoted = false; afterQuote = true; }
    } else if (char === '"' && field === '' && !afterQuote) quoted = true;
    else if (char === delimiter) endField();
    else if (char === '\n' || char === '\r') {
      if (char === '\r' && text[i + 1] === '\n') i += 1;
      endRecord();
    } else if (afterQuote && char.trim() !== '') {
      throw new QuarantineError('Staging', 'malformed_csv', 'มีตัวอักษรต่อท้ายเครื่องหมายคำพูด');
    } else if (!afterQuote) field += char;
  }
  if (quoted) throw new QuarantineError('Staging', 'malformed_csv', 'เครื่องหมายคำพูดเปิดแล้วไม่ปิด');
  if (field !== '' || record.length > 0) endRecord();
  return records;
}

const THAI_MONTHS = [
  ['ม.ค.', 'มกราคม'], ['ก.พ.', 'กุมภาพันธ์'], ['มี.ค.', 'มีนาคม'], ['เม.ย.', 'เมษายน'],
  ['พ.ค.', 'พฤษภาคม'], ['มิ.ย.', 'มิถุนายน'], ['ก.ค.', 'กรกฎาคม'], ['ส.ค.', 'สิงหาคม'],
  ['ก.ย.', 'กันยายน'], ['ต.ค.', 'ตุลาคม'], ['พ.ย.', 'พฤศจิกายน'], ['ธ.ค.', 'ธันวาคม'],
];

/**
 * Convert one Thai or Gregorian date to ISO (CE) exactly once.
 * Years >= 2400 are Buddhist Era; 1900-2199 are CE; anything else is rejected.
 * options.dateFormat: 'DMY' | 'MDY' | 'YMD'. Without it, 01/02/2569 is ambiguous and rejected.
 * options.calendar: 'BE' | 'CE' makes any other era an error.
 */
export function convertThaiDate(value, options = {}) {
  const originalDate = String(value ?? '');
  const fail = (reason) => ({ ok: false, isoDate: null, originalDate, reason });
  let text = originalDate.trim()
    .replace(/[๐-๙]/g, (digit) => String(digit.charCodeAt(0) - 0x0e50))
    .replace(/พ\.\s?ศ\.|ค\.\s?ศ\./g, ' ').replace(/\s+/g, ' ').trim();

  let time = '';
  const timeMatch = text.match(/[ T](\d{1,2}):(\d{2})(?::(\d{2}))?$/);
  if (timeMatch) {
    const [, hour, minute, second = '00'] = timeMatch;
    if (+hour > 23 || +minute > 59 || +second > 59) return fail('invalid_time');
    time = `T${hour.padStart(2, '0')}:${minute}:${second}`;
    text = text.slice(0, timeMatch.index).trim();
  }

  let year;
  let month;
  let day;
  let match;
  if (/^\d{4}$/.test(text)) return fail('year_only');
  if ((match = text.match(/^(\d{4})[-/.](\d{1,2})[-/.](\d{1,2})$/))) {
    if (options.dateFormat && options.dateFormat !== 'YMD') return fail('format_mismatch');
    [year, month, day] = match.slice(1).map(Number);
  } else if ((match = text.match(/^(\d{1,2})\s?[-/.]\s?(\d{1,2})\s?[-/.]\s?(\d{4})$/))) {
    const [first, second] = [Number(match[1]), Number(match[2])];
    year = Number(match[3]);
    if (options.dateFormat === 'YMD') return fail('format_mismatch');
    if (options.dateFormat === 'MDY') [month, day] = [first, second];
    else if (options.dateFormat === 'DMY' || first > 12) [day, month] = [first, second];
    else if (first === second) [day, month] = [first, second];
    else return fail('ambiguous_day_month');
  } else if ((match = text.match(/^(\d{1,2}) ?([^\d\s]+) ?(\d{4})$/))) {
    const index = THAI_MONTHS.findIndex((names) => names.includes(match[2]));
    if (index < 0) return fail('unrecognized_date');
    [day, month, year] = [Number(match[1]), index + 1, Number(match[3])];
  } else return fail(/^\d{1,2}[-/.]\d{1,2}[-/.]\d{2}$/.test(text) ? 'two_digit_year' : 'unrecognized_date');

  const era = year >= 2400 && year <= 2742 ? 'BE' : year >= 1900 && year < 2200 ? 'CE' : null;
  if (!era) return fail('year_out_of_range');
  if (options.calendar && options.calendar !== era) return fail('calendar_mismatch');
  if (era === 'BE') year -= 543;

  const check = new Date(Date.UTC(year, month - 1, day));
  if (check.getUTCMonth() !== month - 1 || check.getUTCDate() !== day) return fail('invalid_calendar_date');
  const isoDate = check.toISOString().slice(0, 10);
  return { ok: true, isoDate, isoDateTime: time ? isoDate + time : null, originalDate, era, reason: null };
}

const MICRO = 1000000n;

// Exact decimal text -> BigInt micro-units, so money totals never drift. Returns null if invalid.
function toMicro(text) {
  if (!/^-?(\d+|\d{1,3}(,\d{3})+)(\.\d{1,6})?$/.test(text)) return null;
  const negative = text.startsWith('-');
  const [whole, fraction = ''] = text.replace(/[-,]/g, '').split('.');
  const micro = BigInt(whole) * MICRO + BigInt(fraction.padEnd(6, '0'));
  return negative ? -micro : micro;
}
const microToNumber = (micro) => Number(micro) / 1e6;
const controlToMicro = (value) => (isNumber(value) ? toMicro(value.toFixed(6)) : toMicro(String(value)));

function addDays(isoDate, days) {
  return new Date(Date.parse(`${isoDate}T00:00:00Z`) + days * 86400000).toISOString().slice(0, 10);
}

function datesBetween(start, end) {
  const dates = [];
  for (let date = start; date <= end; date = addDays(date, 1)) dates.push(date);
  return dates;
}

const DEFAULT_TOTAL_MARKERS = ['รวม', 'รวมทั้งสิ้น', 'รวมทั้งหมด', 'ยอดรวม', 'total', 'grand total', 'subtotal'];

/**
 * Validate one CSV report against its template. It does not write anywhere: a passing file gets
 * status 'ready_to_publish' and a publishPlan that the caller must apply in ONE DB transaction.
 *
 * status: 'ready_to_publish' | 'awaiting_reconciliation' | 'duplicate' | 'quarantined'
 *
 * options (one template per source report):
 *   delimiter, requiredHeaders[], dateColumns[] (first = business date), dateFormat, calendar,
 *   numericColumns[], branchColumn, billColumn, businessKey[], metadataColumns[] (not hashed),
 *   totalRowMarkers[], coverageStart, coverageEnd, closedDates[], branchScope[],
 *   reportMode 'snapshot'|'delta', templateVersion, revision, receivedAt, maxBytes, maxRows,
 *   controlTotals { rowCount, billCount, sums: {col: n}, byGroup: {keys: [], column, totals: {'a|b': n}} },
 *   knownSha256[], knownSemanticHashes[] (hashes that are live now, not superseded ones)
 */
export function parseAndNormalizeCsv(rawTextOrBytes, options = {}) {
  const {
    delimiter = ',', requiredHeaders = [], dateColumns = [], numericColumns = [], branchColumn = null,
    billColumn = null, businessKey = [], metadataColumns = [], totalRowMarkers = DEFAULT_TOTAL_MARKERS,
    coverageStart = null, coverageEnd = null, closedDates = [], branchScope = [], reportMode = 'snapshot',
    templateVersion = null, revision = 1, receivedAt = null, maxBytes = 20 * 1024 * 1024, maxRows = 200000,
    controlTotals = null, knownSha256 = [], knownSemanticHashes = [],
  } = options;

  const trace = INGEST_STAGES.map((stage) => ({ stage, status: 'skipped', detail: null }));
  const mark = (stage, status, detail = null) => {
    Object.assign(trace[INGEST_STAGES.indexOf(stage)], { status, detail });
  };
  const result = {
    status: null, publishable: false, quarantined: null, encoding: null, sha256: null, semanticHash: null,
    rowCount: null, rows: [], totalRows: [], computedTotals: null, missingControls: [],
    coverage: { start: coverageStart, end: coverageEnd, missing: [] },
    publishPlan: null, trace, audit: null,
  };
  const finish = (status) => {
    result.status = status;
    result.publishable = status === 'ready_to_publish';
    if (!result.publishable) result.publishPlan = null;
    result.audit = {
      engineVersion: ENGINE_VERSION, receivedAt, status, reason: result.quarantined?.code ?? null,
      sha256: result.sha256, semanticHash: result.semanticHash, rowCount: result.rowCount,
      reportMode, templateVersion, revision, coverageStart, coverageEnd, branchScope,
    };
    mark('Audit Log', 'passed', `บันทึกผล: ${status}`);
    return result;
  };

  try {
    // Received + Raw
    const raw = rawTextOrBytes instanceof ArrayBuffer ? new Uint8Array(rawTextOrBytes) : rawTextOrBytes;
    if (typeof raw !== 'string' && !(raw instanceof Uint8Array)) {
      throw new QuarantineError('Received', 'unsupported_input', 'รองรับเฉพาะข้อความหรือไบต์');
    }
    const bytes = typeof raw === 'string' ? new TextEncoder().encode(raw) : raw;
    if (bytes.length === 0) throw new QuarantineError('Received', 'empty_file', 'ไฟล์ว่าง');
    if (bytes.length > maxBytes) throw new QuarantineError('Received', 'file_too_large', 'ไฟล์ใหญ่เกินกำหนด');
    mark('Received', 'passed', `${bytes.length} bytes`);
    result.sha256 = sha256Hex(bytes);
    mark('Raw', 'passed', result.sha256);
    if (knownSha256.includes(result.sha256)) {
      mark('Staging', 'skipped', 'ไฟล์เดิมทุกไบต์ ไม่นำเข้าซ้ำ');
      return finish('duplicate');
    }

    // Staging
    const { text, encoding } = decodeStrict(raw);
    result.encoding = encoding;
    const records = parseCsvRecords(text, delimiter)
      .map((cells) => cells.map((cell) => cell.normalize('NFC').replace(/[\u200B\uFEFF]/g, '').trim()));
    if (records.length === 0) throw new QuarantineError('Staging', 'empty_file', 'ไม่มีข้อมูลในไฟล์');
    if (records.length - 1 > maxRows) throw new QuarantineError('Staging', 'too_many_rows', 'จำนวนแถวเกินกำหนด');
    mark('Staging', 'passed', `${encoding}, ${records.length - 1} แถว`);

    // Validate
    const invalid = (code, detail) => { throw new QuarantineError('Validate', code, detail); };
    if (!['snapshot', 'delta'].includes(reportMode)) invalid('invalid_report_mode', String(reportMode));
    const [headers, ...body] = records;
    if (new Set(headers).size !== headers.length) invalid('duplicate_header', 'ชื่อคอลัมน์ซ้ำกัน');
    const needed = new Set([...requiredHeaders, ...dateColumns, ...numericColumns, ...businessKey,
      ...[branchColumn, billColumn].filter(Boolean)]);
    const missingHeaders = [...needed].filter((name) => !headers.includes(name));
    if (missingHeaders.length > 0) invalid('missing_headers', `ไม่พบคอลัมน์: ${missingHeaders.join(', ')}`);

    const markers = new Set(totalRowMarkers.map((marker) => marker.toLowerCase()));
    const parsed = [];
    body.forEach((cells, index) => {
      const line = index + 2;
      if (cells.length !== headers.length) {
        invalid('column_count_mismatch', `แถว ${line} มี ${cells.length} คอลัมน์ ต้องมี ${headers.length}`);
      }
      const source = Object.fromEntries(headers.map((name, i) => [name, cells[i]]));
      if (markers.has(cells[0].toLowerCase())) { result.totalRows.push(source); return; }

      const data = { ...source };
      const micro = {};
      const canonical = { ...source };
      const originalDates = {};
      for (const column of dateColumns) {
        const date = convertThaiDate(source[column], options);
        if (!date.ok) invalid('invalid_date', `แถว ${line} "${source[column]}": ${date.reason}`);
        data[column] = date.isoDateTime ?? date.isoDate;
        canonical[column] = data[column];
        originalDates[column] = date.originalDate;
      }
      for (const column of numericColumns) {
        const value = toMicro(source[column]);
        if (value === null) invalid('invalid_number', `แถว ${line} คอลัมน์ ${column}: "${source[column]}"`);
        micro[column] = value;
        canonical[column] = value.toString();
        data[column] = microToNumber(value);
      }
      for (const column of [branchColumn, billColumn, ...businessKey].filter(Boolean)) {
        if (source[column] === '') invalid('missing_key_value', `แถว ${line} ไม่มีค่า ${column}`);
      }
      parsed.push({ line, data, micro, canonical, originalDates });
    });
    if (parsed.length === 0) invalid('no_data_rows', 'มีหัวตารางแต่ไม่มีข้อมูล');

    if (businessKey.length > 0) {
      const seen = new Set();
      for (const row of parsed) {
        const key = JSON.stringify(businessKey.map((column) => row.canonical[column]));
        if (seen.has(key)) invalid('duplicate_business_key', `แถว ${row.line} ซ้ำ: ${key}`);
        seen.add(key);
      }
    }

    const dateColumn = dateColumns[0] ?? null;
    const dateOf = (row) => row.data[dateColumn].slice(0, 10);
    if (branchColumn && branchScope.length > 0) {
      const outside = parsed.find((row) => !branchScope.includes(row.data[branchColumn]));
      if (outside) invalid('branch_out_of_scope', `แถว ${outside.line}: ${outside.data[branchColumn]}`);
    }
    if (dateColumn && coverageStart && coverageEnd) {
      if (coverageStart > coverageEnd) invalid('invalid_coverage', 'วันเริ่มอยู่หลังวันจบ');
      const outside = parsed.find((row) => dateOf(row) < coverageStart || dateOf(row) > coverageEnd);
      if (outside) invalid('date_out_of_coverage', `แถว ${outside.line}: ${dateOf(outside)}`);
      const scopes = branchColumn && branchScope.length > 0 ? branchScope : [null];
      const present = new Set(parsed.map((row) => `${scopes[0] === null ? '' : row.data[branchColumn]}|${dateOf(row)}`));
      for (const branch of scopes) {
        for (const date of datesBetween(coverageStart, coverageEnd)) {
          if (!closedDates.includes(date) && !present.has(`${branch ?? ''}|${date}`)) {
            result.coverage.missing.push({ branch, date });
          }
        }
      }
      if (result.coverage.missing.length > 0) {
        const { branch, date } = result.coverage.missing[0];
        invalid('coverage_gap', `ข้อมูลขาด ${result.coverage.missing.length} วัน เริ่มที่ ${branch ?? ''} ${date}`.replace('  ', ' '));
      }
    }
    mark('Validate', 'passed', `${parsed.length} แถวผ่าน`);

    // The hash ignores row order, column order, metadata columns, date era and number formatting.
    const hashed = headers.filter((name) => !metadataColumns.includes(name)).sort();
    result.semanticHash = sha256Hex(JSON.stringify([
      hashed, parsed.map((row) => JSON.stringify(hashed.map((name) => row.canonical[name]))).sort(),
    ]));
    result.rowCount = parsed.length;
    if (knownSemanticHashes.includes(result.semanticHash)) {
      mark('Reconcile', 'skipped', 'ข้อมูลธุรกิจชุดเดิม แม้ไฟล์ต่างกัน ไม่นำเข้าซ้ำ');
      return finish('duplicate');
    }

    // Reconcile
    const mismatch = (detail) => { throw new QuarantineError('Reconcile', 'control_total_mismatch', detail); };
    const sumMicro = (rows, column) => rows.reduce((total, row) => total + row.micro[column], 0n);
    const billKey = (row) => JSON.stringify([
      branchColumn ? row.data[branchColumn] : null, dateColumn ? dateOf(row) : null, row.data[billColumn]]);
    const billCount = billColumn ? new Set(parsed.map(billKey)).size : null;
    result.computedTotals = {
      rowCount: parsed.length,
      billCount,
      sums: Object.fromEntries(numericColumns.map((column) => [column, microToNumber(sumMicro(parsed, column))])),
      byGroup: null,
    };

    const controls = controlTotals ?? {};
    const hasEntries = (value) => value && Object.keys(value).length > 0;
    if (controls.rowCount == null) result.missingControls.push('rowCount');
    else if (controls.rowCount !== parsed.length) mismatch(`จำนวนแถว ${parsed.length} ต้องเป็น ${controls.rowCount}`);
    if (billColumn) {
      if (controls.billCount == null) result.missingControls.push('billCount');
      else if (controls.billCount !== billCount) mismatch(`จำนวนบิล ${billCount} ต้องเป็น ${controls.billCount}`);
    }
    if (!hasEntries(controls.sums)) result.missingControls.push('sums');
    for (const [column, expected] of Object.entries(controls.sums ?? {})) {
      if (!numericColumns.includes(column)) mismatch(`ไม่มีคอลัมน์ตัวเลข ${column}`);
      const actual = sumMicro(parsed, column);
      if (actual !== controlToMicro(expected)) mismatch(`${column} รวม ${microToNumber(actual)} ต้องเป็น ${expected}`);
    }
    if (!hasEntries(controls.byGroup?.totals)) result.missingControls.push('byGroup');
    else {
      const { keys, column, totals } = controls.byGroup;
      if (!numericColumns.includes(column) || keys.some((key) => !headers.includes(key))) {
        mismatch('นิยามยอดแยกกลุ่มไม่ตรงกับคอลัมน์ในไฟล์');
      }
      const groups = {};
      for (const row of parsed) {
        const key = keys.map((name) => (name === dateColumn ? dateOf(row) : row.data[name])).join('|');
        groups[key] = (groups[key] ?? 0n) + row.micro[column];
      }
      result.computedTotals.byGroup = Object.fromEntries(
        Object.entries(groups).map(([key, value]) => [key, microToNumber(value)]));
      for (const key of new Set([...Object.keys(groups), ...Object.keys(totals)])) {
        if (groups[key] === undefined || totals[key] === undefined || groups[key] !== controlToMicro(totals[key])) {
          mismatch(`ยอดกลุ่ม ${key} ได้ ${key in groups ? microToNumber(groups[key]) : 'ไม่มีข้อมูล'} ต้องเป็น ${totals[key] ?? 'ไม่มีกลุ่มนี้'}`);
        }
      }
    }
    if (!dateColumn || !coverageStart || !coverageEnd) result.missingControls.push('coverage');
    if (branchScope.length === 0) result.missingControls.push('branchScope');
    if (!templateVersion) result.missingControls.push('templateVersion');

    result.rows = parsed.map((row) => ({
      ...row.data, originalDate: dateColumn ? row.originalDates[dateColumn] : null, originalDates: row.originalDates,
    }));
    if (result.missingControls.length > 0) {
      mark('Reconcile', 'pending', `ยังพิสูจน์ไม่ครบ: ${result.missingControls.join(', ')}`);
      return finish('awaiting_reconciliation');
    }
    mark('Reconcile', 'passed', 'จำนวนแถว ยอดเงิน และยอดแยกกลุ่มตรง');
    result.publishPlan = {
      transaction: 'all_or_nothing', reportMode, revision,
      // Only a snapshot may replace what it covers. A delta must upsert by business key.
      replaceScope: reportMode === 'snapshot' ? { branchScope, coverageStart, coverageEnd } : null,
      upsertKey: businessKey, rowCount: parsed.length,
    };
    mark('Atomic Publish', 'pending', 'พร้อมเผยแพร่ทั้งชุดใน transaction เดียว');
    return finish('ready_to_publish');
  } catch (error) {
    if (!(error instanceof QuarantineError)) throw error;
    mark(error.stage, 'failed', error.message);
    result.rows = [];
    result.quarantined = { stage: error.stage, code: error.code, reason: error.message };
    return finish('quarantined');
  }
}

// ---------------------------------------------------------------------------
// b. Production batch
// ---------------------------------------------------------------------------

/**
 * batch = { batchId,
 *   inputs:  [{ name, qty, unit, costThb }],
 *   outputs: [{ name, qty, unit, targetQty, allocatedCostThb? }],
 *   losses:  [{ stage, qty, reason, recognizedCostThb? }] }
 * Without allocatedCostThb on any output, the remaining cost is spread by output quantity.
 */
export function computeProductionBatch(batch) {
  const { inputs = [], outputs = [], losses = [] } = batch;
  if (inputs.length === 0 || outputs.length === 0) throw new RangeError('batch needs inputs and outputs');
  inputs.forEach((row, i) => {
    requireNumber(row.qty, `inputs[${i}].qty`, { min: 0 });
    requireNumber(row.costThb, `inputs[${i}].costThb`, { min: 0 });
  });
  outputs.forEach((row, i) => {
    requireNumber(row.qty, `outputs[${i}].qty`, { min: 0 });
    if (row.targetQty != null) requireNumber(row.targetQty, `outputs[${i}].targetQty`, { min: 0 });
  });
  losses.forEach((row, i) => {
    requireNumber(row.qty, `losses[${i}].qty`, { min: 0 });
    requireNumber(row.recognizedCostThb ?? 0, `losses[${i}].recognizedCostThb`, { min: 0 });
  });

  const totalInputCost = round2(sumBy(inputs, (row) => row.costThb));
  const recognizedLossCost = round2(sumBy(losses, (row) => row.recognizedCostThb ?? 0));
  const totalInputQty = round6(sumBy(inputs, (row) => row.qty));
  const totalOutputQty = round6(sumBy(outputs, (row) => row.qty));

  const givenCosts = outputs.filter((row) => row.allocatedCostThb != null).length;
  if (givenCosts > 0 && givenCosts < outputs.length) {
    throw new RangeError('allocatedCostThb must be set on every output or on none');
  }
  let allocated;
  if (givenCosts > 0) {
    allocated = outputs.map((row, i) => requireNumber(row.allocatedCostThb, `outputs[${i}].allocatedCostThb`, { min: 0 }));
  } else {
    const remaining = Math.max(0, totalInputCost - recognizedLossCost);
    allocated = outputs.map((row) => (totalOutputQty > 0 ? round2((remaining * row.qty) / totalOutputQty) : 0));
    // Put the satang left over from rounding on the largest output.
    if (totalOutputQty > 0) {
      const largest = outputs.reduce((best, row, i) => (row.qty > outputs[best].qty ? i : best), 0);
      allocated[largest] = round2(allocated[largest] + remaining - sumBy(allocated, (cost) => cost));
    }
  }
  const totalOutputCost = round2(sumBy(allocated, (cost) => cost));
  const costDifferenceThb = round2(totalInputCost - totalOutputCost - recognizedLossCost);
  const costBalanced = Math.abs(costDifferenceThb) <= COST_TOLERANCE_THB + FLOAT_EPS;

  const units = new Set([...inputs, ...outputs].map((row) => row.unit));
  const sameUnit = units.size === 1;
  const hasTargets = outputs.every((row) => row.targetQty > 0);
  const totalTargetQty = hasTargets ? round6(sumBy(outputs, (row) => row.targetQty)) : null;

  // One blended unit cost only makes sense when the batch makes one product.
  const single = outputs.length === 1 && totalOutputQty > 0;
  const actualRaw = single ? totalOutputCost / totalOutputQty : null;
  const standardRaw = single && hasTargets ? totalInputCost / totalTargetQty : null;
  const yieldVarianceThb = standardRaw === null ? null : round2((totalTargetQty - totalOutputQty) * standardRaw);

  return {
    batchId: batch.batchId ?? null,
    status: costBalanced ? 'balanced' : 'unbalanced',
    costBalanced,
    costDifferenceThb,
    totalInputCost,
    totalOutputCost,
    recognizedLossCost,
    totalInputQty,
    totalOutputQty,
    totalTargetQty,
    physicalYieldPct: sameUnit && totalInputQty > 0 ? round2((totalOutputQty / totalInputQty) * 100) : null,
    targetAchievementPct: hasTargets && new Set(outputs.map((row) => row.unit)).size === 1
      ? round2((totalOutputQty / totalTargetQty) * 100) : null,
    actualUnitCostThb: actualRaw === null ? null : round2(actualRaw),
    standardUnitCostThb: standardRaw === null ? null : round2(standardRaw),
    yieldVarianceThb,
    // Two separate views of the same money. Use one or the other, never a mix.
    costViews: {
      actual: { totalThb: round2(totalOutputCost + recognizedLossCost), yieldLossIncludedInUnitCost: true },
      standard: standardRaw === null ? null : {
        outputAtStandardThb: round2(totalOutputQty * standardRaw),
        yieldVarianceThb,
        totalThb: round2(totalOutputQty * standardRaw + (totalTargetQty - totalOutputQty) * standardRaw),
      },
    },
    outputs: outputs.map((row, i) => ({
      ...row, allocatedCostThb: allocated[i], actualUnitCostThb: row.qty > 0 ? round2(allocated[i] / row.qty) : null,
    })),
  };
}

// ---------------------------------------------------------------------------
// c. Moving weighted average (one item, one location)
// ---------------------------------------------------------------------------

/** Net receipt may be negative (supplier return). unitCostThb is null when it cannot be defined. */
export function computeMovingWeightedAverage(openingQty, openingValue, netReceiptQty, netReceiptValue) {
  requireNumber(openingQty, 'openingQty');
  requireNumber(openingValue, 'openingValue');
  requireNumber(netReceiptQty, 'netReceiptQty');
  requireNumber(netReceiptValue, 'netReceiptValue');
  const qty = round6(openingQty + netReceiptQty);
  const valueThb = round6(openingValue + netReceiptValue);
  let status = 'ok';
  if (qty < 0) status = 'negative_stock';
  else if (qty === 0) status = valueThb === 0 ? 'zero_stock' : 'value_without_stock';
  else if (valueThb < 0) status = 'negative_value';
  const unitCostRaw = status === 'ok' ? (openingValue + netReceiptValue) / (openingQty + netReceiptQty) : null;
  return { status, qty, valueThb: round2(valueThb), unitCostRaw, unitCostThb: unitCostRaw === null ? null : round2(unitCostRaw) };
}

// ---------------------------------------------------------------------------
// d. One-lot reconciliation
// ---------------------------------------------------------------------------

const RECON_REQUIRED = {
  receipt: ['deliveredQty', 'acceptedQty', 'rejectedQty'],
  kitchen: ['openingQty', 'processInputQty', 'processOutputQty', 'recordedWasteQty', 'shippedQty', 'closingQty'],
  transfer: ['receivedQty', 'returnedQty'],
  branch: ['openingQty', 'closingQty', 'recordedWasteQty', 'staffMealQty'],
  uncertainty: ['kitchenQty', 'transferQty', 'openingCountQty', 'closingCountQty', 'perPortionQty'],
};

/**
 * Follow one lot: GR -> central kitchen -> transfer -> branch stock -> POS usage -> portion sample.
 * All quantities are in the item's base unit. See DEMO_DATASET.trackedItems for the shape.
 * usage: [{ menu, preparedQty, unverifiedPreparedQty?, standardQtyPerPortion,
 *           sample?: { size, avgQtyPerPortion } }]
 * A positive gap means stock is short. The result never says who or what caused it.
 */
export function reconcileTrackedItem(itemSpec) {
  const missingFields = [];
  for (const [section, fields] of Object.entries(RECON_REQUIRED)) {
    for (const field of fields) {
      const value = itemSpec[section]?.[field];
      if (value == null) missingFields.push(`${section}.${field}`);
      else requireNumber(value, `${section}.${field}`, { min: 0 });
    }
  }
  if (itemSpec.unitCostThb == null) missingFields.push('unitCostThb');
  else requireNumber(itemSpec.unitCostThb, 'unitCostThb', { min: 0 });
  if (!itemSpec.usage?.length) missingFields.push('usage');
  (itemSpec.usage ?? []).forEach((line, i) => {
    for (const field of ['preparedQty', 'standardQtyPerPortion']) {
      if (line[field] == null) missingFields.push(`usage[${i}].${field}`);
      else requireNumber(line[field], `usage[${i}].${field}`, { min: 0 });
    }
    requireNumber(line.unverifiedPreparedQty ?? 0, `usage[${i}].unverifiedPreparedQty`, { min: 0 });
    if (line.sample) {
      requireNumber(line.sample.size, `usage[${i}].sample.size`, { min: 0 });
      requireNumber(line.sample.avgQtyPerPortion, `usage[${i}].sample.avgQtyPerPortion`, { min: 0 });
    }
  });

  const base = {
    itemId: itemSpec.itemId ?? null, name: itemSpec.name ?? null, lotNo: itemSpec.lotNo ?? null,
    unit: itemSpec.unit ?? null, metricLabel: TRACKED_COST_LABEL, engineVersion: ENGINE_VERSION,
  };
  if (missingFields.length > 0) {
    return {
      ...base, status: 'unexplained_review', dataComplete: false, missingFields, stages: null, quantities: null,
      impactThb: null, message: 'ข้อมูลไม่ครบ จึงระงับตัวเลขไว้ก่อน (ไม่ได้แปลว่าของขาด)',
    };
  }

  const { receipt, kitchen, transfer, branch, usage, uncertainty, unitCostThb } = itemSpec;
  // Items that are trimmed in the kitchen cost less per kg before processing.
  const kitchenUnitCost = requireNumber(itemSpec.kitchenUnitCostThb ?? unitCostThb, 'kitchenUnitCostThb', { min: 0 });

  const receiptGap = round6(receipt.deliveredQty - receipt.acceptedQty - receipt.rejectedQty);
  const kitchenExpectedClosing = round6(kitchen.openingQty + receipt.acceptedQty - kitchen.processInputQty
    + kitchen.processOutputQty - kitchen.recordedWasteQty - kitchen.shippedQty);
  const kitchenGap = round6(kitchenExpectedClosing - kitchen.closingQty);
  const transferGap = round6(kitchen.shippedQty - transfer.receivedQty - transfer.returnedQty);

  const actualUsage = round6(branch.openingQty + transfer.receivedQty - branch.closingQty);
  const theoreticalUsage = round6(sumBy(usage, (line) => line.preparedQty * line.standardQtyPerPortion));
  const branchVariance = round6(actualUsage - theoreticalUsage - branch.recordedWasteQty - branch.staffMealQty);

  // Only a big enough weighing sample may explain variance. A small one is reported but not used.
  const weighed = usage.filter((line) => line.sample);
  const usable = weighed.filter((line) => line.sample.size >= MIN_PORTION_SAMPLE);
  const overPortion = round6(sumBy(usable,
    (line) => line.preparedQty * (line.sample.avgQtyPerPortion - line.standardQtyPerPortion)));
  const unexplained = round6(branchVariance - overPortion);
  const branchUncertainty = round6(uncertainty.openingCountQty + uncertainty.closingCountQty
    + sumBy(usage, (line) => line.preparedQty * uncertainty.perPortionQty
      + (line.unverifiedPreparedQty ?? 0) * line.standardQtyPerPortion));

  const stage = (name, gapQty, uncertaintyQty, unitCost) => ({
    stage: name, gapQty, uncertaintyQty, gapThb: round2(gapQty * unitCost),
    uncertaintyThb: round2(uncertaintyQty * unitCost),
    withinUncertainty: Math.abs(gapQty) <= uncertaintyQty + FLOAT_EPS,
  });
  const stages = [
    stage('goods_receipt', receiptGap, 0, kitchenUnitCost),
    stage('central_kitchen', kitchenGap, uncertainty.kitchenQty, unitCostThb),
    stage('branch_transfer', transferGap, uncertainty.transferQty, unitCostThb),
    stage('branch_usage', unexplained, branchUncertainty, unitCostThb),
  ];

  let status = 'ok';
  if (stages.some((entry) => !entry.withinUncertainty)) status = 'unexplained_review';
  else if (overPortion > branchUncertainty + FLOAT_EPS) status = 'check_portion';
  const messages = {
    ok: 'ส่วนต่างอยู่ในช่วงคลาดเคลื่อนของการนับและการชั่ง',
    check_portion: 'ผลสุ่มชั่งต่อจานเกินสูตร ควรตรวจปริมาณต่อจาน',
    unexplained_review: 'มีส่วนต่างที่ยังอธิบายไม่ได้ ควรตรวจเอกสาร การนับ และสูตรอีกครั้ง',
  };

  return {
    ...base, status, dataComplete: true, missingFields: [], stages,
    quantities: {
      kitchenExpectedClosing,
      processLoss: round6(kitchen.processInputQty - kitchen.processOutputQty),
      actualUsage, theoreticalUsage, recordedWaste: branch.recordedWasteQty, staffMeal: branch.staffMealQty,
      branchVariance, overPortion, unexplained, uncertainty: branchUncertainty,
    },
    impactThb: {
      trackedUsageCost: round2(actualUsage * unitCostThb),
      theoreticalCost: round2(theoreticalUsage * unitCostThb),
      branchVariance: round2(branchVariance * unitCostThb),
      overPortion: round2(overPortion * unitCostThb),
      unexplained: round2(unexplained * unitCostThb),
      uncertainty: round2(branchUncertainty * unitCostThb),
    },
    portionSampleSufficient: weighed.length > 0 && usable.length === weighed.length,
    message: messages[status],
  };
}

// ---------------------------------------------------------------------------
// e. Same-hour pace
// ---------------------------------------------------------------------------

// Sum hours [from, to). Returns null if any hour is absent, so a gap can never look like zero sales.
function sumHours(day, from, to) {
  if (!Number.isInteger(from) || !Number.isInteger(to) || to <= from) return null;
  let total = 0;
  for (let hour = from; hour < to; hour += 1) {
    const sales = day?.hourly?.[hour];
    if (!isNumber(sales)) return null;
    total += sales;
  }
  return round2(total);
}

/**
 * todayCumulative = { date, openHour, hourly: { 10: 3000, 11: 6000 } }
 * historyDays     = [{ date, dayType, openHour, closeHour, hourly }]
 * Hour h means [h:00, h+1:00) Asia/Bangkok, so cutoffHour 12 includes 11:59:59 but not 12:00:00.
 * Hours 24-29 are after midnight in the same business date.
 */
export function computeSameHourPace(todayCumulative, cutoffHour, historyDays = []) {
  const today = todayCumulative;
  const result = {
    status: NA, reasons: [], cutoffHour, salesToCutoff: NA, vsYesterdayPct: NA, vs4WeekPct: NA,
    forecastFullDay: NA, foodStoryMisleadingPct: NA, baselineAverage: NA, baselineDayCount: 0,
    baselineMethod: null, excludedDays: [],
  };
  const stop = (reason) => { result.reasons.push(reason); return result; };
  if (!today || !/^\d{4}-\d{2}-\d{2}$/.test(today.date ?? '')) return stop('today_date_missing');
  if (!Number.isInteger(cutoffHour) || !Number.isInteger(today.openHour) || cutoffHour <= today.openHour
    || cutoffHour > 30) return stop('invalid_cutoff');
  if (new Set(historyDays.map((day) => day.date)).size !== historyDays.length) return stop('duplicate_history_date');

  const sales = sumHours(today, today.openHour, cutoffHour);
  if (sales === null) return stop('today_coverage_incomplete');
  result.salesToCutoff = sales;

  const pctChange = (value, reference) => round2(((value - reference) / reference) * 100);
  const yesterdayDate = addDays(today.date, -1);
  const windowStart = addDays(today.date, -28);
  const baseline = [];
  for (const day of historyDays) {
    if (!(day.date >= windowStart && day.date < today.date)) continue;
    const dayType = day.dayType ?? 'unknown';
    const toCutoff = sumHours(day, day.openHour, cutoffHour);
    const fullDay = sumHours(day, day.openHour, day.closeHour);
    let reason = null;
    if (dayType !== 'normal') reason = `day_type_${dayType}`;
    else if (day.openHour !== today.openHour) reason = 'different_open_hour';
    else if (toCutoff === null) reason = 'coverage_incomplete_to_cutoff';
    else if (toCutoff <= 0) reason = 'non_positive_base';

    if (day.date === yesterdayDate) {
      // The misleading number other reports show: today so far against yesterday's FULL day.
      if (fullDay > 0) result.foodStoryMisleadingPct = pctChange(sales, fullDay);
      if (reason) result.reasons.push(`yesterday_${reason}`);
      else result.vsYesterdayPct = pctChange(sales, toCutoff);
    }
    if (!reason && fullDay === null) reason = 'coverage_incomplete_full_day';
    if (!reason && (cutoffHour > day.closeHour || fullDay < toCutoff)) reason = 'invalid_cumulative_share';
    if (reason) result.excludedDays.push({ date: day.date, reason });
    else baseline.push({ date: day.date, toCutoff, fullDay });
  }
  if (!historyDays.some((day) => day.date === yesterdayDate)) result.reasons.push('yesterday_missing');

  // Same weekday is the fairest comparison. Fall back to all normal days if there are too few.
  const weekday = (date) => new Date(`${date}T00:00:00Z`).getUTCDay();
  const sameWeekday = baseline.filter((day) => weekday(day.date) === weekday(today.date));
  const useWeekday = sameWeekday.length >= MIN_BASELINE_DAYS;
  const chosen = useWeekday ? sameWeekday : baseline;
  result.baselineDayCount = chosen.length;
  if (chosen.length < MIN_BASELINE_DAYS) return stop('baseline_below_3_days');

  const cutoffTotal = sumBy(chosen, (day) => day.toCutoff);
  const average = cutoffTotal / chosen.length;
  result.baselineMethod = useWeekday ? 'same_weekday_4_weeks' : 'all_normal_days_4_weeks';
  result.baselineAverage = round2(average);
  result.vs4WeekPct = pctChange(sales, average);
  result.forecastFullDay = round2(sales / (cutoffTotal / sumBy(chosen, (day) => day.fullDay)));
  result.status = 'ok';
  return result;
}

// ---------------------------------------------------------------------------
// f. Menu engineering and bundle guard
// ---------------------------------------------------------------------------

/**
 * menuItems  = [{ name, branch?, category?, qtySold, priceThb, costThb }]
 * bundleSpec = { name, bundlePriceThb, components: [{ name, priceThb, costThb }],
 *                upgradeFromCmThb, expectedUpgradeSharePct? }
 *   upgradeFromCmThb = margin of the bill an upgrading customer buys today.
 *   Other bundle buyers already pay full price for every component.
 */
export function computeMenuEngineeringAndBundle(menuItems = [], bundleSpec = null) {
  const groups = new Map();
  for (const item of menuItems) {
    const key = JSON.stringify([item.branch ?? null, item.category ?? null]);
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(item);
  }

  const menuGroups = [...groups.values()].map((items) => {
    const group = { branch: items[0].branch ?? null, category: items[0].category ?? null };
    const incomplete = items.filter((item) => ![item.qtySold, item.priceThb, item.costThb]
      .every((value) => isNumber(value) && value >= 0));
    const totalQty = incomplete.length > 0 ? 0 : sumBy(items, (item) => item.qtySold);
    if (incomplete.length > 0 || totalQty === 0) {
      return {
        ...group, status: NA, reason: incomplete.length > 0 ? 'cost_or_sales_incomplete' : 'no_sales',
        incompleteItems: incomplete.map((item) => item.name), items: [],
      };
    }
    const margin = (item) => item.priceThb - item.costThb;
    const popularityThreshold = 0.7 * (1 / items.length);
    const averageCm = sumBy(items, (item) => margin(item) * item.qtySold) / totalQty;
    return {
      ...group, status: 'ok', reason: null, incompleteItems: [],
      popularityThresholdPct: round2(popularityThreshold * 100),
      weightedAverageCmThb: round2(averageCm),
      items: items.map((item) => {
        const share = item.qtySold / totalQty;
        const popular = share >= popularityThreshold - FLOAT_EPS;
        const profitable = margin(item) >= averageCm - FLOAT_EPS;
        const quadrant = popular ? (profitable ? 'Star' : 'Plowhorse') : (profitable ? 'Puzzle' : 'Dog');
        return { ...item, sharePct: round2(share * 100), cmThb: round2(margin(item)), quadrant };
      }),
    };
  });
  return { menuGroups, bundle: bundleSpec ? computeBundleGuard(bundleSpec) : null };
}

function computeBundleGuard(spec) {
  const components = spec.components ?? [];
  if (components.length === 0) throw new RangeError('bundle needs components');
  components.forEach((item, i) => {
    requireNumber(item.priceThb, `components[${i}].priceThb`, { min: 0 });
    requireNumber(item.costThb, `components[${i}].costThb`, { min: 0 });
  });
  requireNumber(spec.bundlePriceThb, 'bundlePriceThb', { min: 0 });
  requireNumber(spec.upgradeFromCmThb, 'upgradeFromCmThb');

  const bundleCm = spec.bundlePriceThb - sumBy(components, (item) => item.costThb);
  const separateCm = sumBy(components, (item) => item.priceThb - item.costThb);
  const gain = round6(bundleCm - spec.upgradeFromCmThb);
  const loss = round6(separateCm - bundleCm);

  // Break-even share s: s * gain = (1 - s) * loss.
  let minShare;
  if (loss <= 0) minShare = gain >= 0 ? 0 : null;
  else minShare = gain > 0 ? loss / (gain + loss) : null;

  const expected = spec.expectedUpgradeSharePct;
  if (expected != null && !(isNumber(expected) && expected >= 0 && expected <= 100)) {
    throw new RangeError('expectedUpgradeSharePct must be between 0 and 100');
  }
  const change = expected == null ? null : (expected / 100) * gain - (1 - expected / 100) * loss;
  let verdict = 'needs_test';
  if (minShare === null) verdict = 'not_profitable';
  else if (change !== null) verdict = change >= -FLOAT_EPS ? 'profit_safe' : 'loses_profit';
  return {
    name: spec.name ?? null, feasible: minShare !== null,
    bundleCmThb: round2(bundleCm), separateCmThb: round2(separateCm),
    gainPerUpgradeThb: round2(gain), lossPerCannibalizedThb: round2(loss),
    minUpgradeSharePct: minShare === null ? null : round2(minShare * 100),
    expectedProfitChangePerBundleThb: change === null ? null : round2(change),
    verdict,
  };
}

// ---------------------------------------------------------------------------
// g. Location scout
// ---------------------------------------------------------------------------

export const LOCATION_DISCLAIMER = 'เครื่องมือช่วยคิดจากสมมติฐานที่กรอก ไม่รับประกันยอดขายหรือผลลงทุน และไม่ใช่คำแนะนำให้ลงทุน';

// A warning line from vendor articles, not a validated Thai benchmark. Change it when real data exists.
export const MAX_CAPTURE_RATE_PCT = 8;

// Demand side of the scout. Returns {} when no demand input is given, so older callers see no change.
// An unknown input gives null, never 0.
function computeLocationDemand(input, rawBreakEvenBills, scenario) {
  const traffic = input.dailyFootTraffic ?? null;
  const visibility = input.visibilityMultiplier ?? null;
  const dragPct = input.sisterStoreCannibalizationPct ?? null;
  const projected = input.projectedBillsPerDay ?? null;
  if (traffic === null && visibility === null && dragPct === null) return {};

  if (traffic !== null) requireNumber(traffic, 'dailyFootTraffic', { min: 0 });
  if (visibility !== null && !(isNumber(visibility) && visibility > 0 && visibility <= 1)) {
    throw new RangeError('visibilityMultiplier must be > 0 and <= 1');
  }
  if (dragPct !== null && !(isNumber(dragPct) && dragPct >= 0 && dragPct < 100)) {
    throw new RangeError('sisterStoreCannibalizationPct must be >= 0 and < 100');
  }
  if (projected !== null) requireNumber(projected, 'projectedBillsPerDay', { min: 0 });

  const visibleTraffic = traffic > 0 ? traffic * (visibility ?? 1) : null;
  // One buyer = one bill. Delivery orders do not walk past the shop, so this is a walk-in view.
  const captureRate = (bills) => (scenario && visibleTraffic ? (bills / visibleTraffic) * 100 : null);
  const required = captureRate(scenario?.breakEvenBillsPerDay);
  const payback = captureRate(scenario?.paybackBillsPerDay);
  const newStoreBills = scenario ? projected ?? scenario.breakEvenBillsPerDay : null;
  const keepShare = dragPct === null ? null : 1 - dragPct / 100;
  const hasNet = newStoreBills !== null && keepShare !== null;
  return {
    visibleFootTraffic: visibleTraffic === null ? null : round2(visibleTraffic),
    requiredCaptureRatePct: required === null ? null : round2(required),
    paybackCaptureRatePct: payback === null ? null : round2(payback),
    overLeveragedFlag: required === null ? null : required > MAX_CAPTURE_RATE_PCT + FLOAT_EPS,
    newStoreBillsPerDay: newStoreBills,
    newStoreBillsBasis: newStoreBills === null ? null : projected === null ? 'break_even' : 'projected',
    netIncrementalBillsPerDay: hasNet ? round2(newStoreBills * keepShare) : null,
    // Bills the new shop needs so the whole chain breaks even, if sister shops earn the same per bill.
    chainBreakEvenBillsPerDay: scenario && keepShare !== null
      ? Math.ceil(rawBreakEvenBills / keepShare - FLOAT_EPS) : null,
  };
}

/**
 * input = { fixedCostPerMonth (rent included), rentPerMonth, contributionMarginPerBill,
 *           investment, paybackMonths = 24, operatingDaysPerMonth = 30,
 *           dailyFootTraffic?, visibilityMultiplier? (0-1), sisterStoreCannibalizationPct?,
 *           projectedBillsPerDay? }
 * Any of the three demand inputs adds the fields from computeLocationDemand to the result.
 */
export function computeLocationScout(input) {
  const {
    fixedCostPerMonth, rentPerMonth = null, contributionMarginPerBill, investment,
    paybackMonths = 24, operatingDaysPerMonth = 30,
  } = input;
  requireNumber(fixedCostPerMonth, 'fixedCostPerMonth', { min: 0 });
  requireNumber(contributionMarginPerBill, 'contributionMarginPerBill');
  requireNumber(investment, 'investment', { min: 0 });
  if (!(isNumber(paybackMonths) && paybackMonths > 0)) throw new RangeError('paybackMonths must be > 0');
  if (!(isNumber(operatingDaysPerMonth) && operatingDaysPerMonth > 0 && operatingDaysPerMonth <= 31)) {
    throw new RangeError('operatingDaysPerMonth must be > 0 and <= 31');
  }
  if (rentPerMonth !== null) {
    requireNumber(rentPerMonth, 'rentPerMonth', { min: 0 });
    if (rentPerMonth > fixedCostPerMonth) throw new RangeError('fixedCostPerMonth must include rentPerMonth');
  }

  const assumptions = {
    fixedCostPerMonth, rentPerMonth, contributionMarginPerBill, investment, paybackMonths, operatingDaysPerMonth,
  };
  for (const name of ['dailyFootTraffic', 'visibilityMultiplier', 'sisterStoreCannibalizationPct', 'projectedBillsPerDay']) {
    if (input[name] != null) assumptions[name] = input[name];
  }
  if (contributionMarginPerBill <= 0) {
    return {
      ...computeLocationDemand(input, null, null),
      feasible: false, reason: 'ไม่มีจุดคุ้มทุนภายใต้สมมติฐานนี้ เพราะเงินเหลือต่อบิลเป็นศูนย์หรือติดลบ',
      scenarios: [], sensitivity: null, assumptions, disclaimer: LOCATION_DISCLAIMER,
    };
  }

  const billsPerDay = (monthlyNeed, margin, days) => Math.ceil(monthlyNeed / margin / days - FLOAT_EPS);
  const scenario = (fixed, margin, days) => ({
    operatingDaysPerMonth: days,
    breakEvenBillsPerDay: billsPerDay(fixed, margin, days),
    paybackBillsPerDay: billsPerDay(fixed + investment / paybackMonths, margin, days),
  });

  let sensitivity = null;
  if (rentPerMonth !== null) {
    const changes = [-20, 0, 20];
    sensitivity = changes.flatMap((rentPct) => changes.map((cmPct) => {
      const rent = rentPerMonth * (1 + rentPct / 100);
      const margin = contributionMarginPerBill * (1 + cmPct / 100);
      return {
        rentChangePct: rentPct, cmChangePct: cmPct, rentPerMonth: round2(rent), cmPerBill: round2(margin),
        ...scenario(fixedCostPerMonth - rentPerMonth + rent, margin, operatingDaysPerMonth),
      };
    }));
  }
  return {
    ...computeLocationDemand(input, fixedCostPerMonth / contributionMarginPerBill / operatingDaysPerMonth,
      scenario(fixedCostPerMonth, contributionMarginPerBill, operatingDaysPerMonth)),
    feasible: true, reason: null,
    scenarios: [...new Set([operatingDaysPerMonth, 26])]
      .map((days) => scenario(fixedCostPerMonth, contributionMarginPerBill, days)),
    sensitivity, assumptions, disclaimer: LOCATION_DISCLAIMER,
  };
}

// ---------------------------------------------------------------------------
// h. Modifier-aware theoretical usage
// ---------------------------------------------------------------------------

const textKey = (value) => String(value ?? '').normalize('NFC').trim();

/**
 * salesLines  = [{ menu, qty, modifiers?: ['name' | { name, qty = 1, touchesItemIds? }],
 *                  billId?, lineId?, parentLineId?, branch?, date?, isCombo?, kitchenPrepared?, touchesItemIds? }]
 * bomMap      = { menu: { itemId: qtyPerPortion } }       {} = checked, uses no tracked item
 * modifierMap = { modifier: { itemId: qtyChange } }       {} = checked, changes no tracked item
 * options     = { targetItemId? }
 *
 * qty on a child line is the total for that line. A modifier's qty is per portion of its dish.
 * Combo: when child dishes are listed, only they are counted, never the parent as well.
 * An unmapped name blocks every item unless touchesItemIds says which items it uses.
 */
export function computeModifierAwareUsage(salesLines, bomMap, modifierMap = {}, options = {}) {
  if (!Array.isArray(salesLines)) throw new RangeError('salesLines must be an array');
  const targetItemId = options.targetItemId ?? null;
  const toLookup = (map, min) => new Map(Object.entries(map ?? {}).filter(([, items]) => items != null)
    .map(([name, items]) => {
      const entries = Object.entries(items);
      entries.forEach(([itemId, qty]) => requireNumber(qty, `${name}.${itemId}`, { min }));
      return [textKey(name), entries];
    }));
  const bom = toLookup(bomMap, 0);
  const modifierBom = toLookup(modifierMap, -Infinity);

  const lineKey = (line, id) => (id == null ? null
    : JSON.stringify([line.branch ?? null, line.date ?? null, line.billId ?? null, String(id)]));
  const seen = new Set();
  const lines = salesLines.map((line, i) => {
    const key = lineKey(line, line.lineId);
    if (key !== null && seen.has(key)) throw new RangeError(`salesLines[${i}] repeats line ${key}`);
    seen.add(key);
    return {
      source: line, key, parentKey: lineKey(line, line.parentLineId), name: textKey(line.menu),
      qty: requireNumber(line.qty, `salesLines[${i}].qty`, { min: 0 }),
    };
  });

  // A parent is replaced by its child DISHES. A modifier printed as a child line leaves the dish alone.
  const childDishes = new Map();
  for (const line of lines) {
    if (line.parentKey === null || !bom.has(line.name)) continue;
    if (!childDishes.has(line.parentKey)) childDishes.set(line.parentKey, []);
    childDishes.get(line.parentKey).push(line);
  }

  const base = new Map();
  const extra = new Map();
  const add = (map, entries, factor) => entries.forEach(([itemId, qty]) => {
    map.set(itemId, (map.get(itemId) ?? 0) + qty * factor);
  });
  const unmapped = [];
  const ambiguousCombos = [];
  let comboParentsSkipped = 0;
  let notPreparedCount = 0;

  lines.forEach((line, index) => {
    const { source, name, qty } = line;
    if (source.kitchenPrepared === false) { notPreparedCount += 1; return; }
    const children = source.isCombo === false || line.key === null ? undefined : childDishes.get(line.key);

    if (children) {
      comboParentsSkipped += 1;
      // Not declared a combo and the recipes disagree: it may be a dish with a side order.
      if (source.isCombo !== true && bom.has(name)) {
        const difference = new Map();
        add(difference, bom.get(name), qty);
        children.forEach((child) => add(difference, bom.get(child.name), -child.qty));
        const touchesItemIds = [...difference].filter(([, gap]) => Math.abs(gap) > 1e-6).map(([itemId]) => itemId);
        if (touchesItemIds.length > 0) ambiguousCombos.push({ index, name, touchesItemIds });
      }
    } else if (bom.has(name)) add(base, bom.get(name), qty);
    else if (line.parentKey !== null && modifierBom.has(name)) add(extra, modifierBom.get(name), qty);
    else unmapped.push({ index, kind: 'menu', name, touchesItemIds: source.touchesItemIds ?? null });

    for (const entry of source.modifiers ?? []) {
      const modifier = typeof entry === 'string' ? { name: entry } : entry;
      const modifierName = textKey(modifier.name);
      const count = requireNumber(modifier.qty ?? 1, `salesLines[${index}].modifier.qty`, { min: 0 });
      if (modifierBom.has(modifierName)) add(extra, modifierBom.get(modifierName), qty * count);
      else unmapped.push({ index, kind: 'modifier', name: modifierName, touchesItemIds: modifier.touchesItemIds ?? null });
    }
  });

  const total = new Map(base);
  add(total, [...extra], 1);
  for (const [itemId, qty] of total) {
    if (qty < -FLOAT_EPS) throw new RangeError(`usage of ${itemId} is negative; check modifierMap`);
  }

  const blocks = (entry) => targetItemId === null || entry.touchesItemIds === null
    || entry.touchesItemIds.includes(targetItemId);
  const targetKnown = targetItemId === null
    || [...bom.values(), ...modifierBom.values()].some((entries) => entries.some(([itemId]) => itemId === targetItemId));
  const reasons = [];
  if (lines.length === 0) reasons.push('no_sales_lines');
  if (!targetKnown) reasons.push('target_not_in_any_recipe');
  if (unmapped.some(blocks)) reasons.push('unmapped_lines');
  if (ambiguousCombos.some(blocks)) reasons.push('ambiguous_combo');

  const toObject = (map) => Object.fromEntries([...map].map(([itemId, qty]) => [itemId, round6(qty)]));
  return {
    targetItemId, targetUsageQty: targetItemId === null || !targetKnown ? null : round6(total.get(targetItemId) ?? 0),
    usageByItem: toObject(total), baseUsageByItem: toObject(base), modifierUsageByItem: toObject(extra),
    lineCount: lines.length, unmappedCount: unmapped.length, unmapped, ambiguousCombos,
    comboParentsSkipped, notPreparedCount,
    canConcludeVariance: reasons.length === 0, reasons,
    message: reasons.length === 0 ? 'จับคู่สูตรครบ ใช้เทียบส่วนต่างได้'
      : 'ยังจับคู่รายการขายกับสูตรไม่ครบ จึงห้ามสรุปส่วนต่างของวัตถุดิบนี้',
  };
}

// ---------------------------------------------------------------------------
// i. Cash market slips
// ---------------------------------------------------------------------------

const SLIP_LOOKALIKE_TOLERANCE = 0.05;

/**
 * fmhReceipts = [{ receiptId?, lineNo?, itemId, qty, unit?, valueThb?, branch?, date?, eventId?, lotNo?, replacesSlipId? }]
 * cashSlips   = [{ slipId?, status: 'verified' | 'pending', ...same fields }]
 * A slip is replaced by the FMH receipt with the same event, lot or replacesSlipId (same item and branch).
 * A look-alike without a shared reference stays counted, but blocks the conclusion until a person decides.
 */
export function reconcileCashMarketSlips(fmhReceipts = [], cashSlips = []) {
  const units = new Map();
  const check = (list, label) => list.map((row, i) => {
    if (!row.itemId) throw new RangeError(`${label}[${i}].itemId is required`);
    requireNumber(row.qty, `${label}[${i}].qty`, { min: 0 });
    if (row.valueThb != null) requireNumber(row.valueThb, `${label}[${i}].valueThb`, { min: 0 });
    if (row.unit != null) {
      if (units.has(row.itemId) && units.get(row.itemId) !== row.unit) {
        throw new RangeError(`${row.itemId} mixes units; convert to the base unit first`);
      }
      units.set(row.itemId, row.unit);
    }
    return row;
  });
  const same = (a, b) => a != null && a === b;
  const sameScope = (a, b) => a.itemId === b.itemId && (a.branch == null || b.branch == null || a.branch === b.branch);
  const conflicts = [];
  // Drop exact repeats. A repeat with another quantity is a conflict that needs a person.
  const unique = (list, isRepeat, duplicates) => list.reduce((kept, row) => {
    const first = kept.find((other) => sameScope(other, row) && isRepeat(other, row));
    if (!first) return [...kept, row];
    duplicates.push(row);
    if (Math.abs(first.qty - row.qty) > FLOAT_EPS) conflicts.push({ kept: first, dropped: row });
    return kept;
  }, []);

  const duplicateReceipts = [];
  const duplicateSlips = [];
  const receipts = unique(check(fmhReceipts, 'fmhReceipts'),
    (a, b) => same(a.receiptId, b.receiptId) && (a.lineNo ?? null) === (b.lineNo ?? null), duplicateReceipts);
  const slips = unique(check(cashSlips, 'cashSlips'),
    (a, b) => same(a.slipId, b.slipId) || same(a.eventId, b.eventId), duplicateSlips);

  const sameEvent = (slip, receipt) => sameScope(slip, receipt) && (same(slip.eventId, receipt.eventId)
    || same(slip.lotNo, receipt.lotNo) || same(slip.slipId, receipt.replacesSlipId));
  const replacedSlips = slips.filter((slip) => receipts.some((receipt) => sameEvent(slip, receipt)));
  const countedSlips = slips.filter((slip) => !replacedSlips.includes(slip));

  // FMH wins, but a different quantity is reported. One lot may be split over several receipts or slips.
  const quantityMismatches = [];
  for (const slip of replacedSlips) {
    const matching = receipts.filter((receipt) => sameEvent(slip, receipt));
    const siblings = replacedSlips.filter((other) => matching.some((receipt) => sameEvent(other, receipt)));
    const fmhQty = round6(sumBy(matching, (row) => row.qty));
    const slipQty = round6(sumBy(siblings, (row) => row.qty));
    if (Math.abs(fmhQty - slipQty) > FLOAT_EPS) quantityMismatches.push({ slip, fmhQty, slipQty });
  }
  const freeReceipts = receipts.filter((receipt) => !replacedSlips.some((slip) => sameEvent(slip, receipt)));
  const possibleDuplicates = countedSlips.flatMap((slip) => freeReceipts
    .filter((receipt) => sameScope(slip, receipt) && same(slip.date, receipt.date)
      && !(slip.eventId != null && receipt.eventId != null)
      && Math.abs(slip.qty - receipt.qty) <= SLIP_LOOKALIKE_TOLERANCE * Math.max(slip.qty, receipt.qty) + FLOAT_EPS)
    .map((receipt) => ({ slip, receipt })));

  const actualReceipts = [...receipts.map((row) => ({ ...row, source: 'fmh' })),
    ...countedSlips.map((row) => ({ ...row, source: 'cash_slip' }))];
  const totalQty = (rows) => round6(sumBy(rows, (row) => row.qty));
  const totalsByItem = Object.fromEntries([...new Set(actualReceipts.map((row) => row.itemId))].map((itemId) => {
    const rows = actualReceipts.filter((row) => row.itemId === itemId);
    return [itemId, {
      qty: totalQty(rows), fmhQty: totalQty(rows.filter((row) => row.source === 'fmh')),
      cashSlipQty: totalQty(rows.filter((row) => row.source === 'cash_slip')),
      valueThb: rows.some((row) => row.valueThb == null) ? null : round2(sumBy(rows, (row) => row.valueThb)),
    }];
  }));

  const pendingSlipCount = countedSlips.filter((slip) => slip.status !== 'verified').length;
  const reasons = [];
  if (pendingSlipCount > 0) reasons.push('slips_not_verified');
  if (possibleDuplicates.length > 0) reasons.push('possible_duplicate');
  if (quantityMismatches.length > 0) reasons.push('quantity_mismatch');
  if (conflicts.length > 0) reasons.push('conflicting_repeat');
  return {
    actualReceipts, totalsByItem, replacedSlips, duplicateSlips, duplicateReceipts, possibleDuplicates,
    quantityMismatches, conflicts, pendingSlipCount, canConcludeVariance: reasons.length === 0, reasons,
  };
}

// ---------------------------------------------------------------------------
// j. Inter-branch receipts
// ---------------------------------------------------------------------------

/**
 * One delivery line. receiptsList = [{ receiptId?, receivedQty, returnedQty? }]
 * What has not arrived is inTransitQty. It is open, not lost: only a person with evidence can close it.
 */
export function validateInterBranchReceipts(sentQty, receiptsList = []) {
  requireNumber(sentQty, 'sentQty', { min: 0 });
  receiptsList.forEach((row, i) => {
    requireNumber(row.receivedQty, `receiptsList[${i}].receivedQty`, { min: 0 });
    requireNumber(row.returnedQty ?? 0, `receiptsList[${i}].returnedQty`, { min: 0 });
  });
  const receivedQty = round6(sumBy(receiptsList, (row) => row.receivedQty));
  const returnedQty = round6(sumBy(receiptsList, (row) => row.returnedQty ?? 0));
  const remaining = round6(sentQty - receivedQty - returnedQty);
  const ids = receiptsList.map((row) => row.receiptId).filter((id) => id != null);

  let status = 'complete';
  if (remaining < 0) status = 'rejected_over_receipt';
  else if (new Set(ids).size !== ids.length) status = 'rejected_duplicate_receipt';
  else if (remaining > 0) status = receiptsList.length === 0 ? 'in_transit' : 'partially_received';
  const valid = !status.startsWith('rejected');
  const messages = {
    complete: 'รับและคืนครบตามที่ส่ง',
    in_transit: 'ของอยู่ระหว่างทาง ไม่นับเป็นของสูญเสีย',
    partially_received: 'รับแล้วบางส่วน ที่เหลือรอตรวจ ไม่นับเป็นของสูญเสีย',
    rejected_over_receipt: 'ยอดรับรวมคืนเกินยอดที่ส่ง จึงไม่รับรายการนี้',
    rejected_duplicate_receipt: 'เลขใบรับซ้ำ จึงไม่รับรายการนี้',
  };
  return {
    valid, status, sentQty, receivedQty, returnedQty, inTransitQty: valid ? remaining : null,
    overReceivedQty: remaining < 0 ? round6(-remaining) : 0, flaggedAsLoss: false, message: messages[status],
  };
}

// ---------------------------------------------------------------------------
// k. Delivery channel margin
// ---------------------------------------------------------------------------

/**
 * grossSales = menu price sold before the platform fee. gpRatePct = everything the platform keeps,
 * in percent of gross (include VAT on the fee if it is charged). Same food, two denominators.
 */
export function computeDeliveryChannelMargin(grossSales, ingredientCost, gpRatePct) {
  requireNumber(grossSales, 'grossSales', { min: 0 });
  requireNumber(ingredientCost, 'ingredientCost', { min: 0 });
  requireNumber(gpRatePct, 'gpRatePct', { min: 0 });
  if (gpRatePct > 100) throw new RangeError('gpRatePct must be <= 100');
  const platformFeeThb = round2((grossSales * gpRatePct) / 100);
  const netPayoutThb = round2(grossSales - platformFeeThb);
  const share = (denominator) => (denominator > 0 ? round2((ingredientCost / denominator) * 100) : null);
  const foodCostPctOnGross = share(grossSales);
  const foodCostPctOnNet = share(netPayoutThb);
  return {
    grossSalesThb: grossSales, ingredientCostThb: ingredientCost, gpRatePct, platformFeeThb, netPayoutThb,
    foodCostPctOnGross, foodCostPctOnNet,
    differencePctPoints: foodCostPctOnNet === null ? null : round2(foodCostPctOnNet - foodCostPctOnGross),
    marginBeforeFeeThb: round2(grossSales - ingredientCost), marginAfterFeeThb: round2(netPayoutThb - ingredientCost),
    message: 'ต้นทุนวัตถุดิบเท่าเดิม แต่เปอร์เซ็นต์ต่างกันเพราะตัวหาร ห้ามเทียบข้ามช่องทางด้วยคนละฐาน',
  };
}

// ---------------------------------------------------------------------------
// l. Menu names across channels
// ---------------------------------------------------------------------------

// Only known promo tags are removed. An unknown tag such as "[ไซส์ใหญ่]" may mean another recipe, so it stays.
const PROMO_PREFIX = /^(?:\[\s*(?:ยอดนิยม|เมนูยอดนิยม|แนะนำ|เมนูแนะนำ|ขายดี|ใหม่|เมนูใหม่|โปรโมชั่น|โปรโมชัน|โปร|ลดราคา)\s*\]\s*)+/;

/**
 * aliasMap = { 'name on a delivery app, without the promo tag': 'name used in the recipes' }
 * matchedAlias is false when the name is not in aliasMap: the caller must still check it has a recipe.
 */
export function normalizePosMenuName(rawName, aliasMap = {}) {
  const cleaned = textKey(textKey(rawName).replace(PROMO_PREFIX, '')).replace(/\s+/g, ' ');
  const alias = Object.entries(aliasMap ?? {}).find(([name]) => textKey(name) === cleaned);
  return { rawName, normalizedName: alias ? textKey(alias[1]) : cleaned, matchedAlias: alias !== undefined };
}

// ---------------------------------------------------------------------------
// Shop figures read from 6 screenshots of the existing dashboard (November averages).
// Source: data/thongdee_existing_claude_dashboard_notes.md. Ingredient cost is NOT in that source.
// ---------------------------------------------------------------------------

export const THONGDEE_REAL_PROFILE = Object.freeze({
  source: 'ภาพหน้าจอ Dashboard เดิมของร้าน 6 ภาพ (ค่าเฉลี่ยเดือน พ.ย.)',
  openHour: 9,
  closeHour: 21,
  deliveryGpPct: 41.8,
  tuesdayStandardFullDayThb: 18301,
  tuesday1300ExpectedThb: 6440,
  tuesday1300SharePct: 35.2,
  tuesday1300Multiplier: 2.84,
  tuesday1300SlowSharePct: 32.5,
  tuesday1300FastSharePct: 37.9,
  kitchenIdleWindow: '14:00–16:00',
  // The jumbo example is not in the notes. Confirm it shares the normal recipe before using it for real stock.
  sampleAliasExamples: [
    { raw: '[ยอดนิยม] หอยแมลงภู่ทอด', canonical: 'หอยทอด (หอยแมลงภู่)', channel: 'LINE MAN' },
    { raw: '[แนะนำ] ผัดไทยกุ้งสดจัมโบ้', canonical: 'ผัดไทยกุ้งสด', channel: 'LINE MAN' },
  ],
  menuAliasMap: {
    'หอยแมลงภู่ทอด': 'หอยทอด (หอยแมลงภู่)',
    'ผัดไทยกุ้งสดจัมโบ้': 'ผัดไทยกุ้งสด',
  },
  // dailyQtyEstimated: the screenshots give a price but no daily volume, so the quantity is our estimate.
  realTopMenus: [
    { name: 'ผัดไทยกุ้งสด', dailyQty: 38, avgPriceThb: 100, dailyQtyEstimated: false },
    { name: 'หอยทอด (หอยแมลงภู่)', dailyQty: 42, avgPriceThb: 76, dailyQtyEstimated: false },
    { name: 'ผัดไทยโบราณ', dailyQty: 38, avgPriceThb: 78, dailyQtyEstimated: false },
    { name: 'ก๋วยเตี๋ยวคั่วไก่', dailyQty: 19, avgPriceThb: 74, dailyQtyEstimated: false },
    { name: 'หอยทอดพี่เบิ้ม', dailyQty: 9, avgPriceThb: 120, dailyQtyEstimated: true },
    { name: 'ผัดไทยไก่ย่าง', dailyQty: 8, avgPriceThb: 112, dailyQtyEstimated: true },
    { name: 'ขนมผักกาด', dailyQty: 20, avgPriceThb: 50, dailyQtyEstimated: false },
    { name: 'ข้าวผัดกะเพรา', dailyQty: 10, avgPriceThb: 98, dailyQtyEstimated: false },
    { name: 'ผัดไทย DIY (เลือกเส้น/เครื่อง)', dailyQty: 15, avgPriceThb: 60, dailyQtyEstimated: false },
    { name: 'ทะเลดูโอ้ทอด (หอย/หมึก)', dailyQty: 7, avgPriceThb: 120, dailyQtyEstimated: true },
  ],
});

// ---------------------------------------------------------------------------
// Demo data. Synthetic numbers for the UI and tests, not real shop figures.
// ---------------------------------------------------------------------------

const HOUR_PROFILE = {
  10: 0.05, 11: 0.1, 12: 0.16, 13: 0.11, 14: 0.05, 15: 0.04, 16: 0.05, 17: 0.1, 18: 0.14, 19: 0.13, 20: 0.07,
};

function demoHistory(todayDate) {
  const special = { '2026-12-25': 'holiday', '2026-12-10': 'holiday', '2026-12-17': 'unknown' };
  return Array.from({ length: 28 }, (_, i) => {
    const date = addDays(todayDate, -(i + 1));
    const day = new Date(`${date}T00:00:00Z`).getUTCDay();
    const total = (day === 0 || day === 6 ? 72000 : 56000) + (i % 4) * 1000;
    return {
      date, dayType: special[date] ?? 'normal', openHour: 10, closeHour: 21,
      hourly: Object.fromEntries(Object.entries(HOUR_PROFILE).map(([hour, share]) => [hour, round2(total * share)])),
    };
  });
}

const directShip = (qty, openingQty = 0) => ({
  receipt: { deliveredQty: qty, acceptedQty: qty, rejectedQty: 0 },
  kitchen: {
    openingQty, processInputQty: 0, processOutputQty: 0, recordedWasteQty: 0, shippedQty: qty, closingQty: openingQty,
  },
  transfer: { receivedQty: qty, returnedQty: 0 },
});

export const DEMO_DATASET = {
  isSynthetic: true,
  notice: 'ข้อมูลสมมติสำหรับสาธิต ไม่ใช่ตัวเลขจริงของร้าน',
  tenant: { name: 'นายทองดี ผัดไทย หอยทอด' },
  kitchen: { code: 'CK', name: 'ครัวกลางนายทองดี' },
  branch: { code: 'SMK', name: 'สาขาสามัคคี' },
  period: { start: '2026-12-21', end: '2026-12-27' },

  productionBatches: {
    sauce: {
      batchId: 'CK-SAUCE-261221',
      inputs: [
        { name: 'น้ำตาลปี๊บ', qty: 3, unit: 'kg', costThb: 180 },
        { name: 'น้ำปลา', qty: 2, unit: 'kg', costThb: 90 },
        { name: 'น้ำมะขามเปียก', qty: 5, unit: 'kg', costThb: 350 },
      ],
      outputs: [{ name: 'น้ำซอสผัดไทยสูตรกลาง', qty: 8, unit: 'kg', targetQty: 8 }],
      losses: [{ stage: 'cooking', qty: 2, reason: 'น้ำระเหยระหว่างเคี่ยว', recognizedCostThb: 0 }],
    },
    shrimp: {
      batchId: 'CK-SHRIMP-261221',
      inputs: [{ name: 'กุ้งขาวสด', qty: 10, unit: 'kg', costThb: 2500 }],
      outputs: [{ name: 'กุ้งขาวแกะแล้ว', qty: 7.5, unit: 'kg', targetQty: 8 }],
      losses: [{ stage: 'trimming', qty: 2.5, reason: 'หัวและเปลือก', recognizedCostThb: 0 }],
    },
  },

  trackedItems: [
    {
      itemId: 'SHRIMP', name: 'กุ้งขาวสด', lotNo: 'GR-261221-01', unit: 'kg',
      kitchenUnitCostThb: 250, unitCostThb: 2500 / 7.5,
      receipt: { deliveredQty: 10.2, acceptedQty: 10, rejectedQty: 0.2 },
      kitchen: {
        openingQty: 0, processInputQty: 10, processOutputQty: 7.5, recordedWasteQty: 0, shippedQty: 7.5, closingQty: 0,
      },
      transfer: { receivedQty: 7.5, returnedQty: 0 },
      branch: { openingQty: 1, closingQty: 1.2, recordedWasteQty: 0.1, staffMealQty: 0 },
      usage: [{
        menu: 'ผัดไทยกุ้งสด', preparedQty: 80, standardQtyPerPortion: 0.08,
        sample: { size: 20, avgQtyPerPortion: 0.088 },
      }],
      uncertainty: { kitchenQty: 0.05, transferQty: 0.05, openingCountQty: 0.05, closingCountQty: 0.05, perPortionQty: 0.001 },
    },
    {
      itemId: 'NOODLE', name: 'เส้นจันท์', lotNo: 'GR-261221-02', unit: 'kg', unitCostThb: 38,
      ...directShip(20, 5),
      branch: { openingQty: 3, closingQty: 4.9, recordedWasteQty: 0, staffMealQty: 0 },
      usage: [
        { menu: 'ผัดไทยกุ้งสด', preparedQty: 80, standardQtyPerPortion: 0.1 },
        { menu: 'ผัดไทยธรรมดา', preparedQty: 100, standardQtyPerPortion: 0.1 },
      ],
      uncertainty: { kitchenQty: 0.05, transferQty: 0.05, openingCountQty: 0.05, closingCountQty: 0.05, perPortionQty: 0.001 },
    },
    {
      itemId: 'SAUCE', name: 'น้ำซอสผัดไทยสูตรกลาง', lotNo: 'CK-SAUCE-261221', unit: 'kg', unitCostThb: 77.5,
      receipt: { deliveredQty: 0, acceptedQty: 0, rejectedQty: 0 },
      kitchen: {
        openingQty: 0, processInputQty: 0, processOutputQty: 8, recordedWasteQty: 0, shippedQty: 8, closingQty: 0,
      },
      transfer: { receivedQty: 8, returnedQty: 0 },
      branch: { openingQty: 1, closingQty: 1, recordedWasteQty: 0, staffMealQty: 0 },
      usage: [
        { menu: 'ผัดไทยกุ้งสด', preparedQty: 80, standardQtyPerPortion: 0.04 },
        { menu: 'ผัดไทยธรรมดา', preparedQty: 100, standardQtyPerPortion: 0.04 },
      ],
      uncertainty: { kitchenQty: 0.05, transferQty: 0.05, openingCountQty: 0.05, closingCountQty: 0.05, perPortionQty: 0.001 },
    },
    {
      itemId: 'MUSSEL', name: 'หอยแมลงภู่', lotNo: 'GR-261221-03', unit: 'kg', unitCostThb: 120,
      ...directShip(6),
      branch: { openingQty: 1, closingQty: 1.35, recordedWasteQty: 0.1, staffMealQty: 0 },
      usage: [{ menu: 'หอยทอด', preparedQty: 55, standardQtyPerPortion: 0.1 }],
      uncertainty: { kitchenQty: 0.05, transferQty: 0.05, openingCountQty: 0.05, closingCountQty: 0.05, perPortionQty: 0.001 },
    },
    {
      itemId: 'SPROUT', name: 'ถั่วงอก', lotNo: 'GR-261221-04', unit: 'kg', unitCostThb: 25,
      ...directShip(12),
      branch: { openingQty: 0.5, closingQty: 0.4, recordedWasteQty: 0.3, staffMealQty: 0 },
      usage: [
        { menu: 'ผัดไทยกุ้งสด', preparedQty: 80, standardQtyPerPortion: 0.05 },
        { menu: 'ผัดไทยธรรมดา', preparedQty: 100, standardQtyPerPortion: 0.05 },
        { menu: 'หอยทอด', preparedQty: 55, standardQtyPerPortion: 0.05 },
      ],
      uncertainty: { kitchenQty: 0.05, transferQty: 0.05, openingCountQty: 0.05, closingCountQty: 0.05, perPortionQty: 0.001 },
    },
  ],

  csv: {
    text: [
      'วันที่,สาขา,เลขที่บิล,รายการที่,เมนู,จำนวน,ยอดสุทธิ',
      '26/12/2569,SMK,B001,1,ผัดไทยกุ้งสด,2,240.00',
      '26/12/2569,SMK,B001,2,หอยทอด,1,120.00',
      '27/12/2569,SMK,B001,1,ผัดไทยธรรมดา,10,"1,000.00"',
      'รวม,,,,,13,"1,360.00"',
    ].join('\r\n'),
    options: {
      requiredHeaders: ['วันที่', 'สาขา', 'เลขที่บิล', 'รายการที่', 'เมนู', 'จำนวน', 'ยอดสุทธิ'],
      dateColumns: ['วันที่'], dateFormat: 'DMY', numericColumns: ['จำนวน', 'ยอดสุทธิ'],
      branchColumn: 'สาขา', billColumn: 'เลขที่บิล', businessKey: ['วันที่', 'สาขา', 'เลขที่บิล', 'รายการที่'],
      coverageStart: '2026-12-26', coverageEnd: '2026-12-27', branchScope: ['SMK'],
      reportMode: 'snapshot', templateVersion: 'demo-bill-lines-v1', revision: 1,
      controlTotals: {
        rowCount: 3, billCount: 2, sums: { 'จำนวน': 13, 'ยอดสุทธิ': 1360 },
        byGroup: {
          keys: ['สาขา', 'วันที่'], column: 'ยอดสุทธิ', totals: { 'SMK|2026-12-26': 360, 'SMK|2026-12-27': 1000 },
        },
      },
    },
  },

  pace: {
    cutoffHour: 12,
    today: { date: '2026-12-29', openHour: 10, hourly: { 10: 3000, 11: 6300 } },
    historyDays: demoHistory('2026-12-29'),
  },

  menuItems: [
    { name: 'ผัดไทยกุ้งสด', category: 'จานหลัก', qtySold: 400, priceThb: 120, costThb: 45 },
    { name: 'ผัดไทยธรรมดา', category: 'จานหลัก', qtySold: 500, priceThb: 89, costThb: 27 },
    { name: 'หอยทอดทะเลรวม', category: 'จานหลัก', qtySold: 60, priceThb: 180, costThb: 70 },
    { name: 'ข้าวผัดไข่', category: 'จานหลัก', qtySold: 40, priceThb: 70, costThb: 30 },
  ],
  bundle: {
    name: 'เซตผัดไทย + หอยทอด + น้ำ', bundlePriceThb: 193, upgradeFromCmThb: 62, expectedUpgradeSharePct: 50,
    components: [
      { name: 'ผัดไทยธรรมดา', priceThb: 89, costThb: 27 },
      { name: 'หอยทอด', priceThb: 120, costThb: 45 },
      { name: 'น้ำสมุนไพร', priceThb: 25, costThb: 10 },
    ],
  },
  location: {
    fixedCostPerMonth: 120000, rentPerMonth: 45000, contributionMarginPerBill: 72,
    investment: 800000, paybackMonths: 24, operatingDaysPerMonth: 30,
  },
};
