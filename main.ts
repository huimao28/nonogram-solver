// Nonogram solver for make.fun bounty nonogram-solver-01-run-20261202.
// Written from scratch: exact line solving by placement-counting DP,
// constraint propagation to a fixed point, full probing, and backtracking
// search that branches on a whole line's placements when the line has few
// (falling back to single-cell branching otherwise).
//
// Deterministic: no wall clock, no randomness. All search is budgeted by
// counted work (line solves), never by time, so two runs are byte-identical.
// Node 22, stdlib only, TypeScript erasable syntax.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Placement counts are capped: only "0 / 1 / many" distinctions matter for
// deductions, and the cap keeps the counts exact for small totals.
const CAP = 1000000;
// Branch on a line's placements when it has at most this many.
const LINE_BRANCH_LIMIT = 512;

// ---------------------------------------------------------------- puzzle

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    const t = (s ?? '').trim();
    return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let i = 0; i < h; i++) rows.push(clue(lines[1 + i]));
  const cols = [];
  for (let j = 0; j < w; j++) cols.push(clue(lines[1 + h + j]));
  return { w, h, rows, cols };
}

// ------------------------------------------------------------- line solve
//
// For one line of length n with block clue b[0..m-1] and known cells v:
//   C[i][k] = number of ways (capped at CAP) to place the first k blocks
//             inside cells [0..i), consistent with v.
//   D[i][k] = number of ways to place blocks k..m-1 inside cells [i..n).
// From these, every cell's fill/empty possibility counts follow exactly.
// Verified against brute-force enumeration on 3000 random small lines.

class LineSolver {
  constructor(maxN, maxM) {
    this.C = new Int32Array((maxN + 1) * (maxM + 1));
    this.D = new Int32Array((maxN + 1) * (maxM + 1));
    this.fillCount = new Float64Array(maxN);
    this.emptyCount = new Float64Array(maxN);
    this.diff = new Float64Array(maxN + 1);
    this.noEmptyPrefix = new Int32Array(maxN + 1);
  }

  // Solve line values v (length n) against clue b (length m).
  // Returns total placement count (0 = contradiction), and fills
  // this.fillCount / this.emptyCount per cell.
  solve(v, n, b, m) {
    const C = this.C;
    const D = this.D;
    const W = m + 1;
    const noEmpty = this.noEmptyPrefix;
    noEmpty[0] = 0;
    for (let i = 0; i < n; i++) noEmpty[i + 1] = noEmpty[i] + (v[i] === EMPTY ? 1 : 0);
    const fillCount = this.fillCount;
    const emptyCount = this.emptyCount;
    for (let j = 0; j < n; j++) { fillCount[j] = 0; emptyCount[j] = 0; }

    for (let k = 0; k <= m; k++) C[k] = 0;
    C[0] = 1;
    for (let i = 1; i <= n; i++) {
      const row = i * W;
      const prev = (i - 1) * W;
      const cellFilled = v[i - 1] === FILLED;
      for (let k = 0; k <= m; k++) {
        let t = cellFilled ? 0 : C[prev + k];
        if (k > 0) {
          const len = b[k - 1];
          if (i >= len) {
            const s = i - len;
            if (noEmpty[i] - noEmpty[s] === 0) {
              if (s === 0) {
                if (k === 1) t += 1;
              } else if (v[s - 1] !== FILLED) {
                t += C[(s - 1) * W + (k - 1)];
              }
            }
          }
        }
        C[row + k] = t > CAP ? CAP : t;
      }
    }
    const total = C[n * W + m];
    if (total === 0) return 0;

    for (let k = 0; k <= m; k++) D[n * W + k] = 0;
    D[n * W + m] = 1;
    for (let i = n - 1; i >= 0; i--) {
      const row = i * W;
      const next = (i + 1) * W;
      const cellFilled = v[i] === FILLED;
      for (let k = m; k >= 0; k--) {
        let t = cellFilled ? 0 : D[next + k];
        if (k < m) {
          const len = b[k];
          const e = i + len;
          if (e <= n && noEmpty[e] - noEmpty[i] === 0) {
            if (e === n) {
              if (k === m - 1) t += 1;
            } else if (v[e] !== FILLED) {
              t += D[(e + 1) * W + (k + 1)];
            }
          }
        }
        D[row + k] = t > CAP ? CAP : t;
      }
    }

    // emptyCount[j] = sum_k C[j][k] * D[j+1][k]
    for (let j = 0; j < n; j++) {
      if (v[j] === FILLED) continue;
      let s = 0;
      const crow = j * W;
      const drow = (j + 1) * W;
      for (let k = 0; k <= m; k++) {
        const a = C[crow + k];
        if (a) {
          const d = D[drow + k];
          if (d) {
            s += a * d;
            if (s >= CAP) { s = CAP; break; }
          }
        }
      }
      emptyCount[j] = s;
    }
    // fillCount via per-block feasible starts with a difference array.
    const diff = this.diff;
    for (let j = 0; j <= n; j++) diff[j] = 0;
    for (let k = 0; k < m; k++) {
      const len = b[k];
      for (let s = 0; s + len <= n; s++) {
        if (noEmpty[s + len] - noEmpty[s] !== 0) continue;
        let ways;
        if (s === 0) {
          if (k !== 0) continue;
          ways = 1;
        } else {
          if (v[s - 1] === FILLED) continue;
          ways = C[(s - 1) * W + k];
          if (!ways) continue;
        }
        const e = s + len;
        let suf;
        if (e === n) {
          if (k !== m - 1) continue;
          suf = 1;
        } else {
          if (v[e] === FILLED) continue;
          suf = D[(e + 1) * W + (k + 1)];
          if (!suf) continue;
        }
        const w = ways * suf;
        if (w) {
          diff[s] += w;
          diff[e] -= w;
        }
      }
    }
    let run = 0;
    for (let j = 0; j < n; j++) {
      run += diff[j];
      fillCount[j] = run >= CAP ? CAP : run;
    }
    for (let j = 0; j < n; j++) {
      if (v[j] === EMPTY) fillCount[j] = 0;
      if (v[j] === FILLED) emptyCount[j] = 0;
    }
    return total;
  }
}

// Enumerate a line's placements consistent with v, up to `limit`.
// Each placement is the list of block start positions. The count equals
// the DP total whenever the total is at most `limit`.
function enumeratePlacements(v, n, b, limit) {
  const m = b.length;
  const out = [];
  const starts = [];
  function rec(k, pos) {
    if (out.length >= limit) return;
    if (k === m) {
      for (let j = pos; j < n; j++) if (v[j] === FILLED) return;
      out.push(starts.slice());
      return;
    }
    for (let s = pos; s + b[k] <= n; s++) {
      let ok = true;
      for (let j = pos; j < s; j++) if (v[j] === FILLED) { ok = false; break; }
      if (!ok) continue;
      for (let j = s; j < s + b[k]; j++) if (v[j] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      // The separator cell right after this block must not be filled.
      if (s + b[k] < n && v[s + b[k]] === FILLED) continue;
      starts.push(s);
      rec(k + 1, s + b[k] + 1);
      starts.pop();
      if (out.length >= limit) return;
    }
  }
  rec(0, 0);
  return out;
}

// ---------------------------------------------------------------- solver

class Solver {
  constructor(puzzle, budget) {
    this.p = puzzle;
    this.w = puzzle.w;
    this.h = puzzle.h;
    this.nLines = puzzle.h + puzzle.w;
    this.maxN = Math.max(puzzle.w, puzzle.h);
    this.grid = new Int8Array(puzzle.w * puzzle.h);
    this.unknown = puzzle.w * puzzle.h;
    this.budget = budget; // max line solves for this instance
    this.work = 0; // line solves used
    this.exhausted = false;
    let maxM = 0;
    for (const c of puzzle.rows) maxM = Math.max(maxM, c.length);
    for (const c of puzzle.cols) maxM = Math.max(maxM, c.length);
    this.ls = new LineSolver(this.maxN, maxM);
    this.lineBuf = new Int8Array(this.maxN);
    // Cached per-line totals from the latest solve (for branching choice).
    // Invariant: a line's cache is current whenever its cells have not
    // changed since its last solve; propagation enqueues a line whenever
    // one of its cells changes, so caches are current at every fixed point.
    this.lineTotal = new Float64Array(this.nLines);
    this.lineFillFlat = new Float64Array(this.nLines * this.maxN);
    this.lineLen = new Int32Array(this.nLines);
    for (let y = 0; y < puzzle.h; y++) this.lineLen[y] = puzzle.w;
    for (let x = 0; x < puzzle.w; x++) this.lineLen[puzzle.h + x] = puzzle.h;
    this.lineUnknown = new Int32Array(this.nLines);
    for (let li = 0; li < this.nLines; li++) this.lineUnknown[li] = this.lineLen[li];
    this.queue = [];
    this.inQueue = new Uint8Array(this.nLines);
    // Undo frames: each frame stashes, on first touch, the caches of the
    // lines a trial mutates, so backtracking restores them exactly.
    this.frames = [];
    this.frameId = 0;
    this.stashMark = new Int32Array(this.nLines);
  }

  lineClue(li) {
    return li < this.p.h ? this.p.rows[li] : this.p.cols[li - this.p.h];
  }

  lineFill(li) {
    return this.lineFillFlat.subarray(li * this.maxN, (li + 1) * this.maxN);
  }

  // Read line li's cells into this.lineBuf; returns its length.
  readLine(li) {
    const buf = this.lineBuf;
    if (li < this.p.h) {
      const off = li * this.p.w;
      for (let i = 0; i < this.p.w; i++) buf[i] = this.grid[off + i];
      return this.p.w;
    }
    const x = li - this.p.h;
    for (let y = 0; y < this.p.h; y++) buf[y] = this.grid[y * this.p.w + x];
    return this.p.h;
  }

  beginFrame() {
    this.frameId++;
    this.frames.push([]);
  }

  // Stash line li's caches in the current frame, once per frame, before
  // they are mutated. No-op when no frame is active.
  stashLine(li) {
    if (this.frames.length === 0) return;
    if (this.stashMark[li] === this.frameId) return;
    this.stashMark[li] = this.frameId;
    this.frames[this.frames.length - 1].push([
      li,
      this.lineTotal[li],
      this.lineFillFlat.slice(li * this.maxN, (li + 1) * this.maxN),
      this.lineUnknown[li],
    ]);
  }

  restoreFrame() {
    const entries = this.frames.pop();
    for (let i = entries.length - 1; i >= 0; i--) {
      const e = entries[i];
      this.lineTotal[e[0]] = e[1];
      this.lineFillFlat.set(e[2], e[0] * this.maxN);
      this.lineUnknown[e[0]] = e[3];
    }
  }

  discardFrame() {
    this.frames.pop();
  }

  // Set one cell directly (branch/probe). The caller must hold a frame.
  setCellDirect(idx, val) {
    const y = Math.floor(idx / this.p.w);
    const x = idx - y * this.p.w;
    this.stashLine(y);
    this.stashLine(this.p.h + x);
    this.grid[idx] = val;
    this.unknown--;
    this.lineUnknown[y]--;
    this.lineUnknown[this.p.h + x]--;
  }

  // Solve one line; apply deductions to the grid, enqueueing crossed lines.
  // Returns false on contradiction or budget exhaustion.
  solveLine(li) {
    if (this.lineUnknown[li] === 0) {
      // Fully known: verify the line against its clue directly. A line is
      // only ever skipped after this check, so a "solved" grid is verified.
      const n = this.readLine(li);
      const clue = this.lineClue(li);
      let bi = 0;
      let run = 0;
      for (let j = 0; j < n; j++) {
        if (this.lineBuf[j] === FILLED) run++;
        else if (run > 0) {
          if (bi >= clue.length || clue[bi] !== run) return false;
          bi++;
          run = 0;
        }
      }
      if (run > 0) {
        if (bi >= clue.length || clue[bi] !== run) return false;
        bi++;
      }
      if (bi !== clue.length) return false;
      this.stashLine(li);
      this.lineTotal[li] = 1;
      const off = li * this.maxN;
      for (let j = 0; j < n; j++) this.lineFillFlat[off + j] = this.lineBuf[j] === FILLED ? 1 : 0;
      return true;
    }
    const n = this.readLine(li);
    const clue = this.lineClue(li);
    this.work++;
    if (this.work > this.budget) { this.exhausted = true; return false; }
    const total = this.ls.solve(this.lineBuf, n, clue, clue.length);
    this.stashLine(li);
    this.lineTotal[li] = total;
    this.lineFillFlat.set(this.ls.fillCount.subarray(0, n), li * this.maxN);
    if (total === 0) return false;
    const isRow = li < this.p.h;
    const w = this.p.w;
    for (let j = 0; j < n; j++) {
      if (this.lineBuf[j] !== UNKNOWN) continue;
      let val = 0;
      if (this.ls.fillCount[j] === 0) val = EMPTY;
      else if (this.ls.emptyCount[j] === 0) val = FILLED;
      if (!val) continue;
      let idx;
      let cross;
      if (isRow) { idx = li * w + j; cross = this.p.h + j; }
      else { idx = j * w + (li - this.p.h); cross = j; }
      this.stashLine(cross);
      this.grid[idx] = val;
      this.unknown--;
      this.lineUnknown[li]--;
      this.lineUnknown[cross]--;
      if (!this.inQueue[cross]) {
        this.inQueue[cross] = 1;
        this.queue.push(cross);
      }
    }
    return true;
  }

  // Propagate to a fixed point, starting from the given seed lines.
  // Returns 'solved' | 'contradiction' | 'exhausted' | 'open'.
  propagate(seeds) {
    const q = this.queue;
    q.length = 0;
    // A previous propagate may have returned early (contradiction or
    // exhaustion) with lines still flagged in-queue; clear them, or those
    // lines would never be solved again and contradictions would be missed.
    this.inQueue.fill(0);
    for (const li of seeds) {
      if (!this.inQueue[li]) { this.inQueue[li] = 1; q.push(li); }
    }
    let head = 0;
    while (head < q.length) {
      const li = q[head++];
      this.inQueue[li] = 0;
      if (!this.solveLine(li)) {
        if (this.exhausted) return 'exhausted';
        return 'contradiction';
      }
    }
    // Drain the whole queue before declaring solved: a line only counts
    // as verified once it was solved after its last cell changed.
    return this.unknown === 0 ? 'solved' : 'open';
  }

  allLines() {
    const out = [];
    for (let li = 0; li < this.nLines; li++) out.push(li);
    return out;
  }

  // The line with the fewest placements (>1) among lines with unknowns.
  bestLine() {
    let best = -1;
    let bestTotal = Infinity;
    for (let li = 0; li < this.nLines; li++) {
      if (this.lineUnknown[li] === 0) continue;
      const t = this.lineTotal[li];
      if (t > 1 && t < bestTotal) { bestTotal = t; best = li; }
    }
    return best;
  }

  // Depth-first search with propagation at every node.
  // seeds: lines to start propagation from. Returns true on solution.
  search(seeds) {
    const st = this.propagate(seeds);
    if (st === 'solved') return true;
    if (st !== 'open') return false;
    const li = this.bestLine();
    if (li < 0) return false;
    const total = this.lineTotal[li];
    // Branch on the whole line when it has few placements.
    if (total <= LINE_BRANCH_LIMIT) {
      const n = this.readLine(li);
      const clue = this.lineClue(li);
      const lineVals = this.lineBuf.slice(0, n);
      const placements = enumeratePlacements(this.lineBuf, n, clue, LINE_BRANCH_LIMIT);
      if (placements.length === total && placements.length > 1) {
        const isRow = li < this.p.h;
        const savedGrid = this.grid.slice();
        const savedUnknown = this.unknown;
        for (const starts of placements) {
          this.beginFrame();
          this.grid = savedGrid.slice();
          this.unknown = savedUnknown;
          // Apply the placement: set every unknown cell of the line.
          const seeds2 = [li];
          const covered = new Uint8Array(n);
          for (let k = 0; k < starts.length; k++) {
            for (let j = starts[k]; j < starts[k] + clue[k]; j++) covered[j] = 1;
          }
          for (let j = 0; j < n; j++) {
            if (lineVals[j] !== UNKNOWN) continue;
            const idx = isRow ? li * this.p.w + j : j * this.p.w + (li - this.p.h);
            const val = covered[j] ? FILLED : EMPTY;
            this.setCellDirect(idx, val);
            const cross = isRow ? this.p.h + j : j;
            if (!seeds2.includes(cross)) seeds2.push(cross);
          }
          const ok = this.search(seeds2);
          if (ok) { this.discardFrame(); return true; }
          this.restoreFrame();
          this.grid = savedGrid;
          this.unknown = savedUnknown;
          if (this.exhausted) return false;
        }
        this.grid = savedGrid;
        this.unknown = savedUnknown;
        return false;
      }
      // Enumeration disagreed with the DP total: fall through to cell branch.
    }
    // Single-cell branch: the most balanced unknown cell of the best line.
    const n = this.lineLen[li];
    const fill = this.lineFill(li);
    const isRow = li < this.p.h;
    let bestCell = -1;
    let bestScore = Infinity;
    for (let j = 0; j < n; j++) {
      const idx = isRow ? li * this.p.w + j : j * this.p.w + (li - this.p.h);
      if (this.grid[idx] !== UNKNOWN) continue;
      const score = Math.abs(fill[j] / total - 0.5);
      if (score < bestScore) { bestScore = score; bestCell = idx; }
    }
    if (bestCell < 0) return false;
    const y = Math.floor(bestCell / this.p.w);
    const x = bestCell - y * this.p.w;
    const rowTotal = this.lineTotal[y];
    const rowFill = rowTotal > 0 ? this.lineFill(y)[x] / rowTotal : 0.5;
    const first = rowFill >= 0.5 ? FILLED : EMPTY;
    const savedGrid = this.grid.slice();
    const savedUnknown = this.unknown;
    const seeds2 = [y, this.p.h + x];
    for (let t = 0; t < 2; t++) {
      const val = t === 0 ? first : (first === FILLED ? EMPTY : FILLED);
      this.beginFrame();
      this.grid = savedGrid.slice();
      this.unknown = savedUnknown;
      this.setCellDirect(bestCell, val);
      if (this.search(seeds2)) { this.discardFrame(); return true; }
      this.restoreFrame();
      this.grid = savedGrid;
      this.unknown = savedUnknown;
      if (this.exhausted) return false;
    }
    this.grid = savedGrid;
    this.unknown = savedUnknown;
    return false;
  }

  // Full probing: scan unknown cells (most constrained lines first); for
  // each, try both values with propagation. A contradiction on one side
  // forces the other. Repeats scans until a full scan forces nothing.
  // The grid must be at a fixed point on entry. Returns
  // 'solved' | 'contradiction' | 'exhausted' | 'open'.
  probeAll(maxProbes) {
    let probes = 0;
    for (;;) {
      // Candidate cells ordered by their most constrained line.
      const cands = [];
      for (let y = 0; y < this.p.h; y++) {
        for (let x = 0; x < this.p.w; x++) {
          if (this.grid[y * this.p.w + x] !== UNKNOWN) continue;
          const t = Math.min(this.lineTotal[y], this.lineTotal[this.p.h + x]);
          cands.push([t, y * this.p.w + x]);
        }
      }
      cands.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      let forcedAny = false;
      for (const [, cell] of cands) {
        if (this.grid[cell] !== UNKNOWN) continue; // set by an earlier probe
        if (this.exhausted) return 'exhausted';
        if (probes >= maxProbes) return 'open'; // probe cap hit: let search take over
        const y = Math.floor(cell / this.p.w);
        const x = cell - y * this.p.w;
        const seeds = [y, this.p.h + x];
        const savedGrid = this.grid.slice();
        const savedUnknown = this.unknown;
        probes++;
        this.beginFrame();
        this.setCellDirect(cell, FILLED);
        const rFilled = this.propagate(seeds);
        const contraFilled = rFilled === 'contradiction';
        const exFilled = rFilled === 'exhausted';
        this.restoreFrame();
        this.grid = savedGrid;
        this.unknown = savedUnknown;
        let contraEmpty = false;
        if (!contraFilled && !exFilled) {
          this.beginFrame();
          this.grid = savedGrid.slice();
          this.unknown = savedUnknown;
          this.setCellDirect(cell, EMPTY);
          const rEmpty = this.propagate(seeds);
          contraEmpty = rEmpty === 'contradiction';
          const exEmpty = rEmpty === 'exhausted';
          this.restoreFrame();
          this.grid = savedGrid;
          this.unknown = savedUnknown;
          if (exEmpty) return 'exhausted';
        } else if (exFilled) {
          return 'exhausted';
        }
        if (contraFilled && contraEmpty) return 'contradiction'; // cannot happen
        if (contraFilled || contraEmpty) {
          this.grid = savedGrid;
          this.unknown = savedUnknown;
          this.setCellDirect(cell, contraFilled ? EMPTY : FILLED);
          const r = this.propagate(seeds);
          if (r === 'solved') return 'solved';
          if (r !== 'open') return r;
          forcedAny = true;
        }
      }
      if (!forcedAny) return 'open';
    }
  }
}

// ---------------------------------------------------------------- driver

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = !!process.env.MAKEFUN_DEBUG;

// Total work budget for the whole set (line solves). Calibrated so the
// practice set runs in roughly a third of the 60 s wall on the grader.
const TOTAL_WORK = 700000;

function gridText(solver) {
  const { w, h } = solver.p;
  const out = [];
  for (let y = 0; y < h; y++) {
    let row = '';
    for (let x = 0; x < w; x++) row += solver.grid[y * w + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function totalWork(solvers) {
  let t = 0;
  for (const e of solvers) t += e.solver.work;
  return t;
}

function main() {
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => ({
    id,
    puzzle: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
  }));

  const solvers = [];
  // Phase A: propagate-only on every instance (cheap; solves the easy ones).
  for (const { id, puzzle } of puzzles) {
    const s = new Solver(puzzle, TOTAL_WORK);
    const st = s.propagate(s.allLines());
    solvers.push({ id, solver: s, done: st === 'solved' });
    if (DEBUG) console.error(id, 'phaseA', st, 'work', s.work, 'unknown', s.unknown);
  }
  // Phase B: probe + search the unsolved ones, splitting remaining budget.
  for (const entry of solvers) {
    if (entry.done) continue;
    const remaining = solvers.filter((e) => !e.done).length;
    const workLeft = TOTAL_WORK - totalWork(solvers);
    const share = Math.max(20000, Math.floor(workLeft / remaining));
    const s = entry.solver;
    s.budget = s.work + share;
    s.exhausted = false;
    const pr = s.probeAll(800);
    if (DEBUG) console.error(entry.id, 'probe', pr, 'work', s.work, 'unknown', s.unknown);
    if (pr === 'solved') { entry.done = true; continue; }
    if (pr === 'exhausted') continue;
    if (pr === 'contradiction') continue;
    s.exhausted = false;
    if (s.search(s.allLines())) entry.done = true;
    if (DEBUG) console.error(entry.id, 'search done', entry.done, 'work', s.work, 'unknown', s.unknown);
  }

  for (const { id, solver } of solvers) {
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(solver));
  }
}

main();
