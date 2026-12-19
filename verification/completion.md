# Completion of the original thirteen targets

This is a summary of the record written when the original run finished on 2026-11-15 (UTC). It covers the
thirteen targets and the earlier Challenge, before the Mathlib version of Theorem 10.18 was added.

- All thirteen targets were proved. The library then had 499 Lean source files, and all 499 modules built
  without skipping any, on a copy of the pinned Lean 4.35.0 / Mathlib environment.
- Each target statement was reviewed against the paper by a worker that did not write it. All thirteen
  reviews ended with `Verdict: locked` (see [`../reviews/`](../reviews)).
- The comparator accepted the thirteen statements of the earlier Challenge exactly. The only permitted axioms
  were `propext`, `Classical.choice` and `Quot.sound`.
- In the final production run, each of the 16 check groups replayed the export in six kernels: 96 of 96 runs
  succeeded. The verified source commit was `2ae6f163e73d5a2b6ab4c1c1422c026c3741fb3b`.
- This historical run disabled the comparator sandbox, with the human's explicit approval, and kept the
  warning `WARNING: Sandbox disabled, this run is not trustworthy.` It therefore trusts the local export and
  check processes and gives no isolation against malicious code. The current Theorem 10.18 check runs with
  the sandbox; see [`theorem-10.18-comparator.md`](theorem-10.18-comparator.md).

The detailed stage log of that run is in [`final-verification.md`](final-verification.md). Run directories it
mentions (`local/...`, `coord/...`) were machine-local and are not part of this repository.
