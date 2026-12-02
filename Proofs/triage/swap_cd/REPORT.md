# swap_cd: bug predicate report

**b in English.** On the search path of k in t, some black node has the shape
`T B (T R l y _ c) z _ d` with k < y (so k goes left twice), and inserting k
into l gives l a red root. That happens when l is E, or l is black and a
rotation happens inside it, as `redRootAfter` describes (the same helper as in
swap_bc). Also, c and d are not both E. Then `ins` hands `balance` a red-red
left spine, and the mutated first case rebuilds the right half as
`T B d z _ c` instead of `T B c z _ d`. When c or d is non-empty this breaks
BST order (keys of c are below z, keys of d above), so InsertModel and
InsertValid fail. When c = d = E the swap does nothing. Example:
`T B (T R E 2 0 E) 3 0 E` with k = 1.

**Size and style.** Five small definitions: `redRedAfter`/`redRootAfter`,
`isE`, `firesHere`, `hit` and `member`, about 45 lines. Style:
**structural**. The buggy code is never run, and `v` is ignored.

**Checker** (`check/Check.v`, run with `python3 run.py Check.v` from
`check/`). It has its own copy of the INFO.md buggy code and spec, and it
enumerates every valid RB tree on every subset of the keys {10,...,110}:
51,242 trees. For each tree it tries k in {0,5,...,115}, with v = 1, and checks
InsertPost at each of those k'. That is 1,229,808 cases.
|member| = 78,602, |not P| = 78,602, unsound = 0, misses = 0. The witness
(k = 1, t = `T B (T R E 2 0 E) 3 0 (T R E 4 0 E)`) gives member = true and
P = false.

**Pull-apart inputs.** None on the enumerated inputs; b matches ¬P exactly.
The `c, d not both E` clause is the only place b and "case 1 fires" part ways.

**Fix guess.** Case 1 of `balance` should be
`| B, (T R (T R a x vx b) y vy c), z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)`.
