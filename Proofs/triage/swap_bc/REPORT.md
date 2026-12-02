# swap_bc: bug predicate report

**b in English.** On the search path of k in t, some black node with key y has
a red right child (key z, left child l), with y < k < z and l a non-empty black
node, and inserting k into l turns l's root red. That happens when k is fresh
and below l it reaches a red node whose child, on k's path, ends up with a red
root. Then `ins` gives back a red-red right spine `T R (T R b' _ _ c') z _ _`
whose b' and c' are both non-empty black trees. The mutated third case of
`balance` swaps them, so the in-order list is no longer sorted, and
InsertModel and InsertValid fail. When l is E, b' = c' = E and the swap does
nothing. That is why the witness's inner firing at node 30 does no harm.

**Size and style.** Four small definitions: the mutually recursive
`redRedAfter`/`redRootAfter`, plus `firesHere`, `hit` and `member`, about 40
lines. Style: **structural**. The buggy code is never run, and `v` is ignored.

**Checker** (`check/Check.v`, run with `python3 check/run.py Check.v` from
`check/`). It has its own copy of the INFO.md buggy code and spec, and it
enumerates every valid RB tree on every subset of the keys {10,...,110}:
51,242 trees. For each tree it tries k in {0,5,...,115}, with v = 1, and checks
InsertPost at each of those k'. That is 1,229,808 cases.
|member| = 36,872, |not P| = 36,872, unsound (member and P) = 0, misses = 0.
At 8 keys (2,489 trees, 44,802 cases) the counts are 420 / 420 / 0 / 0. The
witness gives member = true and P = false.

**Pull-apart inputs.** None. On the enumerated inputs b matches ¬P exactly.
The reason: Sb differs from the presumed fix only when case 3 fires with
(b', c') not both E. Once that happens, the subtree being moved stays one
contiguous block and is out of order inside, so later balancing cannot put it
back in order.

**Fix guess.** Case 3 of `balance` should be
`| B, a, x, vx, (T R (T R b y vy c) z vz d) => T R (T B a x vx b) y vy (T B c z vz d)`,
with b and c not swapped.
