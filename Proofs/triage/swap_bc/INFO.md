# etna-rocq-rbt swap_bc: what the triager knows

The ETNA Rocq red-black tree workload (`etna-rocq-rbt`, commit 80901a5e: an Okasaki-style
red-black tree of `Z` keys to `Z` values, with Kahrs-style deletion) with one injected bug,
mutant `swap_bc`. You know the buggy code, the properties it breaks and failing inputs; you do not
know the fix. This mutant has no Rust counterpart.

## The buggy function S = `insert(k, v, t)`, x = (k, v, t)

The bug is in `balance`, the rebalancing helper that `insert`'s recursion `ins` calls at every
level (`delete`'s `balLeft`/`balRight` call it too). The code as it is now (Gallina, as in
`rocq-etna/rbt/gen/Sb_swap_bc.v`; `a <?? b` is `Z_lt_le_dec a b`, i.e. a < b):

```coq
Definition blacken (t: Tree) : Tree :=
    match t with
    | E => E
    | (T _ a x vx b) => T B a x vx b
    end.

Definition balance (col: Color) (tl: Tree) (key: Z) (val: Z) (tr: Tree) : Tree :=
    match col, tl, key, val, tr with
    
    | B, (T R (T R a x vx b) y vy c), z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)
    
    | B, (T R a x vx (T R b y vy c)), z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)
    
    | B, a, x, vx, (T R (T R b y vy c) z vz d) => T R (T B a x vx c) y vy (T B b z vz d)
    
    | B, a, x, vx, (T R b y vy (T R c z vz d)) => T R (T B a x vx b) y vy (T B c z vz d)
    | rb, a, x, vx, b => T rb a x vx b
    end.

Fixpoint insert (key: Z) (val: Z) (t: Tree) : Tree :=
    let fix ins (x: Z) (vx: Z) (s: Tree) : Tree :=
    match x, vx, s with
    | x, vx, E =>
    
    T R E x vx E
    
    | x, vx, (T rb a y vy b) =>
    
    if x <?? y then balance rb (ins x vx a) y vy b
    else if y <?? x then balance rb a y vy (ins x vx b)
    else T rb a y vx b
    
    end
    in blacken (ins key val t).
```

## Validity

An input is valid when `isRBT t = true` (Spec.v):

```coq
Fixpoint isBST (t: Tree) : bool :=
    let fix every (p : Z -> bool) (t: Tree) : bool :=
        match t with
        | E => true
        | (T _ a x _ b) => andb (andb (p x) (every p a)) (every p b)
        end in
    match t with
    | E => true
    | (T _ a x _ b) =>
  (* -- Difference from SC: don't allow repeated keys. *)
        every (Z.gtb x) a && every (Z.ltb x) b && isBST a && isBST b
    end.

(* -- "No red node has a red parent." *)
Fixpoint noRedRed (t: Tree) : bool :=
    let fix blackRoot (t: Tree) : bool :=
        match t with
        | (T R _ _ _ _) => false
        | _ => true
        end in
    match t with
    | E => true
    | (T B a _ _ b) => noRedRed a && noRedRed b
    | (T R a _ _ b) => blackRoot a && blackRoot b && noRedRed a && noRedRed b
    end.


(* -- "Every path from the root to an empty node contains the same number of black nodes." *)
Definition consistentBlackHeight  (t: Tree) : bool :=
    let fix go (t: Tree) : (bool * Z) :=
        match t with
        | E => (true, 1)
        | T rb a x _ b =>
            let (aBool, aHeight) := go a in
            let (bBool, bHeight) := go b in
            let isBlack (rb: Color) : Z :=
                match rb with
                | B => 1
                | R => 0
                end in

        (andb (andb aBool bBool) (aHeight =? bHeight), aHeight + isBlack rb)
        end in
    fst (go t).

Definition isRBT (t: Tree) : bool :=
    isBST t && consistentBlackHeight t && noRedRed t.
```

## The property P

etna.toml lists, for `swap_bc`: InsertValid, InsertModel, InsertPost, DeleteValid, DeletePost,
DeleteModel, DeleteDelete, DeleteInsert, InsertDelete, InsertInsert. Its witnesses are
placeholders (`(E 0 0)` etc.), none of which fails. For S = insert, P(x) is: the insert
properties at x hold (an instance returning `None`, i.e. an invalid t, holds; `Some false` is a
failure; k' ranges over all keys):

```coq
Definition prop_InsertValid  (t: Tree) (k: Z) (v: Z) :=
  isRBT t -=> isRBT (insert k v t).

Definition prop_InsertPost  (t: Tree) (k: Z) (k': Z) (v: Z) :=
  isRBT t
    -=> (
    let v' := find k' (insert k v t) in
    if k =? k' then (v' = Some v)?
    else (v' = find k' t)?)
.

Definition deleteKey  (k: Z) (l: list (Z * Z)): list (Z * Z) :=
  filter (fun x => negb (fst x =? k)) l.

  Fixpoint L_insert (kv: Z * Z) (l: list (Z * Z)) : list (Z * Z) :=
    match l with
    | nil => [kv]
    | (k, v)::xs =>
      if fst kv =? k then (fst kv, snd kv)::xs
      else if fst kv <? k then (fst kv, snd kv)::l
      else (k, v)::(L_insert kv xs)
    end.


Definition prop_InsertModel  (t: Tree) (k: Z) (v: Z) :=
  isRBT t
    -=> 
    ((toList (insert k v t)) = (L_insert (k, v) (deleteKey k (toList t))))?.
```

(`b -=> r` is QuickChick's `implies`: `None` when `b` is false, else `r` as an `option bool`.)

## Witnesses (computed with `vm_compute` on the buggy code)

- x = (k := 35, v := 0, t := `(T B (T B E 10 0 E) 20 0 (T R (T B E 30 0 (T R E 40 0 E)) 50 0 (T B E 60 0 E)))`), a valid input (`isRBT t = true`).
  `insert 35 0 t` = `(T B (T B (T B E 10 0 E) 20 0 (T B E 40 0 E)) 35 0 (T B (T B E 30 0 E) 50 0 (T B E 60 0 E)))`.
  InsertPost fails at k' = 30 and at k' = 40 (`Some false`); InsertModel = `Some false`; InsertValid = `Some false` (the output is not a BST: 40 is left of 35 and 30 right of it).

## Your task

Write a predicate b over x = (k, v, t) (only valid inputs need to be classified) for the claims
BUG SOUNDNESS valid ∧ b ⇒ ¬P on the buggy code and FIX SOUNDNESS ¬b ⇒ Sb(x) = Sf(x), where Sf
is the correct code (which you do not have). Put it in `pred.v` next to this file, as Gallina
over `RE.rbt.gen.Base.Tree` with `Z` keys, defining `member : Z -> Z -> Tree -> bool`.
