(* Bug predicate b for etna-rocq-rbt mutant swap_bc (S = insert k v t).
   Style: structural (a condition on the search path of k in t; the buggy
   code is not run). *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

(* ins k on a red-rooted subtree yields a red root with a red child: the
   subtree is red and k descends (k is not its key) into a child whose ins
   result is red-rooted. Children of a red node are black/E in a valid tree. *)
Fixpoint redRedAfter (k: Z) (t: Tree) : bool :=
  match t with
  | T R l z _ r =>
      if k <? z then redRootAfter k l
      else if z <? k then redRootAfter k r
      else false
  | _ => false
  end
(* ins k on t yields a red root: E (fresh red leaf), any red node, or a black
   node where the child k descends into becomes red-red (so balance rotates). *)
with redRootAfter (k: Z) (t: Tree) : bool :=
  match t with
  | E => true
  | T R _ _ _ _ => true
  | T B a y _ b =>
      if k <? y then redRedAfter k a
      else if y <? k then redRedAfter k b
      else false
  end.

(* The mutated third balance case fires with non-empty swapped subtrees at a
   black node whose right child is red (T R l z _ _), k goes right then left
   (y < k < z), and l is a non-empty black node that ins rotates into a red
   root T R (T B ..) _ _ (T B ..): those two black subtrees get swapped. *)
Definition firesHere (k: Z) (c: Color) (y: Z) (r: Tree) : bool :=
  match c, r with
  | B, T R ((T B _ _ _ _) as l) z _ _ =>
      (y <? k) && (k <? z) && redRootAfter k l
  | _, _ => false
  end.

(* Some node on k's search path is a nontrivial firing point. *)
Fixpoint hit (k: Z) (t: Tree) : bool :=
  match t with
  | E => false
  | T c a y _ b =>
      if k <? y then hit k a
      else if y <? k then firesHere k c y b || hit k b
      else false
  end.

Definition member (k: Z) (v: Z) (t: Tree) : bool := hit k t.
