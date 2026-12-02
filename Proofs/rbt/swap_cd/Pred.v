(* Bug predicate b for etna-rocq-rbt mutant swap_cd (S = insert k v t).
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

(* A tree is E. *)
Definition isE (t: Tree) : bool := match t with E => true | _ => false end.

(* The mutated first balance case fires, non-trivially, at a black node
   T B (T R l y _ c) z _ d: k goes left then left (k < y < z), ins k l comes
   back red-rooted (a red-red left spine), so balance rebuilds the right half
   as T B d z _ c instead of T B c z _ d; that matters unless c = d = E. *)
Definition firesHere (k: Z) (n: Tree) : bool :=
  match n with
  | T B (T R l y _ c) _ _ d =>
      (k <? y) && redRootAfter k l && negb (isE c && isE d)
  | _ => false
  end.

(* Some node on k's search path is a nontrivial firing point. *)
Fixpoint hit (k: Z) (t: Tree) : bool :=
  match t with
  | E => false
  | T _ a y _ b =>
      if k <? y then firesHere k t || hit k a
      else if y <? k then hit k b
      else false
  end.

Definition member (k: Z) (v: Z) (t: Tree) : bool := hit k t.
