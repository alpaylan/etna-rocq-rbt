(* Translation of etna-rbt/miscolor_insert/check/src/pred.rs (blind predicate; i32 -> Z). Literal. *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; v : Z; t : Tree }.

Definition non_empty (t : Tree) : bool := match t with E => false | T _ _ _ _ _ => true end.

Fixpoint contains (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T _ a y _ b => if k <? y then contains k a else if y <? k then contains k b else true
  end.

Definition member (x : Input) : bool := non_empty x.(t) && negb (contains x.(k) x.(t)).
