(* Translation of etna-rbt/delete_5/check/src/pred.rs (blind predicate; i32 -> Z). Literal. *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; t : Tree }.

Fixpoint contains (k : Z) (t : Tree) : bool :=
  match t with E => false | T _ a y _ b => (y =? k) || contains k a || contains k b end.

Definition root_is (k : Z) (t : Tree) : bool :=
  match t with E => false | T _ _ y _ _ => y =? k end.

Definition member (x : Input) : bool := contains x.(k) x.(t) && negb (root_is x.(k) x.(t)).
