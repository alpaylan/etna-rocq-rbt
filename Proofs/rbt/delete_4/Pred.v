(* Translation of etna-rbt/delete_4/check/src/pred.rs (blind predicate; i32 -> Z). Literal. *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; t : Tree }.

Definition nonempty_root_not_k (k : Z) (t : Tree) : bool :=
  match t with E => false | T _ _ y _ _ => negb (y =? k) end.

Definition member (x : Input) : bool := nonempty_root_not_k x.(k) x.(t).
