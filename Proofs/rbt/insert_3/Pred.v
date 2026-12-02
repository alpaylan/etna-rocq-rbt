(* Translation of etna-rbt/insert_3/check/src/pred.rs (blind predicate; i32 -> Z). Literal. *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; v : Z; t : Tree }.

Fixpoint key_with_other_value (k v : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T _ a y vy b =>
      if k <? y then key_with_other_value k v a
      else if y <? k then key_with_other_value k v b
      else negb (vy =? v)
  end.

Definition member (x : Input) : bool := key_with_other_value x.(k) x.(v) x.(t).
