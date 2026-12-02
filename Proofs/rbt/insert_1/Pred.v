(* Translation of etna-rbt/insert_1/check/src/pred.rs (blind predicate; i32 -> Z). Literal. *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; v : Z; t : Tree }.

Definition is_leaf_node (t : Tree) : bool :=
  match t with E => false | T _ a _ _ b => match a, b with E, E => true | _, _ => false end end.

Definition only_key_is (t : Tree) (k : Z) : bool :=
  match t with T _ _ y _ _ => is_leaf_node t && (y =? k) | E => false end.

Definition member (x : Input) : bool :=
  let nonempty := match x.(t) with E => false | _ => true end in
  nonempty && negb (only_key_is x.(t) x.(k)).
