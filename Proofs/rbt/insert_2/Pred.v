(* Translation of etna-rbt/insert_2/check/src/pred.rs (blind predicate; i32 -> Z). Literal
   (`k > y` is written `y <? k`). *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; v : Z; t : Tree }.

Fixpoint spine_stop (k : Z) (t : Tree) : option (Z * Z) :=
  match t with E => None | T _ a y vy _ => if k <? y then spine_stop k a else Some (y, vy) end.

Fixpoint lookup (k : Z) (t : Tree) : option Z :=
  match t with
  | E => None
  | T _ a y vy b => if k <? y then lookup k a else if y <? k then lookup k b else Some vy
  end.

Definition member (x : Input) : bool :=
  match spine_stop x.(k) x.(t) with
  | None => false
  | Some (y, vy) =>
      if y =? x.(k) then false
      else match lookup x.(k) x.(t) with
           | None => true
           | Some vk => negb (vy =? x.(v)) || negb (vk =? x.(v))
           end
  end.
