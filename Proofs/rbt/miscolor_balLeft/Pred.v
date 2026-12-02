(* Translation of etna-rbt/miscolor_balLeft/check/src/pred.rs (blind predicate; i32 -> Z). Literal. *)
From Coq Require Import ZArith Bool Arith.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; t : Tree }.

Definition is_red (t : Tree) : bool := match t with T R _ _ _ _ => true | _ => false end.
Definition is_black (t : Tree) : bool := match t with T B _ _ _ _ => true | _ => false end.

Fixpoint join_red (a b : Tree) : bool :=
  match a, b with
  | E, _ => is_red b
  | _, E => is_red a
  | T B al _ _ ar, T B bl _ _ br => join_red ar bl || is_red al || is_red br
  | _, _ => true
  end.

Fixpoint del_red (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T R _ _ _ _ => true
  | T B a y _ b =>
      if k =? y then join_red a b
      else if k <? y then
        if negb (is_black a) || del_red k a then true
        else match b with T B bl _ _ br => is_red bl || is_red br | _ => true end
      else
        if negb (is_black b) || del_red k b then true
        else match a with T B al _ _ ar => is_red al || is_red ar | _ => true end
  end.

Fixpoint hits (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T _ a y _ b =>
      if k <? y then
        if is_black a then hits k a || (negb (del_red k a) && is_red b) else hits k a
      else if y <? k then hits k b
      else false
  end.

Definition member (x : Input) : bool := hits x.(k) x.(t).
