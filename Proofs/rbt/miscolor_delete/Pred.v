(* Translation of etna-rbt/miscolor_delete/check/src/pred.rs (blind predicate; i32 -> Z,
   the u8 class constants -> nat). NON-LITERAL (syntax only): join_class's arm
   (a, T(R, b, _, _, c)) recurses on (t1, b), so join_class is a Fixpoint on t1 with a nested
   fix on t2; join_class_eq states Rust's equation. *)
From Coq Require Import ZArith Bool Arith.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; t : Tree }.

Definition BLACKISH : nat := 0.
Definition RED_OK : nat := 1.
Definition RED_RED : nat := 2.

Definition is_red (t : Tree) : bool := match t with T R _ _ _ _ => true | _ => false end.
Definition is_black_node (t : Tree) : bool := match t with T B _ _ _ _ => true | _ => false end.
Definition has_red_child (t : Tree) : bool := match t with T _ a _ _ b => is_red a || is_red b | E => false end.

Definition red_over (l_red r_red : bool) : nat := if l_red || r_red then RED_RED else RED_OK.

Definition bal_left_class (tl_class : nat) (tr : Tree) : nat :=
  if negb (Nat.eqb tl_class BLACKISH) then red_over false (is_red tr)
  else match tr with
       | T B a _ _ b => if is_red a || is_red b then RED_OK else BLACKISH
       | T R l _ _ c =>
           if negb (is_black_node l) || negb (is_black_node c) then BLACKISH
           else if has_red_child c then RED_RED else RED_OK
       | E => BLACKISH
       end.

Definition bal_right_class (tl : Tree) (tr_class : nat) : nat :=
  if negb (Nat.eqb tr_class BLACKISH) then red_over (is_red tl) false
  else match tl with
       | T B a _ _ b => if is_red a || is_red b then RED_OK else BLACKISH
       | T R a _ _ r =>
           if negb (is_black_node r) || negb (is_black_node a) then BLACKISH
           else if has_red_child a then RED_RED else RED_OK
       | E => BLACKISH
       end.

Definition red_over_input (t : Tree) : nat :=
  match t with T R a _ _ b => red_over (is_red a) (is_red b) | _ => BLACKISH end.

Fixpoint join_class (t1 t2 : Tree) {struct t1} : nat :=
  let fix inner (t2 : Tree) : nat :=
    match t1, t2 with
    | E, a => red_over_input a
    | a, E => red_over_input a
    | T R _ _ _ _, T R _ _ _ _ => RED_RED
    | T B a _ _ b, T B c _ _ d =>
        if negb (Nat.eqb (join_class b c) BLACKISH) then RED_OK
        else if is_red a then RED_OK
        else if is_red d then RED_OK
        else BLACKISH
    | _, T R b _ _ c => red_over (negb (Nat.eqb (inner b) BLACKISH)) (is_red c)
    | T R a _ _ b, c => red_over (is_red a) (negb (Nat.eqb (join_class b c) BLACKISH))
    end in
  inner t2.

Lemma join_class_eq t1 t2 :
  join_class t1 t2 =
  match t1, t2 with
  | E, a => red_over_input a
  | a, E => red_over_input a
  | T R _ _ _ _, T R _ _ _ _ => RED_RED
  | T B a _ _ b, T B c _ _ d =>
      if negb (Nat.eqb (join_class b c) BLACKISH) then RED_OK
      else if is_red a then RED_OK
      else if is_red d then RED_OK
      else BLACKISH
  | a, T R b _ _ c => red_over (negb (Nat.eqb (join_class a b) BLACKISH)) (is_red c)
  | T R a _ _ b, c => red_over (is_red a) (negb (Nat.eqb (join_class b c) BLACKISH))
  end.
Proof. destruct t1 as [|[] ? ? ? ?]; destruct t2 as [|[] ? ? ? ?]; reflexivity. Qed.

Fixpoint del_class (k : Z) (t : Tree) : nat :=
  match t with
  | E => BLACKISH
  | T _ a y _ b =>
      if k <? y then
        if is_black_node a then bal_left_class (del_class k a) b
        else red_over (negb (Nat.eqb (del_class k a) BLACKISH)) (is_red b)
      else if y <? k then
        if is_black_node b then bal_right_class a (del_class k b)
        else red_over (is_red a) (negb (Nat.eqb (del_class k b) BLACKISH))
      else join_class a b
  end.

Definition member (x : Input) : bool := Nat.eqb (del_class x.(k) x.(t)) RED_RED.
