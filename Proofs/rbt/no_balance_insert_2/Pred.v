(* Translation of etna-rbt/no_balance_insert_2/check/src/pred.rs (blind predicate; i32 -> Z).
   NON-LITERAL (syntax only): the mutually recursive ins_red_root / ins_red_red are one
   Fixpoint (ins_red_root) with ins_red_red inlined at its single call site, plus ins_red_red
   defined from it; `ins_red_red_eq` states Rust's equation. *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; v : Z; t : Tree }.

Definition is_red (t : Tree) : bool := match t with T R _ _ _ _ => true | _ => false end.

Fixpoint ins_red_root (k : Z) (t : Tree) : bool :=
  match t with
  | E => true
  | T R _ _ _ _ => true
  | T B a y _ _ =>
      (k <? y) &&
      (* ins_red_red(k, a) *)
      match a with
      | T R a' y' _ b' => if k <? y' then ins_red_root k a' else if y' <? k then ins_red_root k b' else false
      | _ => false
      end
  end.

Definition ins_red_red (k : Z) (t : Tree) : bool :=
  match t with
  | T R a y _ b => if k <? y then ins_red_root k a else if y <? k then ins_red_root k b else false
  | _ => false
  end.

Lemma ins_red_root_eq k t :
  ins_red_root k t = match t with E => true | T R _ _ _ _ => true | T B a y _ _ => (k <? y) && ins_red_red k a end.
Proof. destruct t as [|[] a y vy b]; reflexivity. Qed.

Fixpoint missed_right_balance (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T c a y _ b =>
      if k <? y then missed_right_balance k a
      else if y <? k then
        let here := match c with B => is_red b && ins_red_red k b | R => false end in
        here || missed_right_balance k b
      else false
  end.

Definition member (x : Input) : bool := missed_right_balance x.(k) x.(t).
