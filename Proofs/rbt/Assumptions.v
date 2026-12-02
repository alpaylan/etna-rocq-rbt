(* Print Assumptions for every claim theorem of the RBT mutants. *)
From RE.rbt Require RbtSf.
From RE.rbt.insert_1 Require Claims.
From RE.rbt.insert_2 Require Claims.
From RE.rbt.insert_3 Require Claims.
From RE.rbt.delete_4 Require Claims.
From RE.rbt.delete_5 Require Claims.
From RE.rbt.miscolor_insert Require Claims.
From RE.rbt.no_balance_insert_1 Require Claims.
From RE.rbt.no_balance_insert_2 Require Claims.
From RE.rbt.miscolor_delete Require Claims.
From RE.rbt.miscolor_balRight Require Claims.
From RE.rbt.miscolor_balLeft Require Claims.
From RE.rbt.miscolor_join_1 Require Claims.
From RE.rbt.miscolor_join_2 Require Claims.
From RE.rbt.swap_bc Require Claims.
From RE.rbt.swap_cd Require Claims.
Print Assumptions RE.rbt.RbtSf.insert_valid.
Print Assumptions RE.rbt.RbtSf.delete_correct.
Print Assumptions RE.rbt.RbtSf.sf_InsertPost.
Print Assumptions RE.rbt.RbtSf.sf_InsertModel.
Print Assumptions RE.rbt.RbtSf.sf_InsertValid.
Print Assumptions RE.rbt.RbtSf.sf_DeletePost.
Print Assumptions RE.rbt.RbtSf.sf_DeleteModel.
Print Assumptions RE.rbt.RbtSf.sf_DeleteValid.
Print Assumptions RE.rbt.insert_1.Claims.bug_soundness.
Print Assumptions RE.rbt.insert_1.Claims.bug_soundness_P.
Print Assumptions RE.rbt.insert_1.Claims.fix_soundness.
Print Assumptions RE.rbt.insert_1.Claims.fix_correctness.
Print Assumptions RE.rbt.insert_1.Claims.fix_correctness_P.
Print Assumptions RE.rbt.insert_1.Claims.footprint_sound.
Print Assumptions RE.rbt.insert_1.Claims.footprint_exact.
Print Assumptions RE.rbt.insert_2.Claims.bug_soundness.
Print Assumptions RE.rbt.insert_2.Claims.bug_soundness_P.
Print Assumptions RE.rbt.insert_2.Claims.fix_soundness.
Print Assumptions RE.rbt.insert_2.Claims.fix_correctness.
Print Assumptions RE.rbt.insert_2.Claims.fix_correctness_P.
Print Assumptions RE.rbt.insert_2.Claims.footprint_sound.
Print Assumptions RE.rbt.insert_2.Claims.footprint_exact.
Print Assumptions RE.rbt.insert_3.Claims.bug_soundness.
Print Assumptions RE.rbt.insert_3.Claims.bug_soundness_P.
Print Assumptions RE.rbt.insert_3.Claims.fix_soundness.
Print Assumptions RE.rbt.insert_3.Claims.fix_correctness.
Print Assumptions RE.rbt.insert_3.Claims.fix_correctness_P.
Print Assumptions RE.rbt.insert_3.Claims.footprint_sound.
Print Assumptions RE.rbt.insert_3.Claims.footprint_exact.
Print Assumptions RE.rbt.delete_4.Claims.bug_soundness.
Print Assumptions RE.rbt.delete_4.Claims.bug_soundness_P.
Print Assumptions RE.rbt.delete_4.Claims.fix_soundness.
Print Assumptions RE.rbt.delete_4.Claims.fix_correctness.
Print Assumptions RE.rbt.delete_4.Claims.fix_correctness_P.
Print Assumptions RE.rbt.delete_4.Claims.footprint_sound.
Print Assumptions RE.rbt.delete_4.Claims.footprint_exact.
Print Assumptions RE.rbt.delete_5.Claims.bug_soundness.
Print Assumptions RE.rbt.delete_5.Claims.bug_soundness_P.
Print Assumptions RE.rbt.delete_5.Claims.fix_soundness.
Print Assumptions RE.rbt.delete_5.Claims.fix_correctness.
Print Assumptions RE.rbt.delete_5.Claims.fix_correctness_P.
Print Assumptions RE.rbt.delete_5.Claims.footprint_sound.
Print Assumptions RE.rbt.delete_5.Claims.footprint_exact.
Print Assumptions RE.rbt.miscolor_insert.Claims.bug_soundness.
Print Assumptions RE.rbt.miscolor_insert.Claims.bug_soundness_P.
Print Assumptions RE.rbt.miscolor_insert.Claims.fix_soundness.
Print Assumptions RE.rbt.miscolor_insert.Claims.fix_correctness.
Print Assumptions RE.rbt.miscolor_insert.Claims.fix_correctness_P.
Print Assumptions RE.rbt.miscolor_insert.Claims.footprint_sound.
Print Assumptions RE.rbt.miscolor_insert.Claims.footprint_exact.
Print Assumptions RE.rbt.no_balance_insert_1.Claims.bug_soundness.
Print Assumptions RE.rbt.no_balance_insert_1.Claims.bug_soundness_P.
Print Assumptions RE.rbt.no_balance_insert_1.Claims.fix_soundness.
Print Assumptions RE.rbt.no_balance_insert_1.Claims.fix_correctness.
Print Assumptions RE.rbt.no_balance_insert_1.Claims.fix_correctness_P.
Print Assumptions RE.rbt.no_balance_insert_1.Claims.footprint_sound.
Print Assumptions RE.rbt.no_balance_insert_1.Claims.footprint_exact.
Print Assumptions RE.rbt.no_balance_insert_2.Claims.bug_soundness.
Print Assumptions RE.rbt.no_balance_insert_2.Claims.bug_soundness_P.
Print Assumptions RE.rbt.no_balance_insert_2.Claims.fix_soundness.
Print Assumptions RE.rbt.no_balance_insert_2.Claims.fix_correctness.
Print Assumptions RE.rbt.no_balance_insert_2.Claims.fix_correctness_P.
Print Assumptions RE.rbt.no_balance_insert_2.Claims.footprint_sound.
Print Assumptions RE.rbt.no_balance_insert_2.Claims.footprint_exact.
Print Assumptions RE.rbt.miscolor_delete.Claims.bug_soundness.
Print Assumptions RE.rbt.miscolor_delete.Claims.bug_soundness_P.
Print Assumptions RE.rbt.miscolor_delete.Claims.refined_fix_soundness.
Print Assumptions RE.rbt.miscolor_delete.Claims.fix_soundness_P.
Print Assumptions RE.rbt.miscolor_delete.Claims.P_factors.
Print Assumptions RE.rbt.miscolor_delete.Claims.fix_correctness.
Print Assumptions RE.rbt.miscolor_delete.Claims.fix_correctness_P.
Print Assumptions RE.rbt.miscolor_delete.Claims.footprint_iff.
Print Assumptions RE.rbt.miscolor_delete.Claims.footprint_sound.
Print Assumptions RE.rbt.miscolor_delete.Claims.footprint_exact.
Print Assumptions RE.rbt.miscolor_delete.Claims.collateral.
Print Assumptions RE.rbt.miscolor_balLeft.Claims.bug_soundness.
Print Assumptions RE.rbt.miscolor_balLeft.Claims.bug_soundness_P.
Print Assumptions RE.rbt.miscolor_balLeft.Claims.fix_soundness.
Print Assumptions RE.rbt.miscolor_balLeft.Claims.fix_correctness.
Print Assumptions RE.rbt.miscolor_balLeft.Claims.fix_correctness_P.
Print Assumptions RE.rbt.miscolor_balLeft.Claims.footprint_sound.
Print Assumptions RE.rbt.miscolor_balLeft.Claims.footprint_exact.
Print Assumptions RE.rbt.miscolor_balRight.Claims.bug_soundness.
Print Assumptions RE.rbt.miscolor_balRight.Claims.bug_soundness_P.
Print Assumptions RE.rbt.miscolor_balRight.Claims.fix_soundness.
Print Assumptions RE.rbt.miscolor_balRight.Claims.fix_correctness.
Print Assumptions RE.rbt.miscolor_balRight.Claims.fix_correctness_P.
Print Assumptions RE.rbt.miscolor_balRight.Claims.footprint_sound.
Print Assumptions RE.rbt.miscolor_balRight.Claims.footprint_exact.
Print Assumptions RE.rbt.miscolor_join_1.Claims.bug_soundness.
Print Assumptions RE.rbt.miscolor_join_1.Claims.bug_soundness_P.
Print Assumptions RE.rbt.miscolor_join_1.Claims.refined_fix_soundness.
Print Assumptions RE.rbt.miscolor_join_1.Claims.P_factors.
Print Assumptions RE.rbt.miscolor_join_1.Claims.fix_soundness_P.
Print Assumptions RE.rbt.miscolor_join_1.Claims.fix_correctness.
Print Assumptions RE.rbt.miscolor_join_1.Claims.fix_correctness_P.
Print Assumptions RE.rbt.miscolor_join_1.Claims.footprint_sound.
Print Assumptions RE.rbt.miscolor_join_1.Claims.footprint_exact.
Print Assumptions RE.rbt.miscolor_join_1.Claims.footprint_iff.
Print Assumptions RE.rbt.miscolor_join_1.Claims.collateral.
Print Assumptions RE.rbt.miscolor_join_2.Claims.bug_soundness.
Print Assumptions RE.rbt.miscolor_join_2.Claims.bug_soundness_P.
Print Assumptions RE.rbt.miscolor_join_2.Claims.refined_fix_soundness.
Print Assumptions RE.rbt.miscolor_join_2.Claims.P_factors.
Print Assumptions RE.rbt.miscolor_join_2.Claims.fix_soundness_P.
Print Assumptions RE.rbt.miscolor_join_2.Claims.fix_correctness.
Print Assumptions RE.rbt.miscolor_join_2.Claims.fix_correctness_P.
Print Assumptions RE.rbt.miscolor_join_2.Claims.footprint_sound.
Print Assumptions RE.rbt.miscolor_join_2.Claims.footprint_exact.
Print Assumptions RE.rbt.miscolor_join_2.Claims.footprint_iff.
Print Assumptions RE.rbt.miscolor_join_2.Claims.collateral.
Print Assumptions RE.rbt.miscolor_join_2.Claims.dd_refined.
Print Assumptions RE.rbt.swap_bc.Claims.bug_soundness.
Print Assumptions RE.rbt.swap_bc.Claims.bug_soundness_P.
Print Assumptions RE.rbt.swap_bc.Claims.fix_soundness.
Print Assumptions RE.rbt.swap_bc.Claims.fix_correctness.
Print Assumptions RE.rbt.swap_bc.Claims.fix_correctness_P.
Print Assumptions RE.rbt.swap_bc.Claims.footprint_sound.
Print Assumptions RE.rbt.swap_bc.Claims.footprint_exact.
Print Assumptions RE.rbt.swap_cd.Claims.bug_soundness.
Print Assumptions RE.rbt.swap_cd.Claims.bug_soundness_P.
Print Assumptions RE.rbt.swap_cd.Claims.fix_soundness.
Print Assumptions RE.rbt.swap_cd.Claims.fix_correctness.
Print Assumptions RE.rbt.swap_cd.Claims.fix_correctness_P.
Print Assumptions RE.rbt.swap_cd.Claims.footprint_sound.
Print Assumptions RE.rbt.swap_cd.Claims.footprint_exact.
