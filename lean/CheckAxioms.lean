import LogitQRE2

-- Exact Structural Upper Bounds
#print axioms LogitQRE2.zero_sum_qre_unique
#print axioms LogitQRE2.zero_sum_qre_card_le_one
#print axioms LogitQRE2.sym_rank1_qre_le_2n_minus_1
#print axioms LogitQRE2.sym_rank1_3x3_le_5
#print axioms LogitQRE2.pos_diag_qre_le_2pow_n_minus_1
#print axioms LogitQRE2.pos_diag_3x3_le_7

-- Infinite Families: 1-Round Strict Dominance & Unconditional Super-3^n
#print axioms LogitQRE2.strict_dom_both_ge_3pow_n_minus_1
#print axioms LogitQRE2.slack_pin_lift_regular
#print axioms LogitQRE2.slack_block_lift_regular
#print axioms LogitQRE2.mu_qre_super_3pow_n
#print axioms LogitQRE2.super_3n_all_n
#print axioms LogitQRE2.super_3n_beats_anti_identity

-- Pure-Kernel Interval & Krawczyk Infrastructure
#print axioms LogitQRE2.QIv.mem_expNeg
#print axioms LogitQRE2.QIv.mem_expAny
#print axioms LogitQRE2.mem_softmaxQIv
#print axioms LogitQRE2.krawczyk_exists_regular_zero
#print axioms LogitQRE2.bimatrix_zero_to_regular_qre
#print axioms LogitQRE2.certify_bimatrix_witness
#print axioms LogitQRE2.certify_unnorm_witness

-- Pure-Kernel Certified Finite Witnesses (120 Strictly Regular Boxes)
#print axioms LogitQRE2.cert_block1_S3
#print axioms LogitQRE2.cert_block2_S11
#print axioms LogitQRE2.cert_block3_S39
#print axioms LogitQRE2.cert_3x3_9plus4_13qre
#print axioms LogitQRE2.strict_dom_3x3_is_strictDomBoth
#print axioms LogitQRE2.strict_dom_3x3_unique_nash
#print axioms LogitQRE2.cert_3x3_strict_dom_9qre
#print axioms LogitQRE2.rank1_3x3_decomp
#print axioms LogitQRE2.cert_3x3_rank1_7qre
#print axioms LogitQRE2.cert_3x4_island_19qre
#print axioms LogitQRE2.cert_3x4_island_nondegen_19qre

-- Master Suite Theorem
#print axioms LogitQRE2.qre_v2_master_suite
