import QWE
import QWE.Pruning.A32Results
open QWE
-- Scaffold basics
#print axioms QWE.codeWeight_le_n
#print axioms QWE.hasGeneratorsOfWeightLE_codeWeight
#print axioms QWE.kraw_at_zero
#print axioms QWE.enumA_zero
#print axioms QWE.FarkasCert.infeasible
#print axioms QWE.lemma17_arith
#print axioms QWE.weight3_of_param
#print axioms QWE.Code412.code_has_distance_two
#print axioms QWE.Code412.exists_412_weight3
-- Gap 3 (closed)
#print axioms QWE.operators_injOn
#print axioms QWE.ofOperator_mem_centralizer_iff
#print axioms QWE.charSum
#print axioms QWE.enumA_eq_card
#print axioms QWE.enumB_eq_card
#print axioms QWE.sum_enumA
#print axioms QWE.enumB_eq_enumA_add
#print axioms QWE.enumA_le_enumB
#print axioms QWE.enumA_eq_enumB_iff
#print axioms QWE.hasCodeDistance_iff_enumerators
#print axioms QWE.slA_codeProjector
#print axioms QWE.slB_codeProjector
-- Gap 1 (closed)
#print axioms QWE.charSum_weight
#print axioms QWE.enumB_mul_card
#print axioms QWE.macWilliams
-- Gap 2 (closed)
#print axioms QWE.re_trace_conjTranspose_mul_self_nonneg
#print axioms QWE.toMatrix_conjTranspose
#print axioms QWE.slSh_nonneg
#print axioms QWE.weight_parity_mulOp
#print axioms QWE.shadowChar_mul
#print axioms QWE.shadowCharSum_nonneg
#print axioms QWE.shadow_sum_eq
#print axioms QWE.shadow_nonneg
-- Gap 4 (closed)
#print axioms QWE.growth_count
#print axioms QWE.e1_linearIndepOn
#print axioms QWE.covering
#print axioms QWE.card_le_two_pow
#print axioms QWE.two_mul_card_even
#print axioms QWE.all_even_of_generators
#print axioms QWE.exists_layered_basis
#print axioms QWE.k_lt_n
#print axioms QWE.two_n_le
#print axioms QWE.codeWeight_le_of_low_full
#print axioms QWE.weightLP_feasible
#print axioms QWE.single_flag_sound_succ
#print axioms QWE.single_flag_sound
-- Gap 6 (closed): rate bound 4k ≤ n
#print axioms QWE.e1_of_local_rank_one
#print axioms QWE.exists_core
#print axioms QWE.core_counts
#print axioms QWE.weight3_rate_bound
#print axioms QWE.weight3_rate
-- Gap 5 infrastructure (closed): LA form, (F) splitting, bridge
#print axioms QWE.L13.om_ker
#print axioms QWE.L13.lagrangian
#print axioms QWE.L13.W3_reduce
#print axioms QWE.w3_of_code
-- Gap 5 Lemma-13 groundwork (closed): rule (O) and the opening consequences
#print axioms QWE.L13.lwt_add_overlap
#print axioms QWE.L13.even_mism_of_om
#print axioms QWE.L13.two_le_lwt
#print axioms QWE.L13.full_local_span
-- Gap 5 Lemma-13 Step 1 (closed): minimum-weight basis, rule (O), two-label groundwork
#print axioms QWE.L13.exists_minBasis
#print axioms QWE.L13.MinBasis.indep
#print axioms QWE.L13.MinBasis.swap_ge
#print axioms QWE.L13.MinBasis.rule_O
#print axioms QWE.L13.MinBasis.coinc_le_one
#print axioms QWE.L13.MinBasis.no_two_weight2
-- Gap 5 Lemma-13 Step 2 slice (closed): per-qubit symplectic relabeling transport
#print axioms QWE.L13.sp_lequiv
#print axioms QWE.L13.om_relabel
#print axioms QWE.L13.lwt_relabel
#print axioms QWE.L13.relabel_mem_suppIn
#print axioms QWE.L13.map_suppIn
#print axioms QWE.L13.W3_map
#print axioms QWE.L13.hF_map
#print axioms QWE.L13.map_relabel_map_symm
#print axioms QWE.L13.MinBasis.map
-- Gap 5 Lemma-13 Step 2 sub-piece 1 (closed): one-weight-2 case of the two-label bound
#print axioms QWE.L13.three_distinct_sum
#print axioms QWE.L13.sum_zero_cancel
#print axioms QWE.L13.recover_mid
#print axioms QWE.L13.MinBasis.one_weight2_three_labels
-- Gap 5 Lemma-13 Step 2 sub-pieces 3 & 2 (closed): anticommuting row + (F) support bound
#print axioms QWE.L13.MinBasis.exists_anticommuting_row
#print axioms QWE.L13.MinBasis.indep_supported_card_lt
#print axioms QWE.L13.MinBasis.five_on_five
#print axioms QWE.L13.MinBasis.three_labels_all_weight3
-- Gap 5 Lemma-13 Step 2 t55u sub-piece 1: three-label-row extraction
#print axioms QWE.L13.MinBasis.exists_three_label_rows
-- Gap 5 Lemma-13 Step 2 t56u step 1: (I)/(II) layout split
#print axioms QWE.L13.MinBasis.pair_struct
#print axioms QWE.L13.mism_eq_pair
#print axioms QWE.L13.card3_eq_triple
#print axioms QWE.L13.MinBasis.layout_split
-- Gap 5 Lemma-13 Step 3 t57u: D support-and-label pinning in pattern (II)
#print axioms QWE.L13.sp_self
#print axioms QWE.L13.sp_dne
#print axioms QWE.L13.commute_two_distinct
#print axioms QWE.L13.om_restrict_singleton
#print axioms QWE.L13.om_eq_sum_over
#print axioms QWE.L13.mem_mism_iff
#print axioms QWE.L13.mem_suppIn_of_supp_subset
#print axioms QWE.L13.MinBasis.pin_D
#print axioms QWE.L13.MinBasis.pin_D_constraints
-- Gap 5 Lemma-13 Step 3 t58u: single-qubit target-matching relabeling + explicit D support
#print axioms QWE.L13.exists_match1
#print axioms QWE.L13.exists_match2
#print axioms QWE.L13.exists_match3
#print axioms QWE.L13.MinBasis.pin_D_support_cases
-- Gap 5 Lemma-13 Step 3 t59u: (I) -> (II) reduction
#print axioms QWE.L13.card4_le
#print axioms QWE.L13.eq_of_sp_zero
#print axioms QWE.L13.red_core
#print axioms QWE.L13.triple_distinct
#print axioms QWE.L13.reduce_I_to_II
-- Gap 5 Lemma-13 Step 3: E step + two-label bound (table (55) bypassed)
#print axioms QWE.L13.quad_distinct
#print axioms QWE.L13.MinBasis.confine_row
#print axioms QWE.L13.MinBasis.exists_pin_D_row
#print axioms QWE.L13.MinBasis.pattern_II_false
#print axioms QWE.L13.MinBasis.two_label
-- Gap 5 Lemma-13 Step 2: exactly-two-labels + relabel support invariance + (O) overlap
#print axioms QWE.L13.MinBasis.exactly_two_labels
#print axioms QWE.L13.supp_relabel
#print axioms QWE.L13.MinBasis.mismatch_struct
-- Gap 5 Lemma-13 Step 2: odd-cycle extraction + bipartite mismatch graph + CSS reduction
#print axioms QWE.L13.colorable_two_of_no_oddCW
#print axioms QWE.L13.oddCW_split_repeat
#print axioms QWE.L13.oddCW_split_chord
#print axioms QWE.L13.closedWalk_rotate
#print axioms QWE.L13.exists_chordlessOddCycle
#print axioms QWE.L13.mism_comm
#print axioms QWE.L13.mism_self
#print axioms QWE.L13.MinBasis.label_eq_of_ne_ne
#print axioms QWE.L13.mem_of_card_two_avoid
#print axioms QWE.L13.MinBasis.chord_step
#print axioms QWE.L13.MinBasis.mem_mism_of_not_mem
#print axioms QWE.L13.three_le_card_of
#print axioms QWE.L13.MinBasis.three_rows_at
#print axioms QWE.L13.card_biUnion_supp_le
#print axioms QWE.L13.MinBasis.mismatch_graph_bipartite
#print axioms QWE.L13.MinBasis.css_reduce
-- Gap 5 Lemma-13 Step 3: CSS-case incidence-count groundwork
#print axioms QWE.L13.pureX_eqX
#print axioms QWE.L13.pureZ_eqZ
#print axioms QWE.L13.css_both_labels
#print axioms QWE.L13.css_le_two_X
#print axioms QWE.L13.css_le_two_Z
#print axioms QWE.L13.css_case_false_of_tr3
#print axioms QWE.L13.mem_coinc_iff
-- Gap 5 Lemma-13 Step 3: general minimality replacement
#print axioms QWE.L13.MinBasis.replace_ge
-- Gap 5 Lemma-13 Step 3: projections + same-type expansion
#print axioms QWE.L13.projZ_pureX
#print axioms QWE.L13.projZ_pureZ
#print axioms QWE.L13.css_pureZ_expansion
-- Gap 5 Lemma-13 Step 3: no-neighbour exclusion
#print axioms QWE.L13.css_weight3_X_has_double
-- Gap 5 Lemma-13 Step 3: C ∈ B (opposite-type weight-2 commuting Pauli is a basis row)
#print axioms QWE.L13.css_Cij_mem_basis
-- Gap 5 Lemma-13 Step 3: Z-symmetric mirrors
#print axioms QWE.L13.projX_pureZ
#print axioms QWE.L13.projX_pureX
#print axioms QWE.L13.css_pureX_expansion
#print axioms QWE.L13.css_weight3_Z_has_double
#print axioms QWE.L13.css_Cij_mem_basis_Z
-- Gap 5 Lemma-13 Step 3: weight-2 neighbour lemma
#print axioms QWE.L13.css_weight2_Z_has_double
#print axioms QWE.L13.css_weight2_X_has_double
-- Gap 5 Lemma-13 Step 3: doubled-incidence set P and counting helper
#print axioms QWE.L13.mem_dblSet
#print axioms QWE.L13.mem_chargeSet
#print axioms QWE.L13.card_filter_dbl_le
-- Gap 5 Lemma-13 Step 3: per-row charges and the pairing bound
#print axioms QWE.L13.css_charge_card_X
#print axioms QWE.L13.css_charge_card_Z
#print axioms QWE.L13.css_tr3
-- Lemma 13 closed: core13 and downstream
#print axioms QWE.L13.core13
#print axioms QWE.L13.W3_card_le
#print axioms QWE.distance_le_two_of_W3
#print axioms QWE.weight3_distance_le_two
#print axioms QWE.weight3_characterization
-- Gap 7 piece 1 (certificate checker + bridge)
#print axioms QWE.Cert.checkCert_sound
#print axioms QWE.Cert.stdRows_hold
#print axioms QWE.Cert.weightRows_hold
#print axioms QWE.Cert.isEmpty_of_checkStd
#print axioms QWE.Cert.le_codeWeight_of_checkEntry
-- Gap 7 pieces 2-3 (Table 1 certificates, n ≤ 9 lower bounds)
#print axioms QWE.Cert.checks_9
#print axioms QWE.Cert.checkTriple_sound
#print axioms QWE.Cert.table1_lower_bound
#print axioms QWE.Cert.table1_le
#print axioms QWE.Cert.table1_none
#print axioms QWE.Cert.W_8_3_3
#print axioms QWE.Cert.no_9_4_3
-- Gap 7 upper bounds (App. J constructions, exact W_opt for n ≤ 9)
#print axioms QWE.Cert.weight_eq_wtL
#print axioms QWE.Cert.isWopt_of
#print axioms QWE.Cert.dist_9_3_3
#print axioms QWE.Cert.Wopt_8_3_3
#print axioms QWE.Cert.Wopt_9_6_2
#print axioms QWE.Cert.table1_exact
-- Table 2 (n = 10, 11, 12) lower bounds
#print axioms QWE.Cert.succ_le_codeWeight_of_checkWS
#print axioms QWE.Cert.checks2_12
#print axioms QWE.Cert.checkSingle_11_4_3
#print axioms QWE.Cert.table2LP_lower_bound
#print axioms QWE.Cert.W_11_4_3
#print axioms QWE.Cert.table2_lower_bound
#print axioms QWE.Cert.table2_le
#print axioms QWE.Cert.table2_none
#print axioms QWE.Cert.W2_vs_paper_12
#print axioms QWE.Cert.W_12_6_3
-- Non-existence past n = 12 (standard LP, decide +kernel)
#print axioms QWE.Cert.check_13_1_6
#print axioms QWE.Cert.no_13_1_6
#print axioms QWE.Cert.check_13_3_5
#print axioms QWE.Cert.no_13_3_5
#print axioms QWE.Cert.check_14_1_6
#print axioms QWE.Cert.no_14_1_6
#print axioms QWE.Cert.check_14_8_4
#print axioms QWE.Cert.no_14_8_4
#print axioms QWE.Cert.check_15_1_6
#print axioms QWE.Cert.no_15_1_6
#print axioms QWE.Cert.check_16_1_7
#print axioms QWE.Cert.no_16_1_7
#print axioms QWE.Cert.check_16_4_6
#print axioms QWE.Cert.no_16_4_6
#print axioms QWE.Cert.check_17_1_8
#print axioms QWE.Cert.no_17_1_8
-- Distance-four optimal check weights (lower bounds are table2_le; these are the equalities)
#print axioms QWE.Cert.Wopt_12_4_4
#print axioms QWE.Cert.Wopt_12_3_4
#print axioms QWE.Cert.Wopt_10_1_4
#print axioms QWE.Cert.Wopt_11_1_4
#print axioms QWE.Cert.Wopt_12_1_4
-- [[12,3,3]] enumerator (kernel-checked; no native_decide)
#print axioms QWE.Code1233.countWt_eq_enumA
#print axioms QWE.Code1233.enumA_12_3_3
#print axioms QWE.Code1233.enumB_12_3_3
#print axioms QWE.Code1233.distance_12_3_3
#print axioms QWE.Code1233.logicals_weight_three
-- Brandon Li's pure [[18,3,6]] code A (enumerator, decide +kernel)
#print axioms QWE.Code1836.distance_18_3_6
#print axioms QWE.Code1836.enumA_18_3_6
#print axioms QWE.Code1836.enumB_18_3_6
#print axioms QWE.Code1836.logicals_weight_six
#print axioms QWE.Code1836.pure_18_3_6
#print axioms QWE.Code1233.gens_weight

-- Table 2 upper bounds (lower bounds are table2_le; these are the equalities)
#print axioms QWE.Cert.dist_10_1_2
#print axioms QWE.Cert.gensWeight_10_1_2
#print axioms QWE.Cert.Wopt_10_1_2
#print axioms QWE.Cert.dist_10_1_3
#print axioms QWE.Cert.gensWeight_10_1_3
#print axioms QWE.Cert.Wopt_10_1_3
#print axioms QWE.Cert.dist_10_2_2
#print axioms QWE.Cert.gensWeight_10_2_2
#print axioms QWE.Cert.Wopt_10_2_2
#print axioms QWE.Cert.dist_10_2_3
#print axioms QWE.Cert.gensWeight_10_2_3
#print axioms QWE.Cert.Wopt_10_2_3
#print axioms QWE.Cert.dist_10_3_2
#print axioms QWE.Cert.gensWeight_10_3_2
#print axioms QWE.Cert.Wopt_10_3_2
#print axioms QWE.Cert.dist_10_4_2
#print axioms QWE.Cert.gensWeight_10_4_2
#print axioms QWE.Cert.Wopt_10_4_2
#print axioms QWE.Cert.dist_10_4_3
#print axioms QWE.Cert.gensWeight_10_4_3
#print axioms QWE.Cert.Wopt_10_4_3
#print axioms QWE.Cert.dist_10_5_2
#print axioms QWE.Cert.gensWeight_10_5_2
#print axioms QWE.Cert.Wopt_10_5_2
#print axioms QWE.Cert.dist_10_6_2
#print axioms QWE.Cert.gensWeight_10_6_2
#print axioms QWE.Cert.Wopt_10_6_2
#print axioms QWE.Cert.dist_10_7_2
#print axioms QWE.Cert.gensWeight_10_7_2
#print axioms QWE.Cert.Wopt_10_7_2
#print axioms QWE.Cert.dist_10_8_2
#print axioms QWE.Cert.gensWeight_10_8_2
#print axioms QWE.Cert.Wopt_10_8_2
#print axioms QWE.Cert.dist_11_1_2
#print axioms QWE.Cert.gensWeight_11_1_2
#print axioms QWE.Cert.Wopt_11_1_2
#print axioms QWE.Cert.dist_11_1_3
#print axioms QWE.Cert.gensWeight_11_1_3
#print axioms QWE.Cert.Wopt_11_1_3
#print axioms QWE.Cert.dist_11_1_5
#print axioms QWE.Cert.countsOk_11_1_5_true
#print axioms QWE.Cert.enumA_11_1_5
#print axioms QWE.Cert.macOk_11_1_5_true
#print axioms QWE.Cert.enumB_11_1_5
#print axioms QWE.Cert.gensWeight_11_1_5
#print axioms QWE.Cert.Wopt_11_1_5
#print axioms QWE.Cert.dist_11_2_2
#print axioms QWE.Cert.gensWeight_11_2_2
#print axioms QWE.Cert.Wopt_11_2_2
#print axioms QWE.Cert.dist_11_2_3
#print axioms QWE.Cert.gensWeight_11_2_3
#print axioms QWE.Cert.Wopt_11_2_3
#print axioms QWE.Cert.dist_11_3_2
#print axioms QWE.Cert.gensWeight_11_3_2
#print axioms QWE.Cert.Wopt_11_3_2
#print axioms QWE.Cert.dist_11_4_2
#print axioms QWE.Cert.gensWeight_11_4_2
#print axioms QWE.Cert.Wopt_11_4_2
#print axioms QWE.Cert.dist_11_4_3
#print axioms QWE.Cert.gensWeight_11_4_3
#print axioms QWE.Cert.Wopt_11_4_3
#print axioms QWE.Cert.dist_11_5_2
#print axioms QWE.Cert.gensWeight_11_5_2
#print axioms QWE.Cert.Wopt_11_5_2
#print axioms QWE.Cert.dist_11_6_2
#print axioms QWE.Cert.gensWeight_11_6_2
#print axioms QWE.Cert.Wopt_11_6_2
#print axioms QWE.Cert.dist_11_7_2
#print axioms QWE.Cert.gensWeight_11_7_2
#print axioms QWE.Cert.Wopt_11_7_2
#print axioms QWE.Cert.dist_11_8_2
#print axioms QWE.Cert.gensWeight_11_8_2
#print axioms QWE.Cert.Wopt_11_8_2
#print axioms QWE.Cert.dist_12_1_2
#print axioms QWE.Cert.gensWeight_12_1_2
#print axioms QWE.Cert.Wopt_12_1_2
#print axioms QWE.Cert.dist_12_1_3
#print axioms QWE.Cert.gensWeight_12_1_3
#print axioms QWE.Cert.Wopt_12_1_3
#print axioms QWE.Cert.dist_12_1_5
#print axioms QWE.Cert.countsOk_12_1_5_true
#print axioms QWE.Cert.enumA_12_1_5
#print axioms QWE.Cert.macOk_12_1_5_true
#print axioms QWE.Cert.enumB_12_1_5
#print axioms QWE.Cert.gensWeight_12_1_5
#print axioms QWE.Cert.Wopt_12_1_5
#print axioms QWE.Cert.dist_12_2_2
#print axioms QWE.Cert.gensWeight_12_2_2
#print axioms QWE.Cert.Wopt_12_2_2
#print axioms QWE.Cert.dist_12_2_3
#print axioms QWE.Cert.gensWeight_12_2_3
#print axioms QWE.Cert.Wopt_12_2_3
#print axioms QWE.Cert.dist_12_3_2
#print axioms QWE.Cert.gensWeight_12_3_2
#print axioms QWE.Cert.Wopt_12_3_2
#print axioms QWE.Cert.Wopt_12_3_3
#print axioms QWE.Cert.dist_12_4_2
#print axioms QWE.Cert.gensWeight_12_4_2
#print axioms QWE.Cert.Wopt_12_4_2
#print axioms QWE.Cert.dist_12_5_2
#print axioms QWE.Cert.gensWeight_12_5_2
#print axioms QWE.Cert.Wopt_12_5_2
#print axioms QWE.Cert.dist_12_5_3
#print axioms QWE.Cert.gensWeight_12_5_3
#print axioms QWE.Cert.Wopt_12_5_3
#print axioms QWE.Cert.dist_12_6_2
#print axioms QWE.Cert.gensWeight_12_6_2
#print axioms QWE.Cert.Wopt_12_6_2
#print axioms QWE.Cert.dist_12_6_3
#print axioms QWE.Cert.gensWeight_12_6_3
#print axioms QWE.Cert.Wopt_12_6_3
#print axioms QWE.Cert.dist_12_8_2
#print axioms QWE.Cert.gensWeight_12_8_2
#print axioms QWE.Cert.Wopt_12_8_2
#print axioms QWE.Cert.dist_12_9_2
#print axioms QWE.Cert.gensWeight_12_9_2
#print axioms QWE.Cert.Wopt_12_9_2
#print axioms QWE.Cert.dist_12_10_2
#print axioms QWE.Cert.gensWeight_12_10_2
#print axioms QWE.Cert.Wopt_12_10_2
-- W_opt(11,2,4) = 5: odd-generator row plus the weight-5 witness
#print axioms QWE.Cert.exists_odd_weight_le
#print axioms QWE.Cert.odd_mass_ge_one
#print axioms QWE.Cert.oddGenRow_holds
#print axioms QWE.Cert.singleOddRows_hold
#print axioms QWE.Cert.false_of_checkWSO
#print axioms QWE.Cert.checkOdd_11_2_4
#print axioms QWE.Cert.W_11_2_4
#print axioms QWE.Cert.dist_11_2_4
#print axioms QWE.Cert.gensWeight_11_2_4
#print axioms QWE.Cert.Wopt_11_2_4
-- Appendix K: W_opt(12,7,2) = 6
#print axioms QWE.Cert.uniform_column
#print axioms QWE.Cert.W_12_7_2
#print axioms QWE.Cert.dist_12_7_2
#print axioms QWE.Cert.gensWeight_12_7_2
#print axioms QWE.Cert.Wopt_12_7_2
-- [[49,1,9]] concatenated Steane enumerators
#print axioms QWE.Concat.countWt_concat_subst
#print axioms QWE.Code4919.steane_equalCoset
#print axioms QWE.Code4919.gens_map_rowsCat
#print axioms QWE.Code4919.substLen_eq_A49
#print axioms QWE.Code4919.enumA_49_1_9
#print axioms QWE.Code4919.sum_enumA_49
#print axioms QWE.Code4919.enumB_49_1_9
#print axioms QWE.Code4919.sum_enumB_49
#print axioms QWE.Code4919.distance_49_1_9
#print axioms QWE.Code4919.logicals_weight_nine
-- A(32,12,15) codes (kernel-checked row certificates; no native_decide)
#print axioms QWE.Pruning.A32Results.certified_of_check
#print axioms QWE.Pruning.A32Code.isCode_card_of_rows
#print axioms QWE.Pruning.A32Results.best646_isCode
#print axioms QWE.Pruning.A32Results.best646_card
#print axioms QWE.Pruning.A32Results.ktl5k3_7_isCode
#print axioms QWE.Pruning.A32Results.ktl5k3_7_card
#print axioms QWE.Pruning.A32Results.r2l5k3_9_isCode
#print axioms QWE.Pruning.A32Results.r2l5k3_9_card
#print axioms QWE.Pruning.A32Results.r2l5k3_10_isCode
#print axioms QWE.Pruning.A32Results.r2l5k3_10_card
#print axioms QWE.Pruning.A32Results.r2l5k3_11_isCode
#print axioms QWE.Pruning.A32Results.r2l5k3_11_card
#print axioms QWE.Pruning.A32Results.te646a_isCode
#print axioms QWE.Pruning.A32Results.te646a_card
#print axioms QWE.Pruning.A32Results.te646b_isCode
#print axioms QWE.Pruning.A32Results.te646b_card
-- W_opt(11,5,3) = 7: one odd generator, core patterns, weight-7 witness
#print axioms QWE.Cert.refute_rest_1153
#print axioms QWE.Cert.patterns_all_bad_1153
#print axioms QWE.Cert.no_51_1153
#print axioms QWE.Cert.W_11_5_3
#print axioms QWE.Cert.dist_11_5_3
#print axioms QWE.Cert.gensWeight_11_5_3
#print axioms QWE.Cert.Wopt_11_5_3
-- Theorem 22: W_opt(10,3,3) = 5 and W_opt(12,4,3) = 5
#print axioms QWE.thm22_weight
#print axioms QWE.Cert.W_10_3_3
#print axioms QWE.Cert.dist_10_3_3
#print axioms QWE.Cert.gensWeight_10_3_3
#print axioms QWE.Cert.Wopt_10_3_3
#print axioms QWE.Cert.W_12_4_3
#print axioms QWE.Cert.dist_12_4_3
#print axioms QWE.Cert.gensWeight_12_4_3
#print axioms QWE.Cert.Wopt_12_4_3
-- Upper bound only: W_opt(11,3,3) ≤ 5. The matching lower bound is still open.
#print axioms QWE.Cert.dist_11_3_3
#print axioms QWE.Cert.gensWeight_11_3_3
#print axioms QWE.Cert.codeWeight_11_3_3_le
-- (10,2,4): weight 5 is impossible, and a weight-6 witness gives IsWopt.
#print axioms QWE.Cert.forced_low
#print axioms QWE.Cert.forced_tail
#print axioms QWE.Cert.dist_10_2_4
#print axioms QWE.Cert.gensWeight_10_2_4
#print axioms QWE.Cert.codeWeight_10_2_4_le
#print axioms QWE.Cert.no_cap5
#print axioms QWE.Cert.W_10_2_4
#print axioms QWE.Cert.Wopt_10_2_4
-- (12,2,4): weight-5 witness only. Not IsWopt.
#print axioms QWE.Cert.dist_12_2_4
#print axioms QWE.Cert.gensWeight_12_2_4
#print axioms QWE.Cert.codeWeight_12_2_4_le
-- Brandon Li's [[17,5,5]] code: distance exactly 5, and purity (decide +kernel, packed scan)
#print axioms QWE.Packed.dist_17_5_5
#print axioms QWE.Packed.pure_17_5_5
