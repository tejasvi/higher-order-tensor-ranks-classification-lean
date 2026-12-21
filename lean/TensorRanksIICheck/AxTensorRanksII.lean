/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Defs
import TensorRanksII.ArcTensor
import TensorRanksII.ArcCount
import TensorRanksII.OrderD
import TensorRanksII.OrderDCount
import TensorRanksII.Prop22
import TensorRanksII.OrderDFF
import TensorRanksII.Theorem12
import TensorRanksII.OrderDGen
import TensorRanksII.Weighted
import TensorRanksII.ArcCover
import TensorRanksII.Asym
import TensorRanksII.Thm11Sharp
import TensorRanksII.Cor13
import TensorRanksII.DSum
import TensorRanksII.Cor13bInfra
import TensorRanksII.Cor13b

/-!
# Axiom verification for `TensorRanksII`

`#print axioms` on every headline theorem and the main supporting theorems of the modules.
Every declaration must depend only on the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (or a subset). Named premises (`H_Derksen_descent`,
`GeomRankD`, `H_BailyLampert`, `H_WW16_jointMix`, `DerksenGStableRankD`, `H_Derksen_BaseChangeD`) are
ordinary hypotheses of the theorems that use them and are not axioms.
-/

-- TensorRanksII.Defs (order-d slice rank, analytic rank, Lovett AR ≤ SR)
#print axioms TensorRanksII.sliceRank_baseChange_le
#print axioms TensorRanksII.sliceRank_le_of_cover
#print axioms TensorRanksII.card_zeroSet_ge_of_decomp
#print axioms TensorRanksII.analyticRank_le_sliceRank
#print axioms TensorRanksII.card_zeroSet_coeffTensor

-- TensorRanksII.ArcTensor (cyclic-arc tensors, Lemma 2.1 general form)
#print axioms TensorRanksII.arcTensor_sliceRank_le
#print axioms TensorRanksII.arcTensor_baseChange_sliceRank_le
#print axioms TensorRanksII.arcTensor_baseChange

-- TensorRanksII.ArcCount (block counting, trace identities)
#print axioms TensorRanksII.card_le_blocks
#print axioms TensorRanksII.card_prod_eq_le
#print axioms TensorRanksII.arc_eqK

-- TensorRanksII.OrderD (family, T_{n,d}, Lemma 2.1(1)-(2))
#print axioms TensorRanksII.simplexD_sliceRank_le
#print axioms TensorRanksII.simplexD_baseChange_sliceRank_le

-- TensorRanksII.OrderDCount (Proposition 2.2 cases)
#print axioms TensorRanksII.od_main_blocks
#print axioms TensorRanksII.od_case_small
#print axioms TensorRanksII.od_case_empty
#print axioms TensorRanksII.od_case_blocks

-- TensorRanksII.Prop22 (Proposition 2.2)
#print axioms TensorRanksII.od_case_large
#print axioms TensorRanksII.od_card_formZeroSet_le
#print axioms TensorRanksII.prop_order_d_count
#print axioms TensorRanksII.prop_order_d_count_tensor

-- TensorRanksII.OrderDFF (Theorem 1.2(1)-(2) over F_q, no named premises)
#print axioms TensorRanksII.coprime_setup
#print axioms TensorRanksII.simplexDFF_baseChange
#print axioms TensorRanksII.simplexDFF_AR_coprime
#print axioms TensorRanksII.simplexDFF_sliceRank_exact
#print axioms TensorRanksII.simplexDFF_AR_le
#print axioms TensorRanksII.simplexDFF_AR_limsup
#print axioms TensorRanksII.simplexDFF_sliceRank_algClosed_le

-- TensorRanksII.Theorem12 (consequences; named premises where stated)
#print axioms TensorRanksII.simplexD_AR_ge
#print axioms TensorRanksII.simplexDFF_AR_ge_base
#print axioms TensorRanksII.simplexDFF_ne_zero
#print axioms TensorRanksII.simplexDFF_sliceRank_algClosed_ge
#print axioms TensorRanksII.simplexDFF_SR_ratio
#print axioms TensorRanksII.cd_upper
#print axioms TensorRanksII.cd_lower
#print axioms TensorRanksII.cd_eq_half
#print axioms TensorRanksII.simplexDFF_AR_div_gt
#print axioms TensorRanksII.simplexDFF_AR_ratio
#print axioms TensorRanksII.ar_upper
#print axioms TensorRanksII.sup_AR_SR_eq_half
#print axioms TensorRanksII.simplexDFF_GR_bounds
#print axioms TensorRanksII.simplexDFF_amplitude
#print axioms TensorRanksII.Cdq_lower
#print axioms TensorRanksII.Cdq_upper

-- TensorRanksII.OrderDGen (Theorem 1.2(1) for every (K / F_q, σ) and every basis)
#print axioms TensorRanksII.simplexD_transport
#print axioms TensorRanksII.simplexExt_baseChange
#print axioms TensorRanksII.simplexExt_AR_coprime
#print axioms TensorRanksII.simplexExt_sliceRank_exact
#print axioms TensorRanksII.simplexGen_sliceRank_exact
#print axioms TensorRanksII.simplexGen_AR_coprime
#print axioms TensorRanksII.simplexGen_sliceRank_algClosed_le
#print axioms TensorRanksII.simplexGen_sliceRank_algClosed_ge

-- TensorRanksII.Weighted (Theorem 1.1(1))
#print axioms TensorRanksII.sliceRank_glActD_le
#print axioms TensorRanksII.sliceRank_glActD_eq
#print axioms TensorRanksII.sliceRank_le_of_random
#print axioms TensorRanksII.sliceRank_le_case1
#print axioms TensorRanksII.sliceRank_le_case2
#print axioms TensorRanksII.sliceRank_le_Calpha_lp
#print axioms TensorRanksII.thm11_part1
#print axioms TensorRanksII.DerksenGStableRankD.lp
#print axioms TensorRanksII.DerksenGStableRankD.rkG_eq_sInf

-- TensorRanksII.ArcCover (F̄-cover as a change of basis, rk_G bound)
#print axioms TensorRanksII.glActD_eq_zero_of_cover
#print axioms TensorRanksII.arcTensor_baseChange_decomp
#print axioms TensorRanksII.embMat_det_ne_zero
#print axioms TensorRanksII.arcBlock_mul_arcEll
#print axioms TensorRanksII.rkG_arcTensor_le

-- TensorRanksII.Asym (asymmetric family T^(p,q0))
#print axioms TensorRanksII.asym_sliceRank_le
#print axioms TensorRanksII.asym_count
#print axioms TensorRanksII.asym_AR_ge
#print axioms TensorRanksII.asymExt_baseChange
#print axioms TensorRanksII.asym_sliceRank_exact

-- TensorRanksII.Thm11Sharp (Theorem 1.1(2))
#print axioms TensorRanksII.rkG_rankOne_le
#print axioms TensorRanksII.approxCaps_props
#print axioms TensorRanksII.ratio_final
#print axioms TensorRanksII.rkG_pos
#print axioms TensorRanksII.thm11_part2

-- TensorRanksII.Cor13 (Corollary 1.3(1))
#print axioms TensorRanksII.exists_glAct_cover
#print axioms TensorRanksII.rkG_le_of_decompCounts
#print axioms TensorRanksII.le_PhiD_of_forall_alpha
#print axioms TensorRanksII.cor13_part1

-- TensorRanksII.DSum (direct sums, identity tensors)
#print axioms TensorRanksII.hasSliceDecompCounts_matAct
#print axioms TensorRanksII.hasSliceDecompCounts_dsum
#print axioms TensorRanksII.card_zeroSet_dsum
#print axioms TensorRanksII.analyticRank_dsum
#print axioms TensorRanksII.hasSliceDecompCounts_idD
#print axioms TensorRanksII.card_zeroSet_idD_le
#print axioms TensorRanksII.analyticRank_idD_ge

-- TensorRanksII.Cor13bInfra and Cor13b (Corollary 1.3(2) over finite fields)
#print axioms TensorRanksII.hasSliceDecompCounts_asym
#print axioms TensorRanksII.sliceRank_dsum_asym_ge
#print axioms TensorRanksII.sliceRank_idD_two_ge
#print axioms TensorRanksII.PhiD_le
#print axioms TensorRanksII.dir_close
#print axioms TensorRanksII.cor13b_two
#print axioms TensorRanksII.cor13b_single
#print axioms TensorRanksII.cor13b_case1
#print axioms TensorRanksII.cor13b_case2
#print axioms TensorRanksII.cor13_part2
