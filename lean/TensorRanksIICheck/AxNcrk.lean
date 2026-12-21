/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkDefs
import TensorRanksII.NcrkTransport
import TensorRanksII.NcrkBlock
import TensorRanksII.NcrkRec
import TensorRanksII.NcrkPopcount
import TensorRanksII.NcrkG
import TensorRanksII.NcrkRank2
import TensorRanksII.NcrkRank2Prim
import TensorRanksII.NcrkRank2Struct
import TensorRanksII.NcrkGBound
import TensorRanksII.NcrkTight
import TensorRanksII.NcrkDescent
import TensorRanksII.NcrkLem42
import TensorRanksII.NcrkSlice

/-! Axiom check for the Theorem 1.4 modules: every result must depend only on
`[propext, Classical.choice, Quot.sound]` (or a subset). (`TensorRanksII.Defs` is byte-identical to
the released Tensor-Rank Paper II Lean record v1 and was checked there.) -/

#print axioms TensorRanksII.crk_bddAbove
#print axioms TensorRanksII.rank_le_crk
#print axioms TensorRanksII.exists_rank_eq_crk
#print axioms TensorRanksII.ncrk_le_of_compression
#print axioms TensorRanksII.isCompression_bot_bot
#print axioms TensorRanksII.exists_compression_eq_ncrk
#print axioms TensorRanksII.ncrk_le_card_width
#print axioms TensorRanksII.eq_zero_of_rank_eq_zero
#print axioms TensorRanksII.eq_zero_of_crk_eq_zero
#print axioms TensorRanksII.ncrk_eq_zero_of_crk_eq_zero
#print axioms TensorRanksII.fpc_zero
#print axioms TensorRanksII.fpc_of_pos
#print axioms TensorRanksII.popc_zero
#print axioms TensorRanksII.popc_of_pos
#print axioms TensorRanksII.popc_le
#print axioms TensorRanksII.popc_succ_le
#print axioms TensorRanksII.fpc_eq
#print axioms TensorRanksII.fpc_mono
#print axioms TensorRanksII.mem_transport
#print axioms TensorRanksII.rank_transMap_eq
#print axioms TensorRanksII.crk_transport
#print axioms TensorRanksII.finrank_map_mulVecLin
#print axioms TensorRanksII.ncrk_transport_le
#print axioms TensorRanksII.transport_transport
#print axioms TensorRanksII.ncrk_transport
#print axioms TensorRanksII.exists_normal_form
#print axioms TensorRanksII.schur_of_rank_le
#print axioms TensorRanksII.map_one_add_X_smul
#print axioms TensorRanksII.eval_det_one_add_X_smul
#print axioms TensorRanksII.eval_adj_entry
#print axioms TensorRanksII.fromBlocks_one_add_smul
#print axioms TensorRanksII.block_S_RQ
#print axioms TensorRanksII.finite_rank_drop
#print axioms TensorRanksII.blkQ_apply
#print axioms TensorRanksII.blkR_apply
#print axioms TensorRanksII.block_core
#print axioms TensorRanksII.crk_blkQ_add_crk_blkR
#print axioms TensorRanksII.mem_sumSub
#print axioms TensorRanksII.finrank_sumSub
#print axioms TensorRanksII.ncrk_le_add_ncrk_blkQ
#print axioms TensorRanksII.ncrk_le_add_ncrk_blkR
#print axioms TensorRanksII.ncrk_le_fpc_aux
#print axioms TensorRanksII.ncrk_le_fpc
#print axioms TensorRanksII.ncrk_le_two_mul_sub_popcount
#print axioms TensorRanksII.ncrk_scalarExt_algClosure_le
#print axioms TensorRanksII.ncrk_scalarExt_le
#print axioms TensorRanksII.gfun_zero
#print axioms TensorRanksII.gfun_four
#print axioms TensorRanksII.gfun_of_ne
#print axioms TensorRanksII.inFourFive_iff_half
#print axioms TensorRanksII.not_inFourFive_zero
#print axioms TensorRanksII.inFourFive_four
#print axioms TensorRanksII.fpc_four
#print axioms TensorRanksII.gfun_add_ind
#print axioms TensorRanksII.gfun_eq
#print axioms TensorRanksII.gfun_le_fpc
#print axioms TensorRanksII.gfun_lt_succ
#print axioms TensorRanksII.gfun_strictMono
#print axioms TensorRanksII.gfun_mono
#print axioms TensorRanksII.gfun_values
#print axioms TensorRanksII.cross2_apply
#print axioms TensorRanksII.cross2_self
#print axioms TensorRanksII.mem_span_of_cross2_eq_zero
#print axioms TensorRanksII.exists_cross2_eq_one
#print axioms TensorRanksII.dot2
#print axioms TensorRanksII.exists_coord
#print axioms TensorRanksII.exists_mulVec_ne_zero
#print axioms TensorRanksII.eq_zero_of_mulVec_eq_zero
#print axioms TensorRanksII.le_rank_of_linearIndependent
#print axioms TensorRanksII.two_le_rank_of_det
#print axioms TensorRanksII.three_le_rank_of_det
#print axioms TensorRanksII.mulVec_sumElim
#print axioms TensorRanksII.sumElim_zero_zero
#print axioms TensorRanksII.subsingleton_zero_line
#print axioms TensorRanksII.exists_ne_zero_two
#print axioms TensorRanksII.exists_ne_zero_three
#print axioms TensorRanksII.eq_zero_of_smul_eq_zero_right
#print axioms TensorRanksII.eq_zero_of_smul_eq_zero_left
#print axioms TensorRanksII.exists_functional_of_hyperplane
#print axioms TensorRanksII.exists_line_of_ne_top
#print axioms TensorRanksII.exists_eq_span_of_finrank_eq_one
#print axioms TensorRanksII.crk_map_eq_zero_of_forall
#print axioms TensorRanksII.ncrk_le_of_blkQ_zero
#print axioms TensorRanksII.ncrk_le_of_blkR_zero
#print axioms TensorRanksII.ncrk_le_two_of_colLine
#print axioms TensorRanksII.colLine_of_kerLine
#print axioms TensorRanksII.rv_formula
#print axioms TensorRanksII.P_structure
#print axioms TensorRanksII.mulVec_single_one_apply
#print axioms TensorRanksII.mulVec2_apply
#print axioms TensorRanksII.identity_I
#print axioms TensorRanksII.PrimFacts.two_le_rank
#print axioms TensorRanksII.PrimFacts.exists_psi
#print axioms TensorRanksII.kernel_vector_of_hyperplane
#print axioms TensorRanksII.fpc_one
#print axioms TensorRanksII.ncrk_le_one_of_crk_le_one
#print axioms TensorRanksII.one_le_crk_of_ne_zero
#print axioms TensorRanksII.primFacts_nonempty
#print axioms TensorRanksII.rank2_structure_norm
#print axioms TensorRanksII.rank2_structure_norm'
#print axioms TensorRanksII.rank2_structure
#print axioms TensorRanksII.r4_contra
#print axioms TensorRanksII.ncrk_le_gfun_aux
#print axioms TensorRanksII.ncrk_le_gfun
#print axioms TensorRanksII.ncrk_le_gfun_closed
#print axioms TensorRanksII.ncrk_le_six_of_crk_eq_four
#print axioms TensorRanksII.ncrk_scalarExt_algClosure_le_gfun
#print axioms TensorRanksII.ncrk_scalarExt_algClosure_le_gfun_closed
#print axioms TensorRanksII.ncrk_scalarExt_algClosure_le_six
#print axioms TensorRanksII.ncrk_scalarExt_le_gfun
#print axioms TensorRanksII.crk_eq_zero_of_ncrk_eq_zero
#print axioms TensorRanksII.crk_le_card_width
#print axioms TensorRanksII.two_le_finrank_of_pair
#print axioms TensorRanksII.alt3_mem
#print axioms TensorRanksII.alt3_100_mulVec
#print axioms TensorRanksII.alt3_010_mulVec
#print axioms TensorRanksII.alt3_001_mulVec
#print axioms TensorRanksII.rank_alt3_le
#print axioms TensorRanksII.crk_Alt3
#print axioms TensorRanksII.alt3_compression_size
#print axioms TensorRanksII.ncrk_Alt3
#print axioms TensorRanksII.mem_dsumSp
#print axioms TensorRanksII.fromBlocks_diag_mulVec
#print axioms TensorRanksII.range_fromBlocks_diag
#print axioms TensorRanksII.rank_fromBlocks_diag
#print axioms TensorRanksII.crk_dsumSp
#print axioms TensorRanksII.ncrk_dsumSp
#print axioms TensorRanksII.tight_zero
#print axioms TensorRanksII.tight_one
#print axioms TensorRanksII.tight_two
#print axioms TensorRanksII.tight_three
#print axioms TensorRanksII.tight_four
#print axioms TensorRanksII.ncrk_tight
#print axioms TensorRanksII.scalarExt_bot
#print axioms TensorRanksII.scalarExt_top_one
#print axioms TensorRanksII.scalarExt_Alt3
#print axioms TensorRanksII.fromBlocks_left_mem_scalarExt
#print axioms TensorRanksII.fromBlocks_right_mem_scalarExt
#print axioms TensorRanksII.scalarExt_dsumSp
#print axioms TensorRanksII.ncrk_tight_scalarExt
#print axioms TensorRanksII.exists_pivots
#print axioms TensorRanksII.inclF_apply
#print axioms TensorRanksII.inclF_injective
#print axioms TensorRanksII.mem_Fpts
#print axioms TensorRanksII.finrank_Fpts
#print axioms TensorRanksII.isCompression_imgSp
#print axioms TensorRanksII.imgSp_le
#print axioms TensorRanksII.imgSp_mono
#print axioms TensorRanksII.imgSp_sup_le
#print axioms TensorRanksII.ncrk_le_sz
#print axioms TensorRanksII.exists_sz_eq
#print axioms TensorRanksII.finrank_le_card
#print axioms TensorRanksII.sz_sup_add_sz_inf_le
#print axioms TensorRanksII.exists_greatest_minimizer
#print axioms TensorRanksII.mem_conjSub
#print axioms TensorRanksII.conjSub_mono
#print axioms TensorRanksII.conjSub_symm_conjSub
#print axioms TensorRanksII.conjSub_conjSub_symm
#print axioms TensorRanksII.finrank_conjSub_le
#print axioms TensorRanksII.finrank_conjSub
#print axioms TensorRanksII.map_mem_scalarExt
#print axioms TensorRanksII.conj_mulVec
#print axioms TensorRanksII.imgSp_conjSub_le
#print axioms TensorRanksII.sz_conjSub
#print axioms TensorRanksII.lem_ncrk_descent
#print axioms TensorRanksII.idx3_eta
#print axioms TensorRanksII.sliceMat_mem
#print axioms TensorRanksII.sliceRank_le_of_compression
#print axioms TensorRanksII.mem_scalarExt_sliceSp
#print axioms TensorRanksII.sliceRank_le_ncrk
#print axioms TensorRanksII.sliceRank_le_gfun
#print axioms TensorRanksII.sliceRank_le_gfun_le
