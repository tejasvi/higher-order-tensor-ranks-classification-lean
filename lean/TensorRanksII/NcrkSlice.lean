/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Defs
import TensorRanksII.NcrkLem42
import TensorRanksII.NcrkGBound

/-!
# Theorem 1.4(3): `SR_F(T) ≤ g(r) ≤ 2r − s₂(r)` over perfect fields (`main.tex` line 185)

For a `3`-tensor `T ∈ F^{a × b × c}` (`TensorD F J` with `J : Fin 3 → Type*`, slice rank `sliceRank`
from `Defs.lean`, `main.tex` line 85), the slice matrices are `M_a = (T(a, j, k))_{k, j} ∈ Mat_{c × b}`
and `M(x) = ∑_a x_a M_a`; `sliceSp T = M(F^a)` is the slice-matrix space.

* `sliceRank_le_of_compression`: an `F`-compression `(U, Y)` of `M(F^a)` gives an `F`-slice
  decomposition with `codim U` slices in mode `b` and `dim Y` slices in mode `c` ("adapted `F`-bases
  cover `T`", `main.tex` line 457).
* `sliceRank_le_ncrk`: over a perfect field, `SR_F(T) ≤ ncrk(M(F^a) ⊗ F̄)` (Lemma 4.2, "in particular").
* `sliceRank_le_gfun`: **Theorem 1.4(3)** — if `F` is perfect and `rank M(x) ≤ r` for all
  `x ∈ F̄^a` (equivalent to the paper's `max = r` by monotonicity of `g`), then `SR_F(T) ≤ g(r)`;
  `sliceRank_le_gfun_le` adds `g(r) ≤ 2r − s₂(r)`. The paper's proof is at `main.tex` line 488.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section Slice

variable {F : Type*} [Field F] {J : Fin 3 → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]

/-- The index `(a, b, c)` of a `3`-tensor. -/
def idx3 (a : J 0) (b : J 1) (c : J 2) : ∀ r, J r :=
  Fin.cons (α := J) a (Fin.cons (α := fun i : Fin 2 => J i.succ) b
    (Fin.cons (α := fun i : Fin 1 => J i.succ.succ) c finZeroElim))

omit [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] in
lemma idx3_eta (i : ∀ r, J r) : idx3 (i 0) (i 1) (i 2) = i := by
  funext r
  fin_cases r <;> rfl

/-- The slice matrices `M_a = (T(a, j, k))_{k, j} ∈ Mat_{c × b}` (`main.tex` lines 174, 191). -/
def sliceMat (T : TensorD F J) (a : J 0) : Matrix (J 2) (J 1) F := fun k j => T (idx3 a j k)

/-- `x ↦ M(x) = ∑_a x_a M_a`. -/
def sliceL (T : TensorD F J) : (J 0 → F) →ₗ[F] Matrix (J 2) (J 1) F where
  toFun x := ∑ a, x a • sliceMat T a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

/-- The slice-matrix space `L = M(F^a)` (`main.tex` line 453). -/
def sliceSp (T : TensorD F J) : Submodule F (Matrix (J 2) (J 1) F) := LinearMap.range (sliceL T)

lemma sliceMat_mem (T : TensorD F J) (a : J 0) : sliceMat T a ∈ sliceSp T := by
  refine ⟨Pi.single a (1 : F), ?_⟩
  show ∑ a', (Pi.single a (1 : F) : J 0 → F) a' • sliceMat T a' = sliceMat T a
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_smul]

/-- **Compressions give slice decompositions** (`main.tex` line 457): an `F`-compression `(U, Y)` of
the slice space yields `SR_F(T) ≤ dim Y + codim U`. -/
theorem sliceRank_le_of_compression (T : TensorD F J) {U : Submodule F (J 1 → F)}
    {Y : Submodule F (J 2 → F)} (h : IsCompression (sliceSp T) U Y) :
    sliceRank T ≤ finrank F Y + (Fintype.card (J 1) - finrank F U) := by
  classical
  have hM : ∀ a, ∀ u ∈ U, sliceMat T a *ᵥ u ∈ Y := fun a u hu => h _ (sliceMat_mem T a) u hu
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  have hdim := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  set q := finrank F C with hq
  set p := finrank F Y with hp
  let bC := Module.finBasis F C
  let bY := Module.finBasis F Y
  let πU : (J 1 → F) →ₗ[F] (J 1 → F) := U.projection C hC
  let πC : (J 1 → F) →ₗ[F] C := C.projectionOnto U hC.symm
  have hπU : ∀ y, πU y ∈ U := fun y => Submodule.projection_apply_mem hC y
  have hdec : ∀ y, πU y + (πC y : J 1 → F) = y := fun y =>
    Submodule.projection_add_projection_eq_self hC y
  let v1 : (Fin q ⊕ Fin p) → J 1 → F := fun α j =>
    Sum.elim (fun l => bC.repr (πC (Pi.single j 1)) l) (fun _ => 0) α
  let v2 : (Fin q ⊕ Fin p) → J 2 → F := fun α k =>
    Sum.elim (fun _ => 0) (fun l => (bY l : J 2 → F) k) α
  let v : ∀ r, (Fin q ⊕ Fin p) → J r → F :=
    Fin.cons (α := fun r => (Fin q ⊕ Fin p) → J r → F) (fun _ _ => 0)
      (Fin.cons (α := fun r : Fin 2 => (Fin q ⊕ Fin p) → J r.succ → F) v1
        (Fin.cons (α := fun r : Fin 1 => (Fin q ⊕ Fin p) → J r.succ.succ → F) v2 finZeroElim))
  let g : J 0 → J 1 → Fin p → F := fun a b l =>
    bY.repr ⟨sliceMat T a *ᵥ πU (Pi.single b 1), hM _ _ (hπU _)⟩ l
  let W1 : (Fin q ⊕ Fin p) → TensorD F J := fun α i =>
    Sum.elim (fun l => (sliceMat T (i 0) *ᵥ (bC l : J 1 → F)) (i 2)) (fun _ => 0) α
  let W2 : (Fin q ⊕ Fin p) → TensorD F J := fun α i =>
    Sum.elim (fun _ => 0) (fun l => g (i 0) (i 1) l) α
  let W : ∀ _ : Fin 3, (Fin q ⊕ Fin p) → TensorD F J :=
    Fin.cons (fun _ _ => 0) (Fin.cons W1 (Fin.cons W2 finZeroElim))
  let s : ∀ _ : Fin 3, Finset (Fin q ⊕ Fin p) :=
    ![∅, Finset.univ.map Function.Embedding.inl, Finset.univ.map Function.Embedding.inr]
  have hcard : ∑ r, (s r).card = q + p := by
    simp [s, Fin.sum_univ_three, Finset.card_map]
  have key := sliceRank_le_of_sum (β := fun _ => Fin q ⊕ Fin p) s v W ?_ T ?_
  · rw [hcard] at key
    omega
  · -- `W r` does not depend on the mode-`r` index
    intro r α i j hij
    fin_cases r
    · rfl
    · show W1 α i = W1 α j
      simp only [W1]
      rw [hij 0 (by decide), hij 2 (by decide)]
    · show W2 α i = W2 α j
      simp only [W2]
      rw [hij 0 (by decide), hij 1 (by decide)]
  · -- the decomposition
    intro i
    rw [Fin.sum_univ_three]
    have hs0 : s 0 = ∅ := rfl
    have hs1 : s 1 = Finset.univ.map Function.Embedding.inl := rfl
    have hs2 : s 2 = Finset.univ.map Function.Embedding.inr := rfl
    rw [hs0, hs1, hs2, Finset.sum_empty, zero_add, Finset.sum_map, Finset.sum_map]
    have hW1 : ∀ α, W 1 α i = W1 α i := fun α => rfl
    have hW2 : ∀ α, W 2 α i = W2 α i := fun α => rfl
    have hv1 : ∀ α, v 1 α = v1 α := fun α => rfl
    have hv2 : ∀ α, v 2 α = v2 α := fun α => rfl
    simp only [hW1, hW2, hv1, hv2, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
      v1, v2, W1, W2, g, Sum.elim_inl, Sum.elim_inr]
    -- mode `b` part: `M_{i₀} (πC e_{i₁})`, mode `c` part: `M_{i₀} (πU e_{i₁})`
    have hC' : ∑ l, bC.repr (πC (Pi.single (i 1) 1)) l * (sliceMat T (i 0) *ᵥ (bC l : J 1 → F)) (i 2)
        = (sliceMat T (i 0) *ᵥ (πC (Pi.single (i 1) 1) : J 1 → F)) (i 2) := by
      conv_rhs => rw [← bC.sum_repr (πC (Pi.single (i 1) 1))]
      rw [Submodule.coe_sum, Matrix.mulVec_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Submodule.coe_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hY' : ∑ l, (bY l : J 2 → F) (i 2) *
        bY.repr ⟨sliceMat T (i 0) *ᵥ πU (Pi.single (i 1) 1), hM _ _ (hπU _)⟩ l
        = (sliceMat T (i 0) *ᵥ πU (Pi.single (i 1) 1)) (i 2) := by
      have := congrArg (fun y : Y => (y : J 2 → F) (i 2))
        (bY.sum_repr ⟨sliceMat T (i 0) *ᵥ πU (Pi.single (i 1) 1), hM _ _ (hπU _)⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hC', hY']
    have htot : T i = (sliceMat T (i 0) *ᵥ πU (Pi.single (i 1) 1)) (i 2) +
        (sliceMat T (i 0) *ᵥ (πC (Pi.single (i 1) 1) : J 1 → F)) (i 2) := by
      rw [← Pi.add_apply, ← Matrix.mulVec_add, hdec, Matrix.mulVec_single_one]
      show T i = T (idx3 (i 0) (i 1) (i 2))
      rw [idx3_eta]
    rw [htot]
    ring

omit [∀ r, DecidableEq (J r)] in
/-- Elements of `M(F^a) ⊗ F̄` are `M(x)` for `x ∈ F̄^a`. -/
lemma mem_scalarExt_sliceSp (T : TensorD F J)
    {A : Matrix (J 2) (J 1) (AlgebraicClosure F)}
    (hA : A ∈ scalarExt (AlgebraicClosure F) (sliceSp T)) :
    ∃ x : J 0 → AlgebraicClosure F,
      A = ∑ a, x a • (sliceMat T a).map (algebraMap F (AlgebraicClosure F)) := by
  induction hA using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨B', ⟨y, rfl⟩, rfl⟩ := hB
    refine ⟨fun a => algebraMap F (AlgebraicClosure F) (y a), ?_⟩
    ext k j
    simp [sliceL, Matrix.sum_apply, Algebra.smul_def, map_sum]
  | zero => exact ⟨0, by simp⟩
  | add A A' _ _ hA hA' =>
    obtain ⟨x, rfl⟩ := hA
    obtain ⟨x', rfl⟩ := hA'
    exact ⟨x + x', by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul c A _ hA =>
    obtain ⟨x, rfl⟩ := hA
    exact ⟨c • x, by simp [Finset.smul_sum, smul_smul]⟩

/-- **`SR_F(T) ≤ ncrk(L)`** over a perfect field, `L = M(F^a)`, `ncrk` over `F̄` (`main.tex` Lemma
`lem:ncrk-descent`, "in particular", line 453). -/
theorem sliceRank_le_ncrk [PerfectField F] (T : TensorD F J) :
    sliceRank T ≤ ncrk (scalarExt (AlgebraicClosure F) (sliceSp T)) := by
  obtain ⟨U, Y, hc, hs⟩ := lem_ncrk_descent (sliceSp T)
  rw [← hs]
  exact sliceRank_le_of_compression T hc

/-- **Theorem 1.4(3)** (`main.tex` line 185, proof line 488): if `F` is perfect and `rank M(x) ≤ r` for
every `x ∈ F̄^a` (equivalent to the paper's `max_{x ∈ F̄^a} rank M(x) = r`, since `g` is monotone), then
`SR_F(T) ≤ g(r)`. -/
theorem sliceRank_le_gfun [PerfectField F] (T : TensorD F J) {r : ℕ}
    (hr : ∀ x : J 0 → AlgebraicClosure F,
      (∑ a, x a • (sliceMat T a).map (algebraMap F (AlgebraicClosure F))).rank ≤ r) :
    sliceRank T ≤ gfun r := by
  have hcrk : crk (scalarExt (AlgebraicClosure F) (sliceSp T)) ≤ r := by
    obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk (scalarExt (AlgebraicClosure F) (sliceSp T))
    obtain ⟨x, rfl⟩ := mem_scalarExt_sliceSp T hA
    rw [← hAr]
    exact hr x
  exact (sliceRank_le_ncrk T).trans ((ncrk_le_gfun _).trans (gfun_mono hcrk))

/-- **Theorem 1.4(3)** with the bound `g(r) ≤ 2r − s₂(r)` (`main.tex` line 185). -/
theorem sliceRank_le_gfun_le [PerfectField F] (T : TensorD F J) {r : ℕ}
    (hr : ∀ x : J 0 → AlgebraicClosure F,
      (∑ a, x a • (sliceMat T a).map (algebraMap F (AlgebraicClosure F))).rank ≤ r) :
    sliceRank T ≤ gfun r ∧ gfun r ≤ 2 * r - (Nat.digits 2 r).sum := by
  refine ⟨sliceRank_le_gfun T hr, ?_⟩
  have := gfun_le_fpc r
  rw [fpc_eq] at this
  exact this

end Slice

end TensorRanksII
