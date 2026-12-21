/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkGBound

/-!
# Tightness of Theorem 1.4(2) for `r = 0, 1, 2, 3, 4` (`main.tex` lines 184 and 486)

* `tight_zero` … `tight_four`: over every field `K`, with `crk` and `ncrk` computed over `K` itself,
  `0` (`r = 0`), `E₁₁` (`r = 1`), `Alt₃(K)` (`r = 2`), `Alt₃ ⊕ E₁₁` (`r = 3`), `Alt₃ ⊕ Alt₃` (`r = 4`)
  have `crk = r` and `ncrk = g(r) = 0, 1, 3, 4, 6` (collected in `ncrk_tight`). For algebraically
  closed `K` these are the paper's quantities.
* `ncrk_tight_scalarExt`: the paper's form, for every field `F` (any characteristic, finite fields
  included): `L ⊆ Mat(F)` with `crk(L_{F̄}) = r` and `ncrk(L_{F̄}) = g(r)`.

The ingredients are `crk Alt₃ = 2`, `ncrk Alt₃ = 3` (a direct case check on compressions), and
additivity of `crk` and `ncrk` under block-diagonal direct sums (`main.tex` line 486; the
superadditivity of `ncrk` is proved directly from compressions). The case `r = 6` (`X(2, 5)`) is not
formalized.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section General

variable {K : Type*} [Field K]

lemma crk_eq_zero_of_ncrk_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {L : Submodule K (Matrix m n K)} (h : ncrk L = 0) : crk L = 0 := by
  classical
  obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk L
  rw [h] at hs
  have hY : Y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hU : U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le U
    rw [Module.finrank_fintype_fun_eq_card] at this ⊢
    omega
  obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk L
  have hA0 : A = 0 := eq_zero_of_mulVec_eq_zero fun y => by
    have := hc A hA y (hU ▸ Submodule.mem_top)
    rwa [hY, Submodule.mem_bot] at this
  rw [← hAr, hA0, Matrix.rank_zero]

lemma crk_le_card_width {m n : Type*} [Fintype n] (L : Submodule K (Matrix m n K)) :
    crk L ≤ Fintype.card n := by
  obtain ⟨A, -, hAr⟩ := exists_rank_eq_crk L
  rw [← hAr]
  exact A.rank_le_card_width

lemma two_le_finrank_of_pair {ι : Type*} [Fintype ι] {Y : Submodule K (ι → K)} {a b : ι → K}
    (ha : a ∈ Y) (hb : b ∈ Y) (h : ∀ s t : K, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    2 ≤ finrank K Y := by
  have hli : LinearIndependent K ![a, b] := LinearIndependent.pair_iff.mpr h
  have hle : Submodule.span K (Set.range ![a, b]) ≤ Y := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact hb
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

end General

section Alt3

variable {K : Type*} [Field K]

/-- `X(u, s, t)`, the generic element of `Alt₃` (`main.tex` lines 415–419). -/
def alt3 (u s t : K) : Matrix (Fin 3) (Fin 3) K := !![0, u, t; -u, 0, -s; -t, s, 0]

/-- `(u, s, t) ↦ X(u, s, t)`. -/
def alt3L : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun v := alt3 (v 0) (v 1) (v 2)
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [alt3] <;> ring
  map_smul' c a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [alt3]

/-- `Alt₃(K)`, the `3 × 3` alternating matrices (`main.tex` lines 415–419). -/
def Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K) := LinearMap.range alt3L

lemma alt3_mem (u s t : K) : alt3 u s t ∈ (Alt3 : Submodule K _) :=
  ⟨![u, s, t], rfl⟩

lemma alt3_100_mulVec (x : Fin 3 → K) : alt3 (1 : K) 0 0 *ᵥ x = ![x 1, -x 0, 0] := by
  ext i; fin_cases i <;> simp [alt3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma alt3_010_mulVec (x : Fin 3 → K) : alt3 (0 : K) 1 0 *ᵥ x = ![0, -x 2, x 1] := by
  ext i; fin_cases i <;> simp [alt3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma alt3_001_mulVec (x : Fin 3 → K) : alt3 (0 : K) 0 1 *ᵥ x = ![x 2, 0, -x 0] := by
  ext i; fin_cases i <;> simp [alt3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma rank_alt3_le (u s t : K) : (alt3 u s t).rank ≤ 2 := by
  by_cases h : u = 0 ∧ s = 0 ∧ t = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    have h0 : alt3 (0 : K) 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [alt3]
    rw [h0, Matrix.rank_zero]
    norm_num
  · have hκ : (![s, t, -u] : Fin 3 → K) ≠ 0 := by
      intro h0
      apply h
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      have e2 := congrFun h0 2
      simp at e0 e1 e2
      exact ⟨e2, e0, e1⟩
    have hker : (![s, t, -u] : Fin 3 → K) ∈ LinearMap.ker (alt3 u s t).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i; fin_cases i <;> simp [alt3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hne : LinearMap.ker (alt3 u s t).mulVecLin ≠ ⊥ := fun h' => by
      rw [h', Submodule.mem_bot] at hker
      exact hκ hker
    have h1 : 1 ≤ finrank K (LinearMap.ker (alt3 u s t).mulVecLin) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      exact hne (Submodule.finrank_eq_zero.mp h0)
    have hrk := LinearMap.finrank_range_add_finrank_ker (alt3 u s t).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    show finrank K (LinearMap.range (alt3 u s t).mulVecLin) ≤ 2
    omega

/-- `crk Alt₃ = 2`. -/
theorem crk_Alt3 : crk (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K)) = 2 := by
  apply le_antisymm
  · obtain ⟨X, hX, hXr⟩ := exists_rank_eq_crk (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))
    obtain ⟨v, rfl⟩ := hX
    rw [← hXr]
    exact rank_alt3_le _ _ _
  · refine (two_le_rank_of_det (alt3 (1 : K) 0 0) ![0, 1] ![0, 1] ?_).trans
      (rank_le_crk (alt3_mem 1 0 0))
    rw [Matrix.det_fin_two]
    simp [alt3]

/-- Every compression of `Alt₃` has size `≥ 3`. -/
lemma alt3_compression_size {U : Submodule K (Fin 3 → K)} {Y : Submodule K (Fin 3 → K)}
    (h : IsCompression (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K)) U Y) :
    3 ≤ finrank K Y + (Fintype.card (Fin 3) - finrank K U) := by
  rw [Fintype.card_fin]
  have hU3 := Submodule.finrank_le U
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hU3
  by_cases hU0 : finrank K U = 0
  · omega
  have hUb : U ≠ ⊥ := fun h' => hU0 (by rw [h', finrank_bot])
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUb
  have hmem : ∀ a b c : K, alt3 a b c *ᵥ u ∈ Y := fun a b c => h _ (alt3_mem a b c) u hu
  have hY2 : 2 ≤ finrank K Y := by
    by_cases h0 : u 0 ≠ 0
    · refine two_le_finrank_of_pair (hmem 1 0 0) (hmem 0 0 1) fun s t hst => ?_
      rw [alt3_100_mulVec, alt3_001_mulVec] at hst
      have e1 := congrFun hst 1
      have e2 := congrFun hst 2
      simp at e1 e2
      exact ⟨e1.resolve_right h0, e2.resolve_right h0⟩
    by_cases h1 : u 1 ≠ 0
    · refine two_le_finrank_of_pair (hmem 1 0 0) (hmem 0 1 0) fun s t hst => ?_
      rw [alt3_100_mulVec, alt3_010_mulVec] at hst
      have e0 := congrFun hst 0
      have e2 := congrFun hst 2
      simp at e0 e2
      exact ⟨e0.resolve_right h1, e2.resolve_right h1⟩
    have h2 : u 2 ≠ 0 := by
      intro h2
      push Not at h0 h1
      apply hu0
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    refine two_le_finrank_of_pair (hmem 0 1 0) (hmem 0 0 1) fun s t hst => ?_
    rw [alt3_010_mulVec, alt3_001_mulVec] at hst
    have e0 := congrFun hst 0
    have e1 := congrFun hst 1
    simp at e0 e1
    exact ⟨e1.resolve_right h2, e0.resolve_right h2⟩
  by_cases hU3' : finrank K U = 3
  · have hUt : U = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hU3'
    have hm : ∀ a b c : K, ∀ x : Fin 3 → K, alt3 a b c *ᵥ x ∈ Y :=
      fun a b c x => h _ (alt3_mem a b c) x (hUt ▸ Submodule.mem_top)
    have hYt : Y = ⊤ := by
      refine eq_top_iff.mpr fun y _ => ?_
      have hy : y = y 0 • (alt3 (1 : K) 0 0 *ᵥ Pi.single 1 1) +
          (-y 1) • (alt3 (1 : K) 0 0 *ᵥ Pi.single 0 1) + y 2 • (alt3 (0 : K) 1 0 *ᵥ Pi.single 1 1) := by
        rw [alt3_100_mulVec, alt3_100_mulVec, alt3_010_mulVec]
        ext i; fin_cases i <;> simp
      rw [hy]
      exact Y.add_mem (Y.add_mem (Y.smul_mem _ (hm _ _ _ _)) (Y.smul_mem _ (hm _ _ _ _)))
        (Y.smul_mem _ (hm _ _ _ _))
    rw [hYt, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  · omega

/-- `ncrk Alt₃ = 3`. -/
theorem ncrk_Alt3 : ncrk (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K)) = 3 := by
  apply le_antisymm
  · have := ncrk_le_card_width (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))
    rwa [Fintype.card_fin] at this
  · obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))
    rw [← hs]
    exact alt3_compression_size hc

end Alt3

section DSum

variable {K : Type*} [Field K] {m₁ n₁ m₂ n₂ : Type*}

/-- `(A₁, A₂) ↦ diag(A₁, A₂)`. -/
def dsumL : Matrix m₁ n₁ K × Matrix m₂ n₂ K →ₗ[K] Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K where
  toFun A := Matrix.fromBlocks A.1 0 0 A.2
  map_add' A B := by simp [Matrix.fromBlocks_add]
  map_smul' c A := by simp [Matrix.fromBlocks_smul]

/-- The block-diagonal direct sum `L₁ ⊕ L₂ = {diag(A₁, A₂) : A₁ ∈ L₁, A₂ ∈ L₂}`. -/
def dsumSp (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    Submodule K (Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K) :=
  (L₁.prod L₂).map dsumL

lemma mem_dsumSp {L₁ : Submodule K (Matrix m₁ n₁ K)} {L₂ : Submodule K (Matrix m₂ n₂ K)}
    {X : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K} :
    X ∈ dsumSp L₁ L₂ ↔ ∃ A₁ ∈ L₁, ∃ A₂ ∈ L₂, Matrix.fromBlocks A₁ 0 0 A₂ = X := by
  rw [dsumSp, Submodule.mem_map]
  constructor
  · rintro ⟨⟨A₁, A₂⟩, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨A₁, h₁, A₂, h₂, rfl⟩
  · rintro ⟨A₁, h₁, A₂, h₂, rfl⟩
    exact ⟨(A₁, A₂), ⟨h₁, h₂⟩, rfl⟩

/-- `y ↦ Sum.elim y 0`. -/
def elimL : (m₁ → K) →ₗ[K] (m₁ ⊕ m₂ → K) where
  toFun y := Sum.elim y 0
  map_add' a b := by funext x; rcases x with x | x <;> simp
  map_smul' c a := by funext x; rcases x with x | x <;> simp

/-- `y ↦ Sum.elim 0 y`. -/
def elimR : (m₂ → K) →ₗ[K] (m₁ ⊕ m₂ → K) where
  toFun y := Sum.elim 0 y
  map_add' a b := by funext x; rcases x with x | x <;> simp
  map_smul' c a := by funext x; rcases x with x | x <;> simp

variable [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]

omit [Fintype m₁] [Fintype m₂] in
lemma fromBlocks_diag_mulVec (A₁ : Matrix m₁ n₁ K) (A₂ : Matrix m₂ n₂ K) (x : n₁ ⊕ n₂ → K) :
    Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ x = Sum.elim (A₁ *ᵥ (x ∘ Sum.inl)) (A₂ *ᵥ (x ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]

omit [Fintype m₁] [Fintype m₂] in
lemma range_fromBlocks_diag (A₁ : Matrix m₁ n₁ K) (A₂ : Matrix m₂ n₂ K) :
    LinearMap.range (Matrix.fromBlocks A₁ 0 0 A₂).mulVecLin =
      sumSub (LinearMap.range A₁.mulVecLin) (LinearMap.range A₂.mulVecLin) := by
  ext v
  rw [mem_sumSub, LinearMap.mem_range, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x ∘ Sum.inl, ?_⟩, ⟨x ∘ Sum.inr, ?_⟩⟩ <;>
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, fromBlocks_diag_mulVec] <;> rfl
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    refine ⟨Sum.elim x₁ x₂, ?_⟩
    rw [Matrix.mulVecLin_apply, fromBlocks_diag_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [Matrix.mulVecLin_apply] at hx₁ hx₂
    rw [hx₁, hx₂, Sum.elim_comp_inl_inr]

lemma rank_fromBlocks_diag (A₁ : Matrix m₁ n₁ K) (A₂ : Matrix m₂ n₂ K) :
    (Matrix.fromBlocks A₁ 0 0 A₂).rank = A₁.rank + A₂.rank := by
  show finrank K (LinearMap.range (Matrix.fromBlocks A₁ 0 0 A₂).mulVecLin) = _
  rw [range_fromBlocks_diag, finrank_sumSub]
  rfl

/-- `crk(L₁ ⊕ L₂) = crk L₁ + crk L₂` over any field (`main.tex` line 486). -/
theorem crk_dsumSp (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    crk (dsumSp L₁ L₂) = crk L₁ + crk L₂ := by
  apply le_antisymm
  · obtain ⟨X, hX, hXr⟩ := exists_rank_eq_crk (dsumSp L₁ L₂)
    obtain ⟨A₁, h₁, A₂, h₂, rfl⟩ := mem_dsumSp.mp hX
    rw [← hXr, rank_fromBlocks_diag]
    exact add_le_add (rank_le_crk h₁) (rank_le_crk h₂)
  · obtain ⟨A₁, h₁, hr₁⟩ := exists_rank_eq_crk L₁
    obtain ⟨A₂, h₂, hr₂⟩ := exists_rank_eq_crk L₂
    rw [← hr₁, ← hr₂, ← rank_fromBlocks_diag]
    exact rank_le_crk (mem_dsumSp.mpr ⟨A₁, h₁, A₂, h₂, rfl⟩)

/-- `ncrk(L₁ ⊕ L₂) = ncrk L₁ + ncrk L₂` over any field (`main.tex` line 486). -/
theorem ncrk_dsumSp (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    ncrk (dsumSp L₁ L₂) = ncrk L₁ + ncrk L₂ := by
  apply le_antisymm
  · obtain ⟨U₁, Y₁, hc₁, hs₁⟩ := exists_compression_eq_ncrk L₁
    obtain ⟨U₂, Y₂, hc₂, hs₂⟩ := exists_compression_eq_ncrk L₂
    have hc : IsCompression (dsumSp L₁ L₂) (sumSub U₁ U₂) (sumSub Y₁ Y₂) := by
      intro X hX v hv
      obtain ⟨A₁, h₁, A₂, h₂, rfl⟩ := mem_dsumSp.mp hX
      rw [mem_sumSub] at hv ⊢
      rw [fromBlocks_diag_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨hc₁ A₁ h₁ _ hv.1, hc₂ A₂ h₂ _ hv.2⟩
    have h := ncrk_le_of_compression hc
    have hU₁ := Submodule.finrank_le U₁
    have hU₂ := Submodule.finrank_le U₂
    rw [Module.finrank_fintype_fun_eq_card] at hU₁ hU₂
    rw [finrank_sumSub, finrank_sumSub, Fintype.card_sum] at h
    omega
  · obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk (dsumSp L₁ L₂)
    set U₁ := U.map (LinearMap.funLeft K K (Sum.inl : n₁ → n₁ ⊕ n₂)) with hU₁def
    set U₂ := U.map (LinearMap.funLeft K K (Sum.inr : n₂ → n₁ ⊕ n₂)) with hU₂def
    set Y₁ := Y.comap (elimL : (m₁ → K) →ₗ[K] (m₁ ⊕ m₂ → K)) with hY₁def
    set Y₂ := Y.comap (elimR : (m₂ → K) →ₗ[K] (m₁ ⊕ m₂ → K)) with hY₂def
    have hc₁ : IsCompression L₁ U₁ Y₁ := by
      intro A₁ h₁ u₁ hu₁
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hu₁
      have := hc _ (mem_dsumSp.mpr ⟨A₁, h₁, 0, L₂.zero_mem, rfl⟩) u hu
      rw [fromBlocks_diag_mulVec, Matrix.zero_mulVec] at this
      exact this
    have hc₂ : IsCompression L₂ U₂ Y₂ := by
      intro A₂ h₂ u₂ hu₂
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hu₂
      have := hc _ (mem_dsumSp.mpr ⟨0, L₁.zero_mem, A₂, h₂, rfl⟩) u hu
      rw [fromBlocks_diag_mulVec, Matrix.zero_mulVec] at this
      exact this
    have hUle : U ≤ sumSub U₁ U₂ := fun u hu => ⟨⟨u, hu, rfl⟩, ⟨u, hu, rfl⟩⟩
    have hYle : sumSub Y₁ Y₂ ≤ Y := by
      intro v hv
      rw [mem_sumSub] at hv
      have hsum : v = elimL (v ∘ Sum.inl) + elimR (v ∘ Sum.inr) := by
        funext x; rcases x with x | x <;> simp [elimL, elimR]
      rw [hsum]
      exact Y.add_mem hv.1 hv.2
    have h₁ := ncrk_le_of_compression hc₁
    have h₂ := ncrk_le_of_compression hc₂
    have hfU := Submodule.finrank_mono hUle
    have hfY := Submodule.finrank_mono hYle
    rw [finrank_sumSub] at hfU hfY
    have hU₁ := Submodule.finrank_le U₁
    have hU₂ := Submodule.finrank_le U₂
    rw [Module.finrank_fintype_fun_eq_card] at hU₁ hU₂
    rw [Fintype.card_sum] at hs
    omega

end DSum

section Tight

variable (K : Type*) [Field K]

/-- The zero space `0 ⊆ Mat_{1 × 1}(K)`: `crk = ncrk = 0`. -/
theorem tight_zero : crk (⊥ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 0 ∧
    ncrk (⊥ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = gfun 0 := by
  have hc : crk (⊥ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 0 := by
    obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk (⊥ : Submodule K (Matrix (Fin 1) (Fin 1) K))
    rw [Submodule.mem_bot] at hA
    rw [← hAr, hA, Matrix.rank_zero]
  exact ⟨hc, by rw [ncrk_eq_zero_of_crk_eq_zero hc, gfun_zero]⟩

/-- `E₁₁ = Mat_{1 × 1}(K)`: `crk = ncrk = 1`. -/
theorem tight_one : crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 1 ∧
    ncrk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = gfun 1 := by
  have hc : crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 1 := by
    apply le_antisymm
    · have := crk_le_card_width (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))
      rwa [Fintype.card_fin] at this
    · have h1 := rank_le_crk (Submodule.mem_top : (1 : Matrix (Fin 1) (Fin 1) K) ∈ ⊤)
      rwa [Matrix.rank_one, Fintype.card_fin] at h1
  refine ⟨hc, ?_⟩
  rw [gfun_values.2.1]
  apply le_antisymm
  · have := ncrk_le_card_width (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))
    rwa [Fintype.card_fin] at this
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [crk_eq_zero_of_ncrk_eq_zero h0] at hc
    exact zero_ne_one hc

/-- `Alt₃(K)`: `crk = 2`, `ncrk = 3 = g(2)`. -/
theorem tight_two : crk (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K)) = 2 ∧
    ncrk (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K)) = gfun 2 := by
  rw [gfun_values.2.2.1]
  exact ⟨crk_Alt3, ncrk_Alt3⟩

/-- `Alt₃ ⊕ E₁₁`: `crk = 3`, `ncrk = 4 = g(3)`. -/
theorem tight_three :
    crk (dsumSp (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))
      (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))) = 3 ∧
    ncrk (dsumSp (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))
      (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))) = gfun 3 := by
  rw [gfun_values.2.2.2.1, crk_dsumSp, ncrk_dsumSp, crk_Alt3, ncrk_Alt3, (tight_one K).1,
    (tight_one K).2, gfun_values.2.1]
  exact ⟨rfl, rfl⟩

/-- `Alt₃ ⊕ Alt₃`: `crk = 4`, `ncrk = 6 = g(4)`. -/
theorem tight_four :
    crk (dsumSp (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))
      (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))) = 4 ∧
    ncrk (dsumSp (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))
      (Alt3 : Submodule K (Matrix (Fin 3) (Fin 3) K))) = gfun 4 := by
  rw [gfun_four, crk_dsumSp, ncrk_dsumSp, crk_Alt3, ncrk_Alt3]
  exact ⟨rfl, rfl⟩

/-- **`K`-rational form of the tightness of Theorem 1.4(2) for `r = 0, 1, 2, 3, 4`** (`main.tex`
line 184): over every field `K`, with `crk` and `ncrk` computed over `K` itself, there is a matrix space
with `crk = r` and `ncrk = g(r)`. For algebraically closed `K` of any characteristic these are the
paper's quantities; the paper's form for an arbitrary field is `ncrk_tight_scalarExt`. (For finite `K`
the matching `K`-rational upper bound is not claimed; `r = 6` is not formalized.) -/
theorem ncrk_tight : ∀ r ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ∃ (m n : Type) (_ : Fintype m)
    (_ : Fintype n) (L : Submodule K (Matrix m n K)), crk L = r ∧ ncrk L = gfun r := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Fin 1, Fin 1, inferInstance, inferInstance, ⊥, tight_zero K⟩
  · exact ⟨Fin 1, Fin 1, inferInstance, inferInstance, ⊤, tight_one K⟩
  · exact ⟨Fin 3, Fin 3, inferInstance, inferInstance, Alt3, tight_two K⟩
  · exact ⟨Fin 3 ⊕ Fin 1, Fin 3 ⊕ Fin 1, inferInstance, inferInstance, _, tight_three K⟩
  · exact ⟨Fin 3 ⊕ Fin 3, Fin 3 ⊕ Fin 3, inferInstance, inferInstance, _, tight_four K⟩

end Tight

section TightScalarExt

variable {F : Type*} [Field F] (E : Type*) [Field E] [Algebra F E]

lemma scalarExt_bot {m n : Type*} : scalarExt E (⊥ : Submodule F (Matrix m n F)) = ⊥ := by
  rw [scalarExt, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot] at hA
  rw [SetLike.mem_coe, Submodule.mem_bot, hA]
  ext i j
  simp

lemma scalarExt_top_one : scalarExt E (⊤ : Submodule F (Matrix (Fin 1) (Fin 1) F)) = ⊤ := by
  refine eq_top_iff.mpr fun X _ => ?_
  have hX : X = X 0 0 • (1 : Matrix (Fin 1) (Fin 1) F).map (algebraMap F E) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hX]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, Submodule.mem_top, rfl⟩)

lemma scalarExt_Alt3 : scalarExt E (Alt3 : Submodule F (Matrix (Fin 3) (Fin 3) F)) = Alt3 := by
  apply le_antisymm
  · rw [scalarExt, Submodule.span_le]
    rintro _ ⟨A, ⟨v, rfl⟩, rfl⟩
    refine ⟨fun i => algebraMap F E (v i), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [alt3L, alt3]
  · rintro X ⟨v, rfl⟩
    have h : alt3L v = v 0 • (alt3 (1 : F) 0 0).map (algebraMap F E) +
        v 1 • (alt3 (0 : F) 1 0).map (algebraMap F E) +
        v 2 • (alt3 (0 : F) 0 1).map (algebraMap F E) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [alt3L, alt3]
    rw [h]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, alt3_mem _ _ _, rfl⟩)

variable {m₁ n₁ m₂ n₂ : Type*} [Fintype n₁] [Fintype n₂]

omit [Fintype n₁] [Fintype n₂] in
lemma fromBlocks_left_mem_scalarExt {L₁ : Submodule F (Matrix m₁ n₁ F)}
    {L₂ : Submodule F (Matrix m₂ n₂ F)} {A₁ : Matrix m₁ n₁ E} (h₁ : A₁ ∈ scalarExt E L₁) :
    Matrix.fromBlocks A₁ 0 0 (0 : Matrix m₂ n₂ E) ∈ scalarExt E (dsumSp L₁ L₂) := by
  induction h₁ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    refine Submodule.subset_span ⟨Matrix.fromBlocks B 0 0 0,
      mem_dsumSp.mpr ⟨B, hB, 0, L₂.zero_mem, rfl⟩, ?_⟩
    simp only [Matrix.fromBlocks_map]
    congr 1 <;> ext <;> simp
  | zero => rw [Matrix.fromBlocks_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    rwa [Matrix.fromBlocks_add, add_zero, add_zero, add_zero] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_zero] at this

omit [Fintype n₁] [Fintype n₂] in
lemma fromBlocks_right_mem_scalarExt {L₁ : Submodule F (Matrix m₁ n₁ F)}
    {L₂ : Submodule F (Matrix m₂ n₂ F)} {A₂ : Matrix m₂ n₂ E} (h₂ : A₂ ∈ scalarExt E L₂) :
    Matrix.fromBlocks (0 : Matrix m₁ n₁ E) 0 0 A₂ ∈ scalarExt E (dsumSp L₁ L₂) := by
  induction h₂ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    refine Submodule.subset_span ⟨Matrix.fromBlocks 0 0 0 B,
      mem_dsumSp.mpr ⟨0, L₁.zero_mem, B, hB, rfl⟩, ?_⟩
    simp only [Matrix.fromBlocks_map]
    congr 1 <;> ext <;> simp
  | zero => rw [Matrix.fromBlocks_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    rwa [Matrix.fromBlocks_add, add_zero, add_zero, add_zero] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_zero] at this

omit [Fintype n₁] [Fintype n₂] in
lemma scalarExt_dsumSp (L₁ : Submodule F (Matrix m₁ n₁ F)) (L₂ : Submodule F (Matrix m₂ n₂ F)) :
    scalarExt E (dsumSp L₁ L₂) = dsumSp (scalarExt E L₁) (scalarExt E L₂) := by
  apply le_antisymm
  · rw [scalarExt, Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨A₁, h₁, A₂, h₂, rfl⟩ := mem_dsumSp.mp hX
    refine mem_dsumSp.mpr ⟨A₁.map (algebraMap F E), Submodule.subset_span ⟨A₁, h₁, rfl⟩,
      A₂.map (algebraMap F E), Submodule.subset_span ⟨A₂, h₂, rfl⟩, ?_⟩
    simp only [Matrix.fromBlocks_map]
    congr 1 <;> ext <;> simp
  · intro X hX
    obtain ⟨A₁, h₁, A₂, h₂, rfl⟩ := mem_dsumSp.mp hX
    have e : Matrix.fromBlocks A₁ 0 0 A₂ = Matrix.fromBlocks A₁ 0 0 (0 : Matrix m₂ n₂ E) +
        Matrix.fromBlocks (0 : Matrix m₁ n₁ E) 0 0 A₂ := by
      rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero, zero_add]
    rw [e]
    exact Submodule.add_mem _ (fromBlocks_left_mem_scalarExt E h₁)
      (fromBlocks_right_mem_scalarExt E h₂)

variable (F) in
/-- **Tightness of Theorem 1.4(2) for `r = 0, 1, 2, 3, 4`, as in the paper** (`main.tex` line 184): for
every field `F` (any characteristic, including finite fields) there is `L ⊆ Mat(F)` with
`crk(L_{F̄}) = r` and `ncrk(L_{F̄}) = g(r)`, `L_{F̄} = L ⊗_F F̄`. -/
theorem ncrk_tight_scalarExt : ∀ r ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ∃ (m n : Type) (_ : Fintype m)
    (_ : Fintype n) (L : Submodule F (Matrix m n F)),
      crk (scalarExt (AlgebraicClosure F) L) = r ∧ ncrk (scalarExt (AlgebraicClosure F) L) = gfun r := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Fin 1, Fin 1, inferInstance, inferInstance, ⊥, by
      rw [scalarExt_bot]; exact tight_zero _⟩
  · exact ⟨Fin 1, Fin 1, inferInstance, inferInstance, ⊤, by
      rw [scalarExt_top_one]; exact tight_one _⟩
  · exact ⟨Fin 3, Fin 3, inferInstance, inferInstance, Alt3, by
      rw [scalarExt_Alt3]; exact tight_two _⟩
  · exact ⟨Fin 3 ⊕ Fin 1, Fin 3 ⊕ Fin 1, inferInstance, inferInstance, dsumSp Alt3 ⊤, by
      rw [scalarExt_dsumSp, scalarExt_Alt3, scalarExt_top_one]; exact tight_three _⟩
  · exact ⟨Fin 3 ⊕ Fin 3, Fin 3 ⊕ Fin 3, inferInstance, inferInstance, dsumSp Alt3 Alt3, by
      rw [scalarExt_dsumSp, scalarExt_Alt3]; exact tight_four _⟩

end TightScalarExt

end TensorRanksII
