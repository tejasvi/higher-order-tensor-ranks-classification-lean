/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Thm11Sharp

/-!
# Corollary 1.3(1): asymmetric descent `SR_F(T) ≤ ⌊Φ_d(s)⌋` (`main.tex` lines 118–131, 389–391)

Let `d ≥ 2` and `F` be a perfect field. If an order-`d` tensor `T` over `F` admits an `F̄`-slice
decomposition with `s_r` slices in mode `r`, then `SR_F(T) ≤ ⌊Φ_d(s_1, …, s_d)⌋`, where, with
`t_r = √s_r`, `Σ = ∑_r t_r`, `m = max_r t_r` and `R = Σ - m`,
`Φ_d(s) = Σ²/2` if `m ≤ R` and `Φ_d(s) = m² + R²` otherwise (`PhiD`; after permuting modes so that
`s_d = max_r s_r` this is the paper's definition, as `m = √s_d` and `R = ∑_{r<d} √s_r`).

* `exists_glAct_cover`: for vectors `v_1, …, v_k ∈ K^J` there are `g ∈ GL_J(K)` and `C ⊆ J` with
  `|C| ≤ k` and `g v_l` supported in `C` (extend a basis of `span{v_l}` to a basis of `K^J`).
* `rkG_le_of_decompCounts`: an `F̄`-slice decomposition with `s_r` slices in mode `r` gives
  `rk^α_{G,F}(T) ≤ ∑_r α_r s_r` (`main.tex` line 390), assuming Derksen's linear-programming
  characterization over `F` and `F̄` and his base-change invariance.
* `cor13_part1`: **Corollary 1.3(1)**, via Theorem 1.1(1) and the choices of `α` of `main.tex`
  line 390, letting `δ → 0⁺`.

Premises: the interface `DerksenGStableRankD` over `F` and `F̄` (inhabited and unique, see
`DerksenGStableRankD.lp`), the named premise `H_Derksen_BaseChangeD`, and the named premise
`H_WW16_jointMix` (through Theorem 1.1(1)).
-/

open scoped BigOperators

namespace TensorRanksII

section LinAlg

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- For vectors `v_1, …, v_k ∈ K^J` there are an invertible `g` and `C ⊆ J` with `|C| ≤ k` such that
every `g v_l` vanishes off `C`. -/
theorem exists_glAct_cover {k : ℕ} (v : Fin k → J → K) :
    ∃ (g : Matrix J J K) (C : Finset J), IsUnit g ∧ C.card ≤ k ∧
      ∀ l a, a ∉ C → ∑ b, g a b * v l b = 0 := by
  classical
  obtain ⟨bs, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range v)
  have hli : LinearIndepOn K id bs := hbli
  let B0 := Module.Basis.extend hli
  let ι' := ↥(hli.extend (Set.subset_univ bs))
  have : Finite ι' := Module.Finite.finite_basis B0
  have : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = Fintype.card J := by
    have h1 := Module.finrank_eq_card_basis B0
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : ι' ≃ J := Fintype.equivOfCardEq hcard
  let B := B0.reindex e
  have hB : ∀ j, B j = ((e.symm j : ι') : J → K) := fun j => by
    rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
  let g : Matrix J J K := fun a b => B.repr (Pi.basisFun K J b) a
  have key : ∀ (w : J → K) a, ∑ b, g a b * w b = B.repr w a := by
    intro w a
    conv_rhs => rw [← (Pi.basisFun K J).sum_repr w]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, Finsupp.smul_apply, Pi.basisFun_repr, smul_eq_mul, mul_comm]
  let C : Finset J := Finset.univ.filter fun j => ((e.symm j : ι') : J → K) ∈ bs
  refine ⟨g, C, ?_, ?_, ?_⟩
  · -- `g` is invertible, with inverse `P a j = B j a`
    let P : Matrix J J K := fun a j => B j a
    have h1 : g * P = 1 := by
      ext a j
      rw [Matrix.mul_apply]
      show ∑ b, g a b * B j b = (1 : Matrix J J K) a j
      rw [key (B j) a, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      by_cases h : a = j
      · simp [h]
      · simp [h, Ne.symm h]
    exact ⟨⟨g, P, h1, mul_eq_one_comm.mp h1⟩, rfl⟩
  · -- `|C| ≤ k`
    calc C.card ≤ (Finset.univ.image v).card := by
          refine Finset.card_le_card_of_injOn (fun j => ((e.symm j : ι') : J → K)) ?_ ?_
          · intro j hj
            have hmem : ((e.symm j : ι') : J → K) ∈ bs := (Finset.mem_filter.mp hj).2
            obtain ⟨l, hl⟩ := hbsub hmem
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩)
          · intro j _ j' _ hjj
            exact e.symm.injective (Subtype.ext hjj)
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by rw [Finset.card_univ, Fintype.card_fin]
  · -- `g v_l` is supported in `C`
    intro l a ha
    rw [key]
    have hvl : v l ∈ Submodule.span K bs := by
      rw [hbspan]; exact Submodule.subset_span ⟨l, rfl⟩
    refine Submodule.span_induction (p := fun w _ => B.repr w a = 0) ?_ ?_ ?_ ?_ hvl
    · intro x hx
      have hx' : x ∈ hli.extend (Set.subset_univ bs) := Module.Basis.subset_extend hli hx
      have hBx : B (e ⟨x, hx'⟩) = x := by rw [hB, e.symm_apply_apply]
      rw [← hBx, Module.Basis.repr_self, Finsupp.single_apply]
      have hne : e ⟨x, hx'⟩ ≠ a := by
        intro h
        apply ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← h, e.symm_apply_apply]
        exact hx
      exact ite_eq_right_of_eq_false _ _ (eq_false hne)
    · simp
    · intro x y _ _ hx hy
      rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, Finsupp.smul_apply, hx, smul_zero]

end LinAlg

section DecompCounts

variable {d : ℕ} {J : Fin d → Type*}

/-- `X` admits a slice decomposition with exactly `s r` slices in mode `r`. -/
def HasSliceDecompCounts {E : Type*} [CommRing E] (X : TensorD E J) (s : Fin d → ℕ) : Prop :=
  ∃ (v : ∀ r, Fin (s r) → J r → E) (W : ∀ r, Fin (s r) → TensorD E J),
    (∀ r l (i j : ∀ s, J s), (∀ s', s' ≠ r → i s' = j s') → W r l i = W r l j) ∧
    ∀ i, X i = ∑ r, ∑ l, v r l (i r) * W r l i

/-- An `F̄`-slice decomposition with `s_r` slices in mode `r` gives `rk^α_{G,F}(T) ≤ ∑_r α_r s_r`
(`main.tex` line 390, in the form of line 371, [Der22, Theorem 2.5, §3.1, Proposition 3.6]), from Derksen's
linear-programming characterization over `F̄` and his base-change invariance. -/
theorem rkG_le_of_decompCounts {F : Type*} [Field F] [PerfectField F]
    (DF : DerksenGStableRankD F d) (Dbar : DerksenGStableRankD (AlgebraicClosure F) d)
    (hBC : H_Derksen_BaseChangeD DF Dbar) {J : Fin d → Type} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] (T : TensorD F J) (s : Fin d → ℕ)
    (hT : HasSliceDecompCounts (baseChange (algebraMap F (AlgebraicClosure F)) T) s)
    {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) :
    DF.rkG α T ≤ ∑ r, α r * (s r : ℝ) := by
  classical
  rw [hBC α T hα]
  obtain ⟨v, W, hW, hdec⟩ := hT
  choose g C hg hC hgC using fun r => exists_glAct_cover (v r)
  have hzero := glActD_eq_zero_of_cover (β := fun r => Fin (s r)) (fun r => Finset.univ) v W hW _
    hdec g C (fun r l _ a ha => hgC r l a ha)
  let w : ∀ r, J r → ℝ := fun r a => if a ∈ C r then 1 else 0
  have hw : IsFracCoverD (suppD (glActD g
      (baseChange (algebraMap F (AlgebraicClosure F)) T))) w := by
    refine ⟨fun r a => by simp only [w]; split_ifs <;> norm_num, fun i hi => ?_⟩
    have hex : ∃ r, i r ∈ C r := by
      by_contra hcon
      push Not at hcon
      exact hi (hzero i hcon)
    obtain ⟨r0, hr0⟩ := hex
    have hle := Finset.single_le_sum (f := fun r => w r (i r))
      (fun r _ => by simp only [w]; split_ifs <;> norm_num) (Finset.mem_univ r0)
    have hw1 : w r0 (i r0) = 1 := by simp only [w, hr0, ↓reduceIte]
    exact le_trans (le_of_eq hw1.symm) hle
  calc Dbar.rkG α (baseChange (algebraMap F (AlgebraicClosure F)) T)
      ≤ lpObjD α w := Dbar.rkG_le_lp α _ g w hα hg hw
    _ ≤ ∑ r, α r * (s r : ℝ) := by
        unfold lpObjD
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hα r).le
        have hs : ∑ j, w r j = ((C r).card : ℝ) := by
          simp only [w]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hs]
        exact_mod_cast hC r

end DecompCounts

section Phi

variable {d : ℕ}

/-- `Φ_d(s)` (`main.tex` lines 118–125): with `t_r = √s_r`, `Σ = ∑_r t_r`, `m = max_r t_r` and
`R = Σ - m`, `Φ_d(s) = Σ²/2` if `m ≤ R` and `m² + R²` otherwise. -/
noncomputable def PhiD (s : Fin d → ℝ) : ℝ :=
  if (⨆ r, Real.sqrt (s r)) ≤ (∑ r, Real.sqrt (s r)) - ⨆ r, Real.sqrt (s r) then
    (∑ r, Real.sqrt (s r)) ^ 2 / 2
  else (⨆ r, Real.sqrt (s r)) ^ 2 + ((∑ r, Real.sqrt (s r)) - ⨆ r, Real.sqrt (s r)) ^ 2

/-- From `x ≤ a + δ b` for all `δ > 0` (with `b ≥ 0`), conclude `x ≤ a`. -/
lemma le_of_forall_delta {x a b : ℝ} (hb : 0 ≤ b) (h : ∀ δ : ℝ, 0 < δ → x ≤ a + δ * b) :
    x ≤ a := by
  refine le_iff_forall_pos_lt_add.mpr fun ε hε => ?_
  have hδ : 0 < ε / (b + 1) := div_pos hε (by linarith)
  have h1 := h _ hδ
  have h2 : ε / (b + 1) * b < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Corollary 1.3(1), real form**: if `SR ≤ C(α) ∑_r α_r s_r` for every `α ∈ ℝ_{>0}^d`, then
`SR ≤ Φ_d(s)` (`main.tex` line 390), for `d ≥ 2`. -/
theorem le_PhiD_of_forall_alpha [NeZero d] (hd : 2 ≤ d) (s : Fin d → ℝ) (hs : ∀ r, 0 ≤ s r)
    (x : ℝ) (hx : ∀ α : Fin d → ℝ, (∀ r, 0 < α r) → x ≤ Calpha α * ∑ r, α r * s r) :
    x ≤ PhiD s := by
  classical
  set t : Fin d → ℝ := fun r => Real.sqrt (s r) with ht
  have ht0 : ∀ r, 0 ≤ t r := fun r => Real.sqrt_nonneg _
  have hts : ∀ r, s r = t r ^ 2 := fun r => (Real.sq_sqrt (hs r)).symm
  set T := ∑ r, t r with hT
  set m := ⨆ r, t r with hm
  have htm : ∀ r, t r ≤ m := fun r => le_ciSup (Set.finite_range t).bddAbove r
  obtain ⟨rs, hrs⟩ : ∃ rs, t rs = m := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
    exact exists_eq_ciSup_of_finite
  have hm0 : 0 ≤ m := le_trans (ht0 rs) (htm rs)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun r _ => ht0 r
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hR : T - m = ∑ r ∈ Finset.univ.erase rs, t r := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ rs), hrs]
  have hRnn : 0 ≤ T - m := by rw [hR]; exact Finset.sum_nonneg fun r _ => ht0 r
  have hcardE : ((Finset.univ.erase rs).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ rs), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  unfold PhiD
  show x ≤ if m ≤ T - m then T ^ 2 / 2 else m ^ 2 + (T - m) ^ 2
  split_ifs with hcase
  · -- `m ≤ R`: `α_r = 1/(t_r + δ)`
    refine le_of_forall_delta (b := (d : ℝ) * T / 2)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hT0) two_pos.le) fun δ hδ => ?_
    let α : Fin d → ℝ := fun r => (t r + δ)⁻¹
    have hαpos : ∀ r, 0 < α r := fun r => inv_pos.mpr (by linarith [ht0 r])
    have hinv : ∀ r, (α r)⁻¹ = t r + δ := fun r => inv_inv _
    have hM : Malpha α ≤ m + δ := by
      unfold Malpha
      exact ciSup_le fun r => by rw [hinv]; linarith [htm r]
    have hS : Salpha α = T + d * δ := by
      unfold Salpha
      rw [Finset.sum_congr rfl fun r _ => hinv r, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hC : Calpha α ≤ (T + d * δ) / 2 := by
      unfold Calpha
      rw [hS]
      refine max_le ?_ le_rfl
      nlinarith [mul_le_mul_of_nonneg_right hdR hδ.le]
    have hL : ∑ r, α r * s r ≤ T := by
      refine Finset.sum_le_sum fun r _ => ?_
      show (t r + δ)⁻¹ * s r ≤ t r
      rw [hts r, inv_mul_le_iff₀ (by linarith [ht0 r])]
      nlinarith [ht0 r]
    have hL0 : 0 ≤ ∑ r, α r * s r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hαpos r).le (hs r)
    have h1 := hx α hαpos
    have h2 : Calpha α * ∑ r, α r * s r ≤ (T + d * δ) / 2 * T :=
      mul_le_mul hC hL hL0 (by positivity)
    nlinarith
  · -- `m > R`: `α_{rs} = 1`, `α_r = (R + (d-1)δ)/(t_r + δ)` for `r ≠ rs`
    push Not at hcase
    refine le_of_forall_delta (b := ((d : ℝ) - 1) * (T - m)) (mul_nonneg (by linarith) hRnn)
      fun δ hδ => ?_
    set D := T - m + ((d : ℝ) - 1) * δ with hD
    have hDpos : 0 < D := by nlinarith
    obtain ⟨β, hβ1, hβ2⟩ : ∃ β : Fin d → ℝ, β rs = 1 ∧ ∀ r, r ≠ rs → β r = (t r + δ) / D :=
      ⟨fun r => if r = rs then 1 else (t r + δ) / D, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        fun r hr => ite_eq_right_of_eq_false _ _ (eq_false hr)⟩
    have hβpos : ∀ r, 0 < β r := fun r => by
      by_cases h : r = rs
      · rw [h, hβ1]; exact one_pos
      · rw [hβ2 r h]; exact div_pos (by linarith [ht0 r]) hDpos
    let α : Fin d → ℝ := fun r => (β r)⁻¹
    have hαpos : ∀ r, 0 < α r := fun r => inv_pos.mpr (hβpos r)
    have hinv : ∀ r, (α r)⁻¹ = β r := fun r => inv_inv _
    have hβle : ∀ r, β r ≤ 1 := fun r => by
      by_cases h : r = rs
      · rw [h, hβ1]
      · rw [hβ2 r h, div_le_one hDpos]
        have h1 : t r ≤ T - m := by
          rw [hR]
          exact Finset.single_le_sum (fun r _ => ht0 r) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ r⟩)
        nlinarith
    have hM : Malpha α ≤ 1 := by
      unfold Malpha
      exact ciSup_le fun r => by rw [hinv]; exact hβle r
    have hS : Salpha α = 2 := by
      unfold Salpha
      rw [Finset.sum_congr rfl fun r _ => hinv r, ← Finset.add_sum_erase _ _ (Finset.mem_univ rs),
        hβ1, Finset.sum_congr rfl fun r hr => hβ2 r (Finset.ne_of_mem_erase hr), ← Finset.sum_div,
        Finset.sum_add_distrib, ← hR, Finset.sum_const, nsmul_eq_mul, hcardE]
      rw [show T - m + ((d : ℝ) - 1) * δ = D from rfl, div_self hDpos.ne']
      norm_num
    have hC : Calpha α ≤ 1 := by
      unfold Calpha
      rw [hS]
      exact max_le hM (by norm_num)
    have hL : ∑ r, α r * s r ≤ m ^ 2 + D * (T - m) := by
      have h1 : α rs * s rs = m ^ 2 := by
        show (β rs)⁻¹ * s rs = m ^ 2
        rw [hβ1, inv_one, one_mul, hts rs, hrs]
      have h2 : ∑ r ∈ Finset.univ.erase rs, α r * s r ≤ ∑ r ∈ Finset.univ.erase rs, D * t r := by
        refine Finset.sum_le_sum fun r hr => ?_
        show (β r)⁻¹ * s r ≤ D * t r
        rw [hβ2 r (Finset.ne_of_mem_erase hr), inv_div, hts r,
          div_mul_eq_mul_div, div_le_iff₀ (by linarith [ht0 r])]
        nlinarith [ht0 r, mul_nonneg (mul_nonneg hDpos.le (ht0 r)) hδ.le]
      have h3 : ∑ r ∈ Finset.univ.erase rs, D * t r = D * (T - m) := by
        rw [← Finset.mul_sum, ← hR]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rs), h1]
      linarith
    have hL0 : 0 ≤ ∑ r, α r * s r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hαpos r).le (hs r)
    have h1 := hx α hαpos
    have h2 : Calpha α * ∑ r, α r * s r ≤ 1 * (m ^ 2 + D * (T - m)) :=
      mul_le_mul hC hL hL0 (by norm_num)
    have h3 : 1 * (m ^ 2 + D * (T - m)) = m ^ 2 + (T - m) ^ 2 + δ * (((d : ℝ) - 1) * (T - m)) := by
      rw [hD]; ring
    linarith

end Phi

section Cor

variable {F : Type*} [Field F] [PerfectField F] {d : ℕ}

/-- **Corollary 1.3(1)** (`main.tex` lines 128, 389–391): over a perfect field `F`, `d ≥ 2`, if
`T` admits an `F̄`-slice decomposition with `s_r` slices in mode `r`, then
`SR_F(T) ≤ ⌊Φ_d(s_1, …, s_d)⌋`. Assumes Derksen's linear-programming characterization over `F` and
`F̄` (`DerksenGStableRankD`), his base-change invariance (`H_Derksen_BaseChangeD`), and joint
mixability (`H_WW16_jointMix`, through Theorem 1.1(1)). -/
theorem cor13_part1 [NeZero d] (hd : 2 ≤ d) (DF : DerksenGStableRankD F d)
    (Dbar : DerksenGStableRankD (AlgebraicClosure F) d) (hBC : H_Derksen_BaseChangeD DF Dbar)
    (hWW : H_WW16_jointMix d) {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
    (T : TensorD F J) (s : Fin d → ℕ)
    (hT : HasSliceDecompCounts (baseChange (algebraMap F (AlgebraicClosure F)) T) s) :
    sliceRank T ≤ ⌊PhiD (fun r => (s r : ℝ))⌋₊ := by
  apply Nat.le_floor
  refine le_PhiD_of_forall_alpha hd _ (fun r => Nat.cast_nonneg _) _ fun α hα => ?_
  have h1 := thm11_part1 DF hWW hα T
  have h2 := rkG_le_of_decompCounts DF Dbar hBC T s hT hα
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Calpha_pos hα).le)

end Cor

end TensorRanksII
