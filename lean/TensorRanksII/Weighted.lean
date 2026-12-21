/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Defs
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Matrix.Mul

/-!
# Theorem 1.1(1): universal weighted `G`-stable rank rounding (`main.tex` lines 99–112, 330–355)

For `d ≥ 1`, a perfect field `F` and `α ∈ ℝ_{>0}^d`, put
`C(α) = max(max_r 1/α_r, (1/2) ∑_r 1/α_r)`. Theorem 1.1(1) states `SR_F(T) ≤ C(α) rk^α_{G,F}(T)`.

* `glActD`, `sliceRank_glActD_le`, `sliceRank_glActD_eq`: the action of `∏_r Mat_{J r}(F)` on order-`d`
  tensors; slice rank cannot increase, and is invariant under `∏_r GL_{J r}(F)`.
* `IsFracCoverD`, `lpObjD`: fractional covers `w` of a support set and the objective
  `LP_α(w) = ∑_r α_r ∑_j w_r(j)` (`main.tex` line 332).
* `sliceRank_le_of_random`: the averaging step. If a random point `X ∈ ℝ^d` satisfies `∑_r X_r ≤ 1`
  almost surely and `P(X_r ≤ t) ≤ c_r t` for all `t ≥ 0`, then `SR_F(T) ≤ ∑_r c_r ∑_j w_r(j)` for
  every fractional cover `w` of `supp T` (the slices with `w_r(j) ≥ X_r` cover `supp T`).
* `sliceRank_le_case1` (needs `H_WW16_jointMix`): if `max_r 1/α_r ≤ (1/2) ∑_r 1/α_r`, then
  `SR_F(T) ≤ (1/2)(∑_r 1/α_r) LP_α(w)` (Case 1, `main.tex` line 343).
* `sliceRank_le_case2`: if `(1/2) ∑_r 1/α_r ≤ max_r 1/α_r`, then `SR_F(T) ≤ (max_r 1/α_r) LP_α(w)`
  (Case 2, `main.tex` line 348), with an explicit one-parameter family and no premises.
* `sliceRank_le_Calpha_lp`: `SR_F(T) ≤ C(α) LP_α(w)` for every fractional cover of `supp T`.
* `thm11_part1`: **Theorem 1.1(1)** from Derksen's linear-programming characterization of
  `rk^α_{G,F}` (interface `DerksenGStableRankD`).
* `DerksenGStableRankD.lp`, `DerksenGStableRankD.rkG_eq_sInf`: the interface is inhabited for every
  `d ≥ 1` and determines `rk^α_G(T)` uniquely for `α > 0` (it is the infimum of the LP values).

## Named premise and interface (never axioms)

* `H_WW16_jointMix d` — joint mixability of uniform distributions (Wang–Wang, *Joint mixability*,
  Math. Oper. Res. 41 (2016), [WW16, Theorem 3.1]; `main.tex` line 343): if `a ∈ ℝ_{>0}^d` and
  `2 a_r ≤ ∑_s a_s` for every `r`, there is a probability measure on `ℝ^d` whose marginals are
  the uniform distributions on `[0, a_r]` and which is carried by the hyperplane
  `∑_r x_r = (∑_r a_r)/2`. Used only in Case 1.
* `DerksenGStableRankD F d` — an interface specifying `rk^α_{G,F}` by Derksen's linear-programming
  formula `rk^α_{G,F}(T) = inf_{g ∈ G(F)} LP_α(supp(g · T))` ([Der22, Theorems 2.4, 2.5, 4.4 and
  Corollary 4.2], `main.tex` line 332). It is not an assumption: it is inhabited
  (`DerksenGStableRankD.lp`) and unique for `α > 0` (`DerksenGStableRankD.rkG_eq_sInf`). What is cited
  and not formalized is Derksen's theorem identifying this LP infimum with his `G`-stable rank.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace TensorRanksII

section GLAction

variable {d : ℕ} {J : Fin d → Type*} [∀ r, Fintype (J r)]
variable {F : Type*} [CommRing F]

/-- The action of `g = (g_r)_r ∈ ∏_r Mat_{J r}(F)` on order-`d` tensors:
`(g · T)(i) = ∑_j (∏_r g_r(i_r, j_r)) T(j)`. -/
def glActD (g : ∀ r, Matrix (J r) (J r) F) (T : TensorD F J) : TensorD F J :=
  fun i => ∑ j, (∏ r, g r (i r) (j r)) * T j

/-- The image of a mode-`r` slice under `g` is again a mode-`r` slice. -/
lemma glActD_slice [∀ r, DecidableEq (J r)] (g : ∀ r, Matrix (J r) (J r) F) (r : Fin d)
    (a0 : J r) (v : J r → F) (W : TensorD F J)
    (hW : ∀ i j : ∀ s, J s, (∀ s, s ≠ r → i s = j s) → W i = W j) (i : ∀ s, J s) :
    ∑ j, (∏ s, g s (i s) (j s)) * (v (j r) * W j) =
      (∑ b, g r (i r) b * v b) *
        ∑ j ∈ Finset.univ.filter (fun j : ∀ s, J s => j r = a0),
          (∏ s ∈ Finset.univ.erase r, g s (i s) (j s)) * W j := by
  have h1 : ∀ j : ∀ s, J s, (∏ s, g s (i s) (j s)) * (v (j r) * W j) =
      (g r (i r) (j r) * v (j r)) * ((∏ s ∈ Finset.univ.erase r, g s (i s) (j s)) * W j) := by
    intro j
    have h : ∏ s, g s (i s) (j s) =
        g r (i r) (j r) * ∏ s ∈ Finset.univ.erase r, g s (i s) (j s) :=
      (Finset.mul_prod_erase Finset.univ (fun s => g s (i s) (j s)) (Finset.mem_univ r)).symm
    rw [h]
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  refine sum_mul_indep r a0 (fun b => g r (i r) b * v b)
    (fun j => (∏ s ∈ Finset.univ.erase r, g s (i s) (j s)) * W j) ?_
  intro j j' h
  show (∏ s ∈ Finset.univ.erase r, g s (i s) (j s)) * W j =
    (∏ s ∈ Finset.univ.erase r, g s (i s) (j' s)) * W j'
  rw [hW j j' h]
  congr 1
  exact Finset.prod_congr rfl fun s hs => by rw [h s (Finset.ne_of_mem_erase hs)]

/-- `SR_F(g · T) ≤ SR_F(T)` for every `g ∈ ∏_r Mat_{J r}(F)`. -/
theorem sliceRank_glActD_le [NeZero d] [∀ r, DecidableEq (J r)] (g : ∀ r, Matrix (J r) (J r) F)
    (T : TensorD F J) : sliceRank (glActD g T) ≤ sliceRank T := by
  obtain ⟨k, v, W, hk, hW, hT⟩ := hasSliceDecomp_sliceRank T
  by_cases hne : ∀ r, Nonempty (J r)
  · let a0 : ∀ r, J r := fun r => (hne r).some
    refine sliceRank_le_of_decomp ⟨k, fun r l a => ∑ b, g r a b * v r l b,
      fun r l i => ∑ j ∈ Finset.univ.filter (fun j : ∀ s, J s => j r = a0 r),
        (∏ s ∈ Finset.univ.erase r, g s (i s) (j s)) * W r l j, hk, ?_, ?_⟩
    · intro r l i i' h
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun s hs => by rw [h s (Finset.ne_of_mem_erase hs)]
    · intro i
      calc glActD g T i
          = ∑ j, ∑ r, ∑ l, (∏ s, g s (i s) (j s)) * (v r l (j r) * W r l j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hT j, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
        _ = ∑ r, ∑ j, ∑ l, (∏ s, g s (i s) (j s)) * (v r l (j r) * W r l j) := Finset.sum_comm
        _ = ∑ r, ∑ l, ∑ j, (∏ s, g s (i s) (j s)) * (v r l (j r) * W r l j) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
            exact glActD_slice g r (a0 r) (v r l) (W r l) (hW r l) i
  · obtain ⟨r, hr⟩ := not_forall.mp hne
    have : IsEmpty (J r) := not_nonempty_iff.mp hr
    have : IsEmpty (∀ s, J s) := ⟨fun i => isEmptyElim (i r)⟩
    exact sliceRank_le_of_decomp ⟨k, v, W, hk, hW, fun i => isEmptyElim i⟩

/-- `h · (g · T) = (h g) · T`. -/
lemma glActD_glActD (g h : ∀ r, Matrix (J r) (J r) F) (T : TensorD F J) :
    glActD h (glActD g T) = glActD (fun r => h r * g r) T := by
  funext i
  simp only [glActD, Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- `1 · T = T`. -/
lemma glActD_one [∀ r, DecidableEq (J r)] (T : TensorD F J) : glActD (fun _ => 1) T = T := by
  funext i
  simp only [glActD, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    obtain ⟨r, hr⟩ : ∃ r, i r ≠ j r := by
      by_contra hcon
      push Not at hcon
      exact hji (funext hcon).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `SR_F(g · T) = SR_F(T)` for `g ∈ ∏_r GL_{J r}(F)`. -/
theorem sliceRank_glActD_eq [NeZero d] [∀ r, DecidableEq (J r)] (g : ∀ r, Matrix (J r) (J r) F)
    (hg : ∀ r, IsUnit (g r)) (T : TensorD F J) : sliceRank (glActD g T) = sliceRank T := by
  refine le_antisymm (sliceRank_glActD_le g T) ?_
  have hinv : glActD (fun r => ((hg r).unit⁻¹ : (Matrix (J r) (J r) F)ˣ).val) (glActD g T) = T := by
    rw [glActD_glActD]
    have h1 : (fun r => ((hg r).unit⁻¹ : (Matrix (J r) (J r) F)ˣ).val * g r) = fun _ => 1 :=
      funext fun r => (hg r).val_inv_mul
    rw [h1, glActD_one]
  calc sliceRank T = sliceRank (glActD (fun r => ((hg r).unit⁻¹ : (Matrix (J r) (J r) F)ˣ).val)
        (glActD g T)) := by rw [hinv]
    _ ≤ sliceRank (glActD g T) := sliceRank_glActD_le _ _

end GLAction

section Averaging

variable {d : ℕ} {J : Fin d → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
variable {F : Type*} [CommRing F]

/-- The support `supp T = {i : T(i) ≠ 0}`. -/
def suppD (T : TensorD F J) : Set (∀ r, J r) := {i | T i ≠ 0}

/-- `w = (w_r(j))` is a fractional cover of `S`: `w ≥ 0` and `∑_r w_r(i_r) ≥ 1` for every `i ∈ S`
(`main.tex` line 332). -/
def IsFracCoverD (S : Set (∀ r, J r)) (w : ∀ r, J r → ℝ) : Prop :=
  (∀ r j, 0 ≤ w r j) ∧ ∀ i ∈ S, 1 ≤ ∑ r, w r (i r)

/-- The linear-programming objective `LP_α(w) = ∑_r α_r ∑_j w_r(j)` (`main.tex` line 332). -/
def lpObjD (α : Fin d → ℝ) (w : ∀ r, J r → ℝ) : ℝ := ∑ r, α r * ∑ j, w r j

/-- Threshold cover: if `∑_r x_r ≤ 1`, the slices `{j : x_r ≤ w_r(j)}` cover `supp T`. -/
lemma sliceRank_le_threshold (T : TensorD F J) (w : ∀ r, J r → ℝ)
    (hw : IsFracCoverD (suppD T) w) (x : Fin d → ℝ) (hx : ∑ r, x r ≤ 1) :
    sliceRank T ≤ ∑ r, (Finset.univ.filter fun j => x r ≤ w r j).card := by
  refine sliceRank_le_of_cover (fun r => Finset.univ.filter fun j => x r ≤ w r j) T fun i hi => ?_
  by_contra hTi
  have h1 := hw.2 i hTi
  have hlt : ∀ r, w r (i r) < x r := fun r => by
    have := hi r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
    exact this
  rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty] at h1
    linarith
  · have := Finset.sum_lt_sum_of_nonempty hne fun r _ => hlt r
    linarith

/-- **Averaging step.** Let `X` be a random point of `ℝ^d` with `∑_r X_r ≤ 1` almost surely and
`P(X_r ≤ t) ≤ c_r t` for every `t ≥ 0`. Then `SR_F(T) ≤ ∑_r c_r ∑_j w_r(j)` for every fractional
cover `w` of `supp T` (`main.tex` lines 343–346, 350–354). -/
theorem sliceRank_le_of_random {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → Fin d → ℝ) (hX : ∀ r, Measurable fun ω => X ω r)
    (hsum : ∀ᵐ ω ∂μ, ∑ r, X ω r ≤ 1) (c : Fin d → ℝ) (hc : ∀ r, 0 ≤ c r)
    (hcdf : ∀ r (t : ℝ), 0 ≤ t → μ {ω | X ω r ≤ t} ≤ ENNReal.ofReal (c r * t))
    (T : TensorD F J) (w : ∀ r, J r → ℝ) (hw : IsFracCoverD (suppD T) w) :
    (sliceRank T : ℝ) ≤ ∑ r, c r * ∑ j, w r j := by
  have hmeas : ∀ r (j : J r), MeasurableSet {ω | X ω r ≤ w r j} :=
    fun r j => measurableSet_le (hX r) measurable_const
  have hpt : ∀ᵐ ω ∂μ, (sliceRank T : ℝ≥0∞) ≤
      ∑ r, ∑ j, Set.indicator {ω | X ω r ≤ w r j} (1 : Ω → ℝ≥0∞) ω := by
    filter_upwards [hsum] with ω hω
    have h := sliceRank_le_threshold T w hw (X ω) hω
    have hcard : ∀ r, ((Finset.univ.filter fun j => X ω r ≤ w r j).card : ℝ≥0∞) =
        ∑ j, Set.indicator {ω | X ω r ≤ w r j} (1 : Ω → ℝ≥0∞) ω := by
      intro r
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : X ω r ≤ w r j
      · simp [hj]
      · simp [hj]
    calc (sliceRank T : ℝ≥0∞)
        ≤ ((∑ r, (Finset.univ.filter fun j => X ω r ≤ w r j).card : ℕ) : ℝ≥0∞) := by
          exact_mod_cast h
      _ = ∑ r, ∑ j, Set.indicator {ω | X ω r ≤ w r j} (1 : Ω → ℝ≥0∞) ω := by
          push_cast
          exact Finset.sum_congr rfl fun r _ => hcard r
  have hint : (sliceRank T : ℝ≥0∞) ≤ ∑ r, ∑ j, μ {ω | X ω r ≤ w r j} := by
    calc (sliceRank T : ℝ≥0∞) = ∫⁻ _, (sliceRank T : ℝ≥0∞) ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, ∑ r, ∑ j, Set.indicator {ω | X ω r ≤ w r j} (1 : Ω → ℝ≥0∞) ω ∂μ :=
          lintegral_mono_ae hpt
      _ = ∑ r, ∑ j, μ {ω | X ω r ≤ w r j} := by
          rw [lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [lintegral_finsetSum]
            · exact Finset.sum_congr rfl fun j _ => lintegral_indicator_one (hmeas r j)
            · exact fun j _ => measurable_const.indicator (hmeas r j)
          · intro r _
            exact Finset.measurable_sum _ fun j _ => measurable_const.indicator (hmeas r j)
  have hnn : 0 ≤ ∑ r, ∑ j, c r * w r j :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun j _ => mul_nonneg (hc r) (hw.1 r j)
  have hbound : (sliceRank T : ℝ≥0∞) ≤ ENNReal.ofReal (∑ r, ∑ j, c r * w r j) := by
    refine hint.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun r _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hc r) (hw.1 r j)]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hc r) (hw.1 r j)]
    exact Finset.sum_le_sum fun j _ => hcdf r (w r j) (hw.1 r j)
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hnn] at hbound
  refine hbound.trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]

end Averaging

section Uniform

/-- `P(U ≤ t) ≤ t / a` for `U` uniform on `[0, a]`. -/
lemma uniform_Iic_le {a t : ℝ} (ha : 0 < a) :
    ProbabilityTheory.cond volume (Set.Icc 0 a) (Set.Iic t) ≤ ENNReal.ofReal (a⁻¹ * t) := by
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero]
  calc (ENNReal.ofReal a)⁻¹ * volume (Set.Icc 0 a ∩ Set.Iic t)
      ≤ (ENNReal.ofReal a)⁻¹ * volume (Set.Icc 0 t) :=
        mul_le_mul_of_nonneg_left (measure_mono fun x hx => ⟨hx.1.1, hx.2⟩) zero_le
    _ = ENNReal.ofReal (a⁻¹ * t) := by
        rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
          ENNReal.ofReal_inv_of_pos ha]

/-- `P(a (1 - U) ≤ s) ≤ s / a` for `U` uniform on `[0, 1]` and `a > 0`. -/
lemma uniform_affine_le {a s : ℝ} (ha : 0 < a) :
    ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) {t | a * (1 - t) ≤ s} ≤
      ENNReal.ofReal (a⁻¹ * s) := by
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul]
  calc volume (Set.Icc (0 : ℝ) 1 ∩ {t | a * (1 - t) ≤ s})
      ≤ volume (Set.Icc (1 - a⁻¹ * s) 1) := by
        refine measure_mono fun t ht => ⟨?_, ht.1.2⟩
        have h : a * (1 - t) ≤ s := ht.2
        have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at h2
        linarith
    _ = ENNReal.ofReal (a⁻¹ * s) := by
        rw [Real.volume_Icc]
        congr 1
        ring

end Uniform

section CAlpha

variable {d : ℕ}

/-- `M_α = max_r 1/α_r` (`main.tex` line 341). -/
noncomputable def Malpha (α : Fin d → ℝ) : ℝ := ⨆ r, (α r)⁻¹

/-- `S_α = ∑_r 1/α_r` (`main.tex` line 341). -/
noncomputable def Salpha (α : Fin d → ℝ) : ℝ := ∑ r, (α r)⁻¹

/-- `C(α) = max(max_r 1/α_r, (1/2) ∑_r 1/α_r)` (`main.tex` line 102). -/
noncomputable def Calpha (α : Fin d → ℝ) : ℝ := max (Malpha α) (Salpha α / 2)

lemma inv_le_Malpha (α : Fin d → ℝ) (r : Fin d) : (α r)⁻¹ ≤ Malpha α := by
  unfold Malpha
  exact le_ciSup (Set.finite_range fun r => (α r)⁻¹).bddAbove r

lemma exists_Malpha_eq [NeZero d] (α : Fin d → ℝ) : ∃ r, (α r)⁻¹ = Malpha α := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  unfold Malpha
  exact exists_eq_ciSup_of_finite

lemma Salpha_pos [NeZero d] {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) : 0 < Salpha α := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  exact Finset.sum_pos (fun r _ => inv_pos.mpr (hα r)) Finset.univ_nonempty

lemma Calpha_pos [NeZero d] {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) : 0 < Calpha α :=
  lt_of_lt_of_le (half_pos (Salpha_pos hα)) (le_max_right _ _)

end CAlpha

section Rounding

variable {d : ℕ} {J : Fin d → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
variable {F : Type*} [CommRing F]

/-- **Named premise** (joint mixability of uniform distributions; Wang–Wang, *Joint mixability*,
Math. Oper. Res. 41 (2016), [WW16, Theorem 3.1], `main.tex` line 343). If `a ∈ ℝ_{>0}^d` satisfies
the mean condition `2 a_r ≤ ∑_s a_s` for every `r`, then the uniform distributions on `[0, a_r]`
are jointly mixable: there is a probability measure on `ℝ^d` with these marginals that is carried
by the hyperplane `∑_r x_r = (∑_r a_r)/2`. -/
def H_WW16_jointMix (d : ℕ) : Prop :=
  ∀ a : Fin d → ℝ, (∀ r, 0 < a r) → (∀ r, 2 * a r ≤ ∑ s, a s) →
    ∃ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ ∧
      (∀ r, μ.map (fun x => x r) = ProbabilityTheory.cond volume (Set.Icc 0 (a r))) ∧
      ∀ᵐ x ∂μ, ∑ r, x r = (∑ r, a r) / 2

omit [∀ r, DecidableEq (J r)] in
lemma lpObjD_nonneg {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) {w : ∀ r, J r → ℝ}
    (hw : ∀ r j, 0 ≤ w r j) : 0 ≤ lpObjD α w :=
  Finset.sum_nonneg fun r _ => mul_nonneg (hα r).le (Finset.sum_nonneg fun j _ => hw r j)

/-- **Case 1** of Theorem 1.1(1) (`main.tex` lines 343–346), assuming joint mixability: if
`max_r 1/α_r ≤ (1/2) ∑_r 1/α_r`, then `SR_F(T) ≤ (1/2)(∑_r 1/α_r) LP_α(w)` for every fractional cover
`w` of `supp T`. -/
theorem sliceRank_le_case1 [NeZero d] (hWW : H_WW16_jointMix d) {α : Fin d → ℝ}
    (hα : ∀ r, 0 < α r) (hcase : 2 * Malpha α ≤ Salpha α) (T : TensorD F J) (w : ∀ r, J r → ℝ)
    (hw : IsFracCoverD (suppD T) w) :
    (sliceRank T : ℝ) ≤ Salpha α / 2 * lpObjD α w := by
  have hS := Salpha_pos hα
  set a : Fin d → ℝ := fun r => 2 * (α r)⁻¹ / Salpha α with ha_def
  have ha : ∀ r, 0 < a r := fun r => div_pos (mul_pos two_pos (inv_pos.mpr (hα r))) hS
  have hsum_a : ∑ r, a r = 2 := by
    simp only [ha_def]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    show 2 * Salpha α / Salpha α = 2
    field_simp
  have h2a : ∀ r, 2 * a r ≤ ∑ s, a s := by
    intro r
    rw [hsum_a]
    have h1 : 2 * (α r)⁻¹ ≤ Salpha α := by linarith [inv_le_Malpha α r]
    have h2 : a r ≤ 1 := (div_le_one hS).mpr h1
    linarith
  obtain ⟨μ, hμP, hmarg, hae⟩ := hWW a ha h2a
  have h := sliceRank_le_of_random μ (fun x => x) (fun r => measurable_pi_apply r)
    (by filter_upwards [hae] with x hx; rw [hx, hsum_a]; norm_num)
    (fun r => (a r)⁻¹) (fun r => (inv_pos.mpr (ha r)).le)
    (fun r t _ => by
      have hset : μ {x : Fin d → ℝ | x r ≤ t} = (μ.map fun x => x r) (Set.Iic t) := by
        rw [Measure.map_apply (measurable_pi_apply r) measurableSet_Iic]
        rfl
      rw [hset, hmarg r]
      exact uniform_Iic_le (ha r))
    T w hw
  refine h.trans (le_of_eq ?_)
  unfold lpObjD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := (hα r).ne'
  have h2 := hS.ne'
  simp only [ha_def]
  field_simp

/-- **Case 2** of Theorem 1.1(1) (`main.tex` lines 348–354), with no premises: if
`(1/2) ∑_r 1/α_r ≤ max_r 1/α_r`, then `SR_F(T) ≤ (max_r 1/α_r) LP_α(w)` for every fractional cover `w`
of `supp T`. The random point is `X_{r₁} = t`, `X_r = (α_r⁻¹ / M_α)(1 - t)` for `r ≠ r₁` with `t`
uniform on `[0, 1]`, where `α_{r₁}⁻¹ = M_α`. -/
theorem sliceRank_le_case2 [NeZero d] {α : Fin d → ℝ} (hα : ∀ r, 0 < α r)
    (hcase : Salpha α ≤ 2 * Malpha α) (T : TensorD F J) (w : ∀ r, J r → ℝ)
    (hw : IsFracCoverD (suppD T) w) :
    (sliceRank T : ℝ) ≤ Malpha α * lpObjD α w := by
  obtain ⟨r1, hr1⟩ := exists_Malpha_eq α
  set M := Malpha α with hM
  have hMpos : 0 < M := by rw [← hr1]; exact inv_pos.mpr (hα r1)
  let φ : ℝ → Fin d → ℝ := fun t r => if r = r1 then t else (α r)⁻¹ / M * (1 - t)
  have hφ1 : ∀ t, φ t r1 = t := fun t => ite_eq_left_of_eq_true _ _ (eq_true rfl)
  have hφ2 : ∀ t r, r ≠ r1 → φ t r = (α r)⁻¹ / M * (1 - t) :=
    fun t r hr => ite_eq_right_of_eq_false _ _ (eq_false hr)
  have hφm : ∀ r, Measurable fun t => φ t r := by
    intro r
    by_cases h : r = r1
    · have e : (fun t => φ t r) = fun t => t := funext fun t => by rw [h]; exact hφ1 t
      rw [e]
      exact measurable_id
    · have e : (fun t => φ t r) = fun t => (α r)⁻¹ / M * (1 - t) := funext fun t => hφ2 t r h
      rw [e]
      exact measurable_const.mul (measurable_const.sub measurable_id)
  have hνP : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 0 1)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc])
  have hsum : ∀ᵐ t ∂(ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 0 1)),
      ∑ r, φ t r ≤ 1 := by
    filter_upwards [ProbabilityTheory.ae_cond_mem measurableSet_Icc] with t ht
    have key : ∀ r ∈ Finset.univ.erase r1, φ t r = (1 - t) / M * (α r)⁻¹ := fun r hr => by
      rw [hφ2 t r (Finset.ne_of_mem_erase hr)]
      ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1), Finset.sum_congr rfl key,
      ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ r1), hφ1, hr1]
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 : (1 - t) / M * (Salpha α - M) ≤ (1 - t) / M * M :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg h1 hMpos.le)
    rw [div_mul_cancel₀ _ hMpos.ne'] at h2
    show t + (1 - t) / M * (Salpha α - M) ≤ 1
    linarith
  have hcdf : ∀ r (s : ℝ), 0 ≤ s →
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 0 1) {t | φ t r ≤ s} ≤
        ENNReal.ofReal (α r * M * s) := by
    intro r s _
    by_cases h : r = r1
    · have e : {t | φ t r ≤ s} = Set.Iic s := by
        ext t
        rw [h, Set.mem_ofPred_eq, hφ1, Set.mem_Iic]
      have hc : α r * M = (1 : ℝ)⁻¹ := by rw [h, ← hr1, mul_inv_cancel₀ (hα r1).ne', inv_one]
      rw [e, hc]
      exact uniform_Iic_le one_pos
    · have e : {t | φ t r ≤ s} = {t | (α r)⁻¹ / M * (1 - t) ≤ s} := by
        ext t
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hφ2 t r h]
      have hapos : 0 < (α r)⁻¹ / M := div_pos (inv_pos.mpr (hα r)) hMpos
      have hc : α r * M = ((α r)⁻¹ / M)⁻¹ := by
        rw [inv_div, div_inv_eq_mul, mul_comm]
      rw [e, hc]
      exact uniform_affine_le hapos
  have h := sliceRank_le_of_random (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 0 1)) φ hφm
    hsum (fun r => α r * M) (fun r => (mul_pos (hα r) hMpos).le) hcdf T w hw
  refine h.trans (le_of_eq ?_)
  unfold lpObjD
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- `SR_F(T) ≤ C(α) LP_α(w)` for every fractional cover `w` of `supp T`, assuming joint
mixability (used in the case `2 M_α ≤ S_α`). -/
theorem sliceRank_le_Calpha_lp [NeZero d] (hWW : H_WW16_jointMix d) {α : Fin d → ℝ}
    (hα : ∀ r, 0 < α r) (T : TensorD F J) (w : ∀ r, J r → ℝ) (hw : IsFracCoverD (suppD T) w) :
    (sliceRank T : ℝ) ≤ Calpha α * lpObjD α w := by
  have hlp := lpObjD_nonneg hα hw.1
  rcases le_total (2 * Malpha α) (Salpha α) with h | h
  · exact (sliceRank_le_case1 hWW hα h T w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlp)
  · exact (sliceRank_le_case2 hα h T w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlp)

end Rounding

section Derksen

/-- **Interface** for Derksen's weighted `G`-stable rank. By Derksen's theorem ([Der22, Theorems 2.4,
2.5, 4.4 and Corollary 4.2], `main.tex` line 332), over a perfect field
`rk^α_{G,F}(T) = inf_{g ∈ G(F)} LP_α(supp(g · T))`; here `rkG` is *specified* by exactly this formula,
through its two defining properties (approximation from above and lower bound, over
`g ∈ G(F) = ∏_r GL_{J r}(F)` and fractional covers `w` of `supp(g · T)`). Such a function exists
(`DerksenGStableRankD.lp`) and is unique for `α > 0` (`DerksenGStableRankD.rkG_eq_sInf`), so the
interface carries no assumption beyond the LP formula. The identification of this LP infimum with
Derksen's original definition of `rk^α_{G,F}` is the cited theorem and is not formalized.
Perfectness of `F` is not used by the fields; it enters through that identification and through
`H_Derksen_BaseChangeD`. -/
structure DerksenGStableRankD (F : Type*) [Field F] [PerfectField F] (d : ℕ) where
  /-- The weighted `G`-stable rank `rk^α_{G,F}(T)`. -/
  rkG : (Fin d → ℝ) → ∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)],
    TensorD F J → ℝ
  /-- `rk^α_{G,F}(T)` is approached by `LP_α(w)` for some `g ∈ G(F)` and some fractional cover `w`
  of `supp(g · T)`. -/
  rkG_lp_approx : ∀ (α : Fin d → ℝ) {J : Fin d → Type} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] (T : TensorD F J) (ε : ℝ), (∀ r, 0 < α r) → 0 < ε →
    ∃ (g : ∀ r, Matrix (J r) (J r) F) (w : ∀ r, J r → ℝ), (∀ r, IsUnit (g r)) ∧
      IsFracCoverD (suppD (glActD g T)) w ∧ lpObjD α w < rkG α T + ε
  /-- `rk^α_{G,F}(T) ≤ LP_α(w)` for every `g ∈ G(F)` and every fractional cover `w` of
  `supp(g · T)`. -/
  rkG_le_lp : ∀ (α : Fin d → ℝ) {J : Fin d → Type} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] (T : TensorD F J) (g : ∀ r, Matrix (J r) (J r) F)
    (w : ∀ r, J r → ℝ), (∀ r, 0 < α r) → (∀ r, IsUnit (g r)) →
    IsFracCoverD (suppD (glActD g T)) w → rkG α T ≤ lpObjD α w

variable {F : Type*} [Field F] [PerfectField F] {d : ℕ}

/-- The linear-programming values `{LP_α(w) : g ∈ G(F), w a fractional cover of supp(g · T)}`. -/
def lpValues (α : Fin d → ℝ) {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
    (T : TensorD F J) : Set ℝ :=
  {x | ∃ (g : ∀ r, Matrix (J r) (J r) F) (w : ∀ r, J r → ℝ), (∀ r, IsUnit (g r)) ∧
    IsFracCoverD (suppD (glActD g T)) w ∧ x = lpObjD α w}

omit [PerfectField F] in
lemma lpValues_nonempty [NeZero d] (α : Fin d → ℝ) {J : Fin d → Type} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] (T : TensorD F J) : (lpValues α T).Nonempty := by
  refine ⟨lpObjD α (fun _ _ => 1), fun _ => 1, fun _ _ => 1, fun _ => isUnit_one,
    ⟨fun _ _ => zero_le_one, fun i _ => ?_⟩, rfl⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)

omit [PerfectField F] in
lemma lpValues_bddBelow {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) {J : Fin d → Type}
    [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J) : BddBelow (lpValues α T) := by
  refine ⟨0, fun x hx => ?_⟩
  obtain ⟨g, w, _, hw, rfl⟩ := hx
  exact lpObjD_nonneg hα hw.1

/-- The interface `DerksenGStableRankD` is inhabited for every `d ≥ 1`:
`rkG α T := inf {LP_α(w) : g ∈ G(F), w a fractional cover of supp(g · T)}`. -/
noncomputable def DerksenGStableRankD.lp (F : Type*) [Field F] [PerfectField F] (d : ℕ)
    [NeZero d] : DerksenGStableRankD F d where
  rkG := fun α {J} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J) =>
    sInf (lpValues α T)
  rkG_lp_approx := fun α {J} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J) ε _ hε => by
    obtain ⟨x, ⟨g, w, hg, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (lpValues_nonempty α T)
      (lt_add_of_pos_right (sInf (lpValues α T)) hε)
    exact ⟨g, w, hg, hw, hlt⟩
  rkG_le_lp := fun α {J} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J) g w hα hg hw =>
    csInf_le (lpValues_bddBelow hα T) ⟨g, w, hg, hw, rfl⟩

/-- The interface determines `rk^α_G` uniquely for `α > 0`: every `D : DerksenGStableRankD F d` has
`D.rkG α T = inf {LP_α(w) : g ∈ G(F), w a fractional cover of supp(g · T)}`. -/
theorem DerksenGStableRankD.rkG_eq_sInf [NeZero d] (D : DerksenGStableRankD F d) {α : Fin d → ℝ}
    (hα : ∀ r, 0 < α r) {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
    (T : TensorD F J) : D.rkG α T = sInf (lpValues α T) := by
  apply le_antisymm
  · refine le_csInf (lpValues_nonempty α T) fun x hx => ?_
    obtain ⟨g, w, hg, hw, rfl⟩ := hx
    exact D.rkG_le_lp α T g w hα hg hw
  · refine le_iff_forall_pos_lt_add.mpr fun ε hε => ?_
    obtain ⟨g, w, hg, hw, hlt⟩ := D.rkG_lp_approx α T ε hα hε
    exact lt_of_le_of_lt (csInf_le (lpValues_bddBelow hα T) ⟨g, w, hg, hw, rfl⟩) hlt

/-- **Theorem 1.1(1)** (`main.tex` lines 105–108, 335–355): over a perfect field `F`, for every
`α ∈ ℝ_{>0}^d` and every order-`d` tensor `T`, `SR_F(T) ≤ C(α) rk^α_{G,F}(T)`. Assumes Derksen's
linear-programming characterization (`DerksenGStableRankD`) and, for Case 1, joint mixability of
uniform distributions (`H_WW16_jointMix`). -/
theorem thm11_part1 [NeZero d] (DF : DerksenGStableRankD F d) (hWW : H_WW16_jointMix d)
    {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) {J : Fin d → Type} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] (T : TensorD F J) :
    (sliceRank T : ℝ) ≤ Calpha α * DF.rkG α T := by
  have hC := Calpha_pos hα
  refine le_iff_forall_pos_lt_add.mpr fun ε hε => ?_
  obtain ⟨g, w, hg, hw, hlt⟩ := DF.rkG_lp_approx α T (ε / Calpha α) hα (div_pos hε hC)
  have h1 := sliceRank_le_Calpha_lp hWW hα (glActD g T) w hw
  rw [sliceRank_glActD_eq g hg T] at h1
  calc (sliceRank T : ℝ) ≤ Calpha α * lpObjD α w := h1
    _ < Calpha α * (DF.rkG α T + ε / Calpha α) := mul_lt_mul_of_pos_left hlt hC
    _ = Calpha α * DF.rkG α T + ε := by
        rw [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hC.ne']

end Derksen

end TensorRanksII
