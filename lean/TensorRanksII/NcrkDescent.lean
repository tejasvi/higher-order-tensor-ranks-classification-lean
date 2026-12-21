/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkPopcount
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed

/-!
# Galois descent of subspaces over a perfect field (for `main.tex` Lemma `lem:ncrk-descent`)

* `exists_pivots`: every subspace `V ≤ E^m` has pivot coordinates `p : Fin k → m` and vectors
  `R s ∈ V` with `R s (p t) = δ_{st}` and `v = ∑ s, v (p s) • R s` for `v ∈ V` (reduced echelon form).
* `finrank_Fpts`: if `F` is perfect, `F̄ = AlgebraicClosure F`, and `V ≤ F̄^m` is stable under every
  `σ ∈ Gal(F̄/F)` (acting coordinatewise), then its `F`-points `V ∩ F^m` have `dim_F = dim_{F̄} V`
  ("`V` is defined over `F`", `main.tex` line 457). The pivot vectors are `Gal`-fixed, hence have
  entries in `F` (`InfiniteGalois.mem_range_algebraMap_iff_fixed`).
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section Pivots

variable {E : Type*} [Field E] {m : Type*} [Fintype m] [DecidableEq m]

/-- **Pivot coordinates** (reduced echelon form) of a subspace `V ≤ E^m` of dimension `k`. -/
theorem exists_pivots : ∀ (k : ℕ) (V : Submodule E (m → E)), finrank E V = k →
    ∃ (p : Fin k → m) (R : Fin k → m → E), (∀ s, R s ∈ V) ∧
      (∀ s t, R s (p t) = if s = t then 1 else 0) ∧ ∀ v ∈ V, v = ∑ s, v (p s) • R s := by
  intro k
  induction k with
  | zero =>
    intro V hV
    refine ⟨Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun v hv => ?_⟩
    rw [Submodule.finrank_eq_zero] at hV
    rw [hV, Submodule.mem_bot] at hv
    simp [hv]
  | succ k ih =>
    intro V hV
    have hV0 : V ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hV; omega
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    set r : m → E := (v j₀)⁻¹ • v with hr
    have hrV : r ∈ V := V.smul_mem _ hvV
    have hrj : r j₀ = 1 := by
      rw [hr, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hj₀]
    set H : Submodule E (m → E) := LinearMap.ker (LinearMap.proj j₀) with hH
    have hHmem : ∀ w, w ∈ H ↔ w j₀ = 0 := fun w => by
      rw [hH, LinearMap.mem_ker, LinearMap.proj_apply]
    -- `V' = V ∩ {w j₀ = 0}` has dimension `k`
    have hsup : V ⊔ H = ⊤ := by
      refine eq_top_iff.mpr fun w _ => ?_
      have : w = w j₀ • r + (w - w j₀ • r) := by abel
      rw [this]
      refine Submodule.add_mem_sup (V.smul_mem _ hrV) ((hHmem _).mpr ?_)
      rw [Pi.sub_apply, Pi.smul_apply, hrj, smul_eq_mul, mul_one, sub_self]
    have hHrk : finrank E H + 1 = Fintype.card m := by
      have hrng : LinearMap.range (LinearMap.proj j₀ : (m → E) →ₗ[E] E) = ⊤ :=
        LinearMap.range_eq_top.mpr fun c => ⟨Pi.single j₀ c, by simp⟩
      have := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj j₀ : (m → E) →ₗ[E] E)
      rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
      rw [hH]; omega
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V H
    rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card, hV] at hdim
    obtain ⟨p', R', hR'V, hR'p, hR'e⟩ := ih (V ⊓ H) (by omega)
    have hR'V' : ∀ s, R' s ∈ V := fun s => (Submodule.mem_inf.mp (hR'V s)).1
    have hR'j : ∀ s, R' s j₀ = 0 := fun s => (hHmem _).mp (Submodule.mem_inf.mp (hR'V s)).2
    set R₀ : m → E := r - ∑ s, r (p' s) • R' s with hR₀
    have hR₀V : R₀ ∈ V := V.sub_mem hrV (V.sum_mem fun s _ => V.smul_mem _ (hR'V' s))
    have hR₀j : R₀ j₀ = 1 := by
      simp only [hR₀, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hR'j, smul_zero,
        Finset.sum_const_zero, sub_zero, hrj]
    have hR₀p : ∀ t, R₀ (p' t) = 0 := by
      intro t
      simp only [hR₀, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hR'p, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    refine ⟨Fin.cons j₀ p', Fin.cons R₀ R', ?_, ?_, ?_⟩
    · intro s
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hR₀V
      · simpa using hR'V' s
    · intro s t
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
      · simpa using hR₀j
      · simp [hR₀p t, (Fin.succ_ne_zero t).symm]
      · simp [hR'j s, Fin.succ_ne_zero s]
      · simp [hR'p s t, Fin.succ_inj]
    · intro w hw
      have hw' : w - w j₀ • R₀ ∈ V ⊓ H := by
        refine Submodule.mem_inf.mpr ⟨V.sub_mem hw (V.smul_mem _ hR₀V), (hHmem _).mpr ?_⟩
        rw [Pi.sub_apply, Pi.smul_apply, hR₀j, smul_eq_mul, mul_one, sub_self]
      have h1 := hR'e _ hw'
      have h2 : ∀ s, (w - w j₀ • R₀) (p' s) = w (p' s) := fun s => by
        rw [Pi.sub_apply, Pi.smul_apply, hR₀p s, smul_zero, sub_zero]
      simp only [h2] at h1
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← h1]
      abel

end Pivots

section Descent

variable {F : Type*} [Field F] {m : Type*} [Fintype m] [DecidableEq m]

/-- `y ↦ ι ∘ y : F^m → F̄^m`. -/
noncomputable def inclF : (m → F) →ₗ[F] (m → AlgebraicClosure F) where
  toFun y j := algebraMap F (AlgebraicClosure F) (y j)
  map_add' a b := by funext j; simp
  map_smul' c a := by funext j; simp [Algebra.smul_def]

omit [Fintype m] [DecidableEq m] in
lemma inclF_apply (y : m → F) (j : m) : inclF y j = algebraMap F (AlgebraicClosure F) (y j) := rfl

omit [Fintype m] [DecidableEq m] in
lemma inclF_injective : Function.Injective (inclF : (m → F) →ₗ[F] (m → AlgebraicClosure F)) := by
  intro a b h
  funext j
  exact (algebraMap F (AlgebraicClosure F)).injective (congrFun h j)

/-- The `F`-points `V ∩ F^m` of an `F̄`-subspace `V ≤ F̄^m`. -/
noncomputable def Fpts (V : Submodule (AlgebraicClosure F) (m → AlgebraicClosure F)) :
    Submodule F (m → F) :=
  (V.restrictScalars F).comap inclF

omit [Fintype m] [DecidableEq m] in
lemma mem_Fpts {V : Submodule (AlgebraicClosure F) (m → AlgebraicClosure F)} {y : m → F} :
    y ∈ Fpts V ↔ inclF y ∈ V := Iff.rfl

/-- `V` is stable under `Gal(F̄/F)` acting coordinatewise. -/
def GalStable (V : Submodule (AlgebraicClosure F) (m → AlgebraicClosure F)) : Prop :=
  ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v ∈ V, (fun j => σ (v j)) ∈ V

/-- **Galois descent of subspaces** (`main.tex` line 457): over a perfect field `F`, a
`Gal(F̄/F)`-stable subspace `V ≤ F̄^m` has `dim_F (V ∩ F^m) = dim_{F̄} V`. -/
theorem finrank_Fpts [PerfectField F] (V : Submodule (AlgebraicClosure F) (m → AlgebraicClosure F))
    (hV : GalStable V) : finrank F (Fpts V) = finrank (AlgebraicClosure F) V := by
  have : IsSepClosure F (AlgebraicClosure F) :=
    IsSepClosure.of_isAlgClosure_of_perfectField F (AlgebraicClosure F)
  have : IsGalois F (AlgebraicClosure F) := IsSepClosure.isGalois
  obtain ⟨p, R, hRV, hRp, hRe⟩ := exists_pivots _ V rfl
  -- the pivot vectors are `Gal`-fixed
  have hfix : ∀ s j, ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ (R s j) = R s j := by
    intro s j σ
    have hσ := hRe _ (hV σ _ (hRV s))
    have hσ' : (fun j => σ (R s j)) = R s := by
      rw [hσ]
      funext j'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hRp, apply_ite σ, map_one,
        map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun hσ' j
  have hrange : ∀ s j, R s j ∈ Set.range (algebraMap F (AlgebraicClosure F)) := fun s j =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (hfix s j)
  choose w hw using hrange
  have hwR : ∀ s, inclF (w s) = R s := fun s => funext fun j => hw s j
  have hwp : ∀ s t, w s (p t) = if s = t then 1 else 0 := by
    intro s t
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [hw s (p t), hRp, apply_ite (algebraMap F (AlgebraicClosure F)), map_one, map_zero]
  -- `V ∩ F^m = span_F {w s}` and the `w s` are independent
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have := congrFun hc (p t)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hwp, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] at this
    exact this
  have hspan : Fpts V = Submodule.span F (Set.range w) := by
    apply le_antisymm
    · intro y hy
      rw [mem_Fpts] at hy
      have h1 := hRe _ hy
      have h2 : inclF y = inclF (∑ s, y (p s) • w s) := by
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, hwR, inclF_apply, algebraMap_smul]
      rw [inclF_injective h2]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      rw [SetLike.mem_coe, mem_Fpts, hwR]
      exact hRV s
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

end Descent

end TensorRanksII
