/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Theorem12

/-!
# The asymmetric cyclic-arc simplex tensors `T^{(p,q₀)}` (`main.tex` lines 359–387)

For caps `M = (M_r)_r` and `L0` with `∑_r M_r = 2 L0` and `M_{d-1} + 1 ≤ L0` (in the paper
`M_r = p_r n`, `L0 = q₀ n`), the tensor `asymD M L0 σ bK` is the cyclic-arc tensor of the monomial
family `(A) ⊔ (B) ⊔ (C)` of `TensorRanksII.OrderD` with threshold `L0 - M_{d-1}`, contracting the last
mode.

* `asym_count`: Proposition 2.2 for the asymmetric family (`main.tex` lines 376–378):
  `#Z(E) ≤ C' Q^{L0 - M_{d-1} - 1 + R_in}` with `C' = (∏_{s ≠ d-1} (M_s + 1)) (d - 2)^{L0 + 1}`.
* `asym_AR_ge`: `AR_E(T) ≥ L0 (L0 + 1) - log C' / log |E|` over every degree-`L0` extension `L / E`.
* `asym_sliceRank_exact`: `SR_{F_q}(T) = L0 (L0 + 1)` for `K = F_{q^{L0}}`, every
  `σ ∈ Gal(K / F_q)` and every basis (`main.tex` lines 375–380), with no named premises.
-/

open scoped BigOperators

namespace TensorRanksII

section AsymDef

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The asymmetric cyclic-arc simplex tensor with caps `M` and parameter `L0`, contracting the last
mode `d - 1` (`main.tex` lines 361–367). -/
noncomputable def asymD {d : ℕ} (hd : 1 ≤ d) (M : Fin d → ℕ) (L0 : ℕ) (σ : K ≃ₐ[F] K)
    (bK : Module.Basis (Fin L0) F K) :
    TensorD F (fun r : Fin d => ArcIdx (fidx M L0 ⟨d - 1, by omega⟩) M L0 r) :=
  arcTensor (fidx M L0 ⟨d - 1, by omega⟩) M σ bK

/-- `SR_F(T^{(p,q₀)}) ≤ L0 (L0 + 1)` over every field (`main.tex` line 375). -/
theorem asym_sliceRank_le {d : ℕ} (hd : 1 ≤ d) (M : Fin d → ℕ) (L0 : ℕ) (hL0 : 1 ≤ L0)
    (hMsum : ∑ r, M r = 2 * L0) (σ : K ≃ₐ[F] K) (bK : Module.Basis (Fin L0) F K) :
    sliceRank (asymD hd M L0 σ bK) ≤ L0 * (L0 + 1) := by
  have h := arcTensor_sliceRank_le (fidx M L0 ⟨d - 1, by omega⟩) M σ bK (fidx_le _ _ _)
    (le_sum_fidx _ _ _) hL0 (by omega)
  refine h.trans (le_of_eq ?_)
  rw [hMsum]
  congr 1
  omega

end AsymDef

/-- The constant `C' = (∏_{s ≠ d-1} (M_s + 1)) (d - 2)^{L0 + 1}` (`main.tex` line 378). -/
def Casym {d : ℕ} (hd : 1 ≤ d) (M : Fin d → ℕ) (L0 : ℕ) : ℕ :=
  (∏ s : {s : Fin d // s ≠ ⟨d - 1, by omega⟩}, (M s.1 + 1)) * (d - 2) ^ (L0 + 1)

lemma one_le_Casym {d : ℕ} (hd : 3 ≤ d) (M : Fin d → ℕ) (L0 : ℕ) : 1 ≤ Casym (by omega) M L0 := by
  unfold Casym
  refine Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ?_ (pow_ne_zero _ (by omega)))
  exact Finset.prod_ne_zero_iff.mpr fun s _ => by omega

section AsymCount

variable {E L : Type*} [Field E] [Fintype E] [DecidableEq E] [Field L] [Fintype L] [DecidableEq L]
  [Algebra E L]

/-- **Proposition 2.2 for the asymmetric family** (`main.tex` lines 376–378): over every finite field
extension `L / E` and every `τ ∈ Gal(L / E)`, `#Z(E) ≤ C' Q^{L0 - M_{d-1} - 1 + R_in}`, `Q = |L|`. -/
theorem asym_count {d : ℕ} (hd : 3 ≤ d) (M : Fin d → ℕ) (L0 : ℕ)
    (hMrl : M ⟨d - 1, by omega⟩ + 1 ≤ L0) (hMsum : ∑ r, M r = 2 * L0) (τ : L ≃ₐ[E] L)
    (bL : Module.Basis (Fin L0) E L) :
    (zeroSet ⟨d - 1, by omega⟩ (asymD (by omega) M L0 τ bL)).card ≤
      Casym (by omega) M L0 * Fintype.card L ^ (L0 - M ⟨d - 1, by omega⟩ - 1 +
        odRin M L0 ⟨d - 1, by omega⟩) := by
  classical
  set rl : Fin d := ⟨d - 1, by omega⟩ with hrl
  have hcardsub := card_subtype_ne_last rl
  have hsubM := sum_subtype_M (M := M) (rl := rl)
  have hzt : ∀ p : {s : Fin d // s ≠ rl} → ℕ, (∀ s, p s ≤ M s.1) → L0 - M rl ≤ ∑ s, p s →
      1 ≤ odZ rl p → odZ rl p ≤ d - 2 ∧ ∑ s, p s + 1 - (L0 - M rl) ≤ L0 + 1 := by
    intro p hp hS _
    refine ⟨?_, ?_⟩
    · have hle : odZ rl p ≤ d - 1 := by
        unfold odZ
        rw [← hcardsub, ← Finset.card_univ]
        exact Finset.card_filter_le _ _
      by_contra hcon
      have heq : odZ rl p = (Finset.univ : Finset {s : Fin d // s ≠ rl}).card := by
        rw [Finset.card_univ, hcardsub]; omega
      have hall := Finset.filter_card_eq heq
      have h0 : ∑ s, p s = 0 := Finset.sum_eq_zero fun s hs => hall s hs
      omega
    · have hsum : ∑ s, p s ≤ ∑ s : {s : Fin d // s ≠ rl}, M s.1 := Finset.sum_le_sum fun s _ => hp s
      omega
  have h := od_card_formZeroSet_le M L0 rl hMrl (le_of_eq hMsum) (d - 2) (L0 + 1) (by omega) hzt τ
  unfold asymD arcTensor
  rw [card_zeroSet_coeffTensor]
  exact h

/-- `(eq:ord-d-AR)` for the asymmetric family: over every extension `L / E` with `|L| = |E|^{L0}`,
`AR_E(T) ≥ L0 (L0 + 1) - log C' / log |E|` (`main.tex` lines 376–380). -/
theorem asym_AR_ge {d : ℕ} (hd : 3 ≤ d) (M : Fin d → ℕ) (L0 : ℕ)
    (hMrl : M ⟨d - 1, by omega⟩ + 1 ≤ L0) (hMsum : ∑ r, M r = 2 * L0) (τ : L ≃ₐ[E] L)
    (bL : Module.Basis (Fin L0) E L) (hcardL : Fintype.card L = Fintype.card E ^ L0) :
    ((L0 * (L0 + 1) : ℕ) : ℝ) - Real.log (Casym (by omega) M L0 : ℝ) /
        Real.log (Fintype.card E : ℝ) ≤
      analyticRank ⟨d - 1, by omega⟩ (asymD (by omega) M L0 τ bL) := by
  have hZle := asym_count hd M L0 hMrl hMsum τ bL
  have hZpos := zeroSet_card_pos (by omega : 2 ≤ d) (⟨d - 1, by omega⟩ : Fin d)
    (asymD (by omega) M L0 τ bL)
  set rl : Fin d := ⟨d - 1, by omega⟩ with hrl
  set R := odRin M L0 rl with hR
  set Z := (zeroSet rl (asymD (by omega) M L0 τ bL)).card with hZ
  have hsubM := sum_subtype_M (M := M) (rl := rl)
  have hN : (∑ s : {s : Fin d // s ≠ rl}, Fintype.card (ArcIdx (fidx M L0 rl) M L0 s.1)) =
      L0 * (L0 + 1) + (L0 - M rl - 1 + R) * L0 := by
    have h1 : ∀ s : {s : Fin d // s ≠ rl}, Fintype.card (ArcIdx (fidx M L0 rl) M L0 s.1) =
        (M s.1 + Fintype.card {μ : FamMon M L0 rl // fidx M L0 rl μ s.1 = 0}) * L0 := fun s => by
      simp only [ArcIdx, Coord, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
        Finset.card_univ, Fintype.card_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [show ∑ s : {s : Fin d // s ≠ rl}, Fintype.card {μ : FamMon M L0 rl //
        fidx M L0 rl μ s.1 = 0} = R from rfl]
    have hkey : ∑ s : {s : Fin d // s ≠ rl}, M s.1 + R = L0 + 1 + (L0 - M rl - 1 + R) := by
      omega
    rw [hkey]
    ring
  have hq2 : (2 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := E)
  have hlogE_pos : 0 < Real.log (Fintype.card E : ℝ) := Real.log_pos (by linarith)
  have hlogL : Real.log (Fintype.card L : ℝ) = (L0 : ℝ) * Real.log (Fintype.card E : ℝ) := by
    rw [hcardL, Nat.cast_pow, Real.log_pow]
  have hC1 : (1 : ℝ) ≤ (Casym (by omega) M L0 : ℝ) := by exact_mod_cast one_le_Casym hd M L0
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hZr : (Z : ℝ) ≤ (Casym (by omega) M L0 : ℝ) * (Fintype.card L : ℝ) ^ (L0 - M rl - 1 + R) := by
    exact_mod_cast hZle
  have hlogZ : Real.log (Z : ℝ) ≤ Real.log (Casym (by omega) M L0 : ℝ) +
      ((L0 - M rl - 1 + R : ℕ) : ℝ) * Real.log (Fintype.card L : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast hZpos) hZr
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h
    exact h
  unfold analyticRank
  rw [hN]
  push_cast
  rw [hlogL] at hlogZ
  have hdiv : Real.log (Z : ℝ) / Real.log (Fintype.card E : ℝ) ≤
      Real.log (Casym (by omega) M L0 : ℝ) / Real.log (Fintype.card E : ℝ) +
        ((L0 - M rl - 1 + R : ℕ) : ℝ) * (L0 : ℝ) := by
    rw [div_le_iff₀ hlogE_pos, add_mul, div_mul_cancel₀ _ hlogE_pos.ne']
    nlinarith
  push_cast at hdiv ⊢
  linarith

end AsymCount

section AsymFF

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [DecidableEq F] in
/-- For `K = F_{q^{L0}}`, every `σ ∈ Gal(K / F_q)` and every basis, `(T^{(p,q₀)})_{F_{q^m}}` is the
asymmetric tensor of `L = F_{q^{L0 m}}` over `E = F_{q^m}` for `gcd(m, L0) = 1`. -/
theorem asymExt_baseChange {d : ℕ} (hd : 1 ≤ d) (M : Fin d → ℕ) (L0 : ℕ) (hL0 : 2 ≤ L0)
    [NeZero L0] (m : ℕ) [NeZero m] (hcop : Nat.Coprime m L0)
    (σ : FiniteField.Extension F p L0 ≃ₐ[F] FiniteField.Extension F p L0)
    (bK : Module.Basis (Fin L0) F (FiniteField.Extension F p L0)) :
    let E := FiniteField.Extension F p m
    have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    let L := FiniteField.Extension E p L0
    ∃ (τ : L ≃ₐ[E] L) (bL : Module.Basis (Fin L0) E L),
      baseChange (algebraMap F E) (asymD hd M L0 σ bK) = asymD hd M L0 τ bL := by
  obtain ⟨ι, τ, bL, h1, h2, h3⟩ := coprime_setup F p L0 m hL0 hcop bK
  obtain ⟨e, -, he⟩ := FiniteField.Extension.exists_frob_pow_eq F p L0 σ
  subst he
  refine ⟨τ ^ e, bL, arcTensor_baseChange _ _ _ (τ ^ e) ι ?_ h2 _ bL h3⟩
  intro k a
  rw [← zpow_natCast τ e, ← zpow_mul, ← zpow_natCast (FiniteField.Extension.frob F p L0) e,
    ← zpow_mul]
  exact h1 _ a

omit [DecidableEq F] in
/-- `SR_{F_q}(T^{(p,q₀)}) = L0 (L0 + 1)` for `K = F_{q^{L0}}`, every `σ ∈ Gal(K / F_q)` and every
basis (`main.tex` lines 375–380), with no named premises. -/
theorem asym_sliceRank_exact {d : ℕ} (hd : 3 ≤ d) (M : Fin d → ℕ) (L0 : ℕ)
    (hMrl : M ⟨d - 1, by omega⟩ + 1 ≤ L0) (hMsum : ∑ r, M r = 2 * L0) (hL0 : 2 ≤ L0) [NeZero L0]
    (σ : FiniteField.Extension F p L0 ≃ₐ[F] FiniteField.Extension F p L0)
    (bK : Module.Basis (Fin L0) F (FiniteField.Extension F p L0)) :
    sliceRank (asymD (by omega) M L0 σ bK) = L0 * (L0 + 1) := by
  classical
  refine le_antisymm (asym_sliceRank_le (by omega) M L0 (by omega) hMsum σ bK) ?_
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by exact_mod_cast hq2)
  obtain ⟨t, ht⟩ := exists_nat_gt
    (Real.log (Casym (by omega) M L0 : ℝ) / Real.log (Fintype.card F : ℝ))
  have hcop : Nat.Coprime (L0 * t + 1) L0 := by
    have h1 : Nat.Coprime (1 + t * L0) L0 :=
      (Nat.coprime_add_mul_right_left 1 L0 t).mpr (Nat.coprime_one_left _)
    rwa [show 1 + t * L0 = L0 * t + 1 by ring] at h1
  have : NeZero (L0 * t + 1) := ⟨by omega⟩
  let E := FiniteField.Extension F p (L0 * t + 1)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let L := FiniteField.Extension E p L0
  let : Fintype E := Fintype.ofFinite E
  let : DecidableEq E := Classical.decEq E
  let : Fintype L := Fintype.ofFinite L
  let : DecidableEq L := Classical.decEq L
  obtain ⟨τ, bL, hbc⟩ := asymExt_baseChange F p (by omega) M L0 hL0 (L0 * t + 1) hcop σ bK
  have hcardE : Fintype.card E = Fintype.card F ^ (L0 * t + 1) := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hcardL : Fintype.card L = Fintype.card E ^ L0 := by
    rw [Fintype.card_eq_nat_card (α := L), FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hAR := asym_AR_ge (E := E) (L := L) hd M L0 hMrl hMsum τ bL hcardL
  rw [← hbc] at hAR
  have hlogE : Real.log (Fintype.card E : ℝ) =
      ((L0 * t + 1 : ℕ) : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [hcardE, Nat.cast_pow, Real.log_pow]
  rw [hlogE] at hAR
  have : NeZero d := ⟨by omega⟩
  have hSRbc : sliceRank (baseChange (algebraMap F E) (asymD (by omega) M L0 σ bK)) ≤
      sliceRank (asymD (by omega) M L0 σ bK) := sliceRank_baseChange_le _ _
  have hLov := analyticRank_le_sliceRank (by omega : 2 ≤ d) ⟨d - 1, by omega⟩
    (baseChange (algebraMap F E) (asymD (by omega) M L0 σ bK))
  have htm : (t : ℝ) ≤ ((L0 * t + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ_of_le (Nat.le_mul_of_pos_left t (by omega))
  have hmpos : (0 : ℝ) < ((L0 * t + 1 : ℕ) : ℝ) := by positivity
  have herr : Real.log (Casym (by omega) M L0 : ℝ) /
      (((L0 * t + 1 : ℕ) : ℝ) * Real.log (Fintype.card F : ℝ)) < 1 := by
    rw [div_lt_one (mul_pos hmpos hlogq)]
    have := (div_lt_iff₀ hlogq).mp (lt_of_lt_of_le ht htm)
    linarith
  have hbc_r : (sliceRank (baseChange (algebraMap F E) (asymD (by omega) M L0 σ bK)) : ℝ) ≤
      (sliceRank (asymD (by omega) M L0 σ bK) : ℝ) := by exact_mod_cast hSRbc
  have hlt : ((L0 * (L0 + 1) : ℕ) : ℝ) < (sliceRank (asymD (by omega) M L0 σ bK) : ℝ) + 1 := by
    linarith
  have hlt' : L0 * (L0 + 1) < sliceRank (asymD (by omega) M L0 σ bK) + 1 := by exact_mod_cast hlt
  omega

end AsymFF

end TensorRanksII
