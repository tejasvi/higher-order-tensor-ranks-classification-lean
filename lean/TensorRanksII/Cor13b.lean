/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Cor13bInfra

/-!
# Corollary 1.3(2) over finite fields: `Φ_d` is sharp (`main.tex` lines 129, 392–401)

For a finite field `F`, `d ≥ 2`, a direction `v ∈ ℝ_{≥0}^d \ {0}` and `ε > 0`, there is a nonzero
order-`d` tensor `T` over `F` admitting an `F̄`-slice decomposition with mode counts `s` such that
`max_r |s_r/‖s‖₁ - v_r/‖v‖₁| < ε` and `SR_F(T) > (1 - ε) Φ_d(s)` (`cor13_part2`).

Following `main.tex` lines 392–401, with `t_r = √v_r`, `m = max_r t_r`, `R = ∑_r t_r - m`:
* `d = 2`: the identity matrix `I_N` with `s ≈ N v/‖v‖₁` (`cor13b_two`).
* `v` supported on one mode (`R = 0`): the single-entry tensor (`cor13b_single`).
* Case 1 (`m ≤ R`): the asymmetric tensor `T^{(p,K)}` with `p_r ≈ K a'_r`, where `a_r = 2t_r/∑t` is mixed
  with the uniform vector, `a' = (1 - δ) a + δ (2/d)` (`cor13b_case1`).
* Case 2 (`0 < R < m`): `T^{(p,K)} ⊕ I_N` for the boundary vector `v'` (`v'_{r*} = R²`) and
  `N ≈ K² (v_{r*} - R²)/(2R²)` (`cor13b_case2`).

Deviations from the paper's construction, all inside the paper's family: in Cases 1 and 2 the
parameter `n` is fixed to `1` and `q₀ = K → ∞` (the paper fixes `(p, q₀)` and lets `n → ∞`); the contracted
(threshold) mode of `T^{(p,K)}` is always the last mode `d - 1` (the paper relabels modes so that the
maximal mode is last); and the uniform mixing is applied in both cases.

No named premises are used: `SR_F` is bounded below through analytic rank (Lovett, proved), except in
the single-support case where `SR_F(T) ≥ 1` for the nonzero single-entry tensor; and `Φ_d` enters
only through the explicit bound `PhiD_le`.
-/

open scoped BigOperators

namespace TensorRanksII

/-- The conclusion of Corollary 1.3(2) for `(F, d, v, ε)`; here `∑_r v_r = ‖v‖₁` since `v ≥ 0` in every
use. -/
def Cor13bWitness (F : Type*) [Field F] (d : ℕ) (v : Fin d → ℝ) (ε : ℝ) : Prop :=
  ∃ (J : Fin d → Type) (_ : ∀ r, Fintype (J r)) (_ : ∀ r, DecidableEq (J r)) (T : TensorD F J)
    (s : Fin d → ℕ), T ≠ 0 ∧
      HasSliceDecompCounts (baseChange (algebraMap F (AlgebraicClosure F)) T) s ∧
      (∀ r, |(s r : ℝ) / ∑ r', (s r' : ℝ) - v r / ∑ r', v r'| < ε) ∧
      (1 - ε) * PhiD (fun r => (s r : ℝ)) < sliceRank T

section Helpers

lemma PhiD_nonneg {d : ℕ} (s : Fin d → ℝ) : 0 ≤ PhiD s := by
  unfold PhiD
  split_ifs <;> positivity

/-- `|x(x+1)/K² - a²| ≤ (D + 2)²/K` for `K a - 1 ≤ x ≤ K a + D`, `0 ≤ a ≤ 1`, `K ≥ 1`, `D ≥ 1`. -/
lemma sq_close {x a K D : ℝ} (hK : 1 ≤ K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hD : 1 ≤ D)
    (hx1 : K * a - 1 ≤ x) (hx2 : x ≤ K * a + D) :
    |x * (x + 1) / K ^ 2 - a ^ 2| ≤ (D + 2) ^ 2 / K := by
  have hK0 : 0 < K := by linarith
  set e := x - K * a with he
  have he1 : -1 ≤ e := by linarith
  have he2 : e ≤ D := by linarith
  have habs : |e| ≤ D := abs_le.mpr ⟨by linarith, he2⟩
  set w := x + K * a + 1 with hw
  have hw0 : 0 ≤ w := by nlinarith
  have hw1 : w ≤ 2 * K + D + 1 := by nlinarith
  have hid : x * (x + 1) - K ^ 2 * a ^ 2 = e * w + K * a := by rw [he, hw]; ring
  have hew : |e * w| ≤ D * (2 * K + D + 1) := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul habs hw1 hw0 (by linarith)
  have hKa : 0 ≤ K * a ∧ K * a ≤ K := ⟨by positivity, by nlinarith⟩
  have hnum : |x * (x + 1) - K ^ 2 * a ^ 2| ≤ (D + 2) ^ 2 * K := by
    rw [hid]
    calc |e * w + K * a| ≤ |e * w| + |K * a| := abs_add_le _ _
      _ ≤ D * (2 * K + D + 1) + K := by rw [abs_of_nonneg hKa.1]; linarith [hKa.2]
      _ ≤ (D + 2) ^ 2 * K := by
          nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hK),
            mul_nonneg (by linarith : (0 : ℝ) ≤ D) (sub_nonneg.mpr hK)]
  have hK2 : 0 < K ^ 2 := by positivity
  have hrw : x * (x + 1) / K ^ 2 - a ^ 2 = (x * (x + 1) - K ^ 2 * a ^ 2) / K ^ 2 := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hK2, div_le_div_iff₀ hK2 hK0]
  nlinarith [abs_nonneg (x * (x + 1) - K ^ 2 * a ^ 2)]

/-- Properties of the mixed vector `a' = (1 - δ) a + δ (2/d)` (`main.tex` line 396). -/
lemma mix_props {d : ℕ} (hd : 3 ≤ d) {a δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    0 < (1 - δ) * a + δ * (2 / d) ∧ (1 - δ) * a + δ * (2 / d) < 1 ∧
      δ / 3 ≤ 1 - ((1 - δ) * a + δ * (2 / d)) ∧
      |((1 - δ) * a + δ * (2 / d)) - a| ≤ δ ∧
      |((1 - δ) * a + δ * (2 / d)) ^ 2 - a ^ 2| ≤ 2 * δ := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h2d : 2 / (d : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd3
  have h2d0 : 0 < 2 / (d : ℝ) := by positivity
  have hdiff : ((1 - δ) * a + δ * (2 / d)) - a = δ * (2 / d - a) := by ring
  have habs1 : |((1 - δ) * a + δ * (2 / d)) - a| ≤ δ := by
    rw [hdiff, abs_mul, abs_of_pos hδ0]
    have : |2 / (d : ℝ) - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, habs1, ?_⟩
  have hsum : |((1 - δ) * a + δ * (2 / d)) + a| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [sq_sub_sq, abs_mul]
  nlinarith [abs_nonneg (((1 - δ) * a + δ * (2 / d)) - a)]

/-- `p/√2 ≤ √(p(p+1)/2) ≤ (p+1)/√2`. -/
lemma sqrt_tri_bounds (p : ℝ) (hp : 0 ≤ p) :
    p / Real.sqrt 2 ≤ Real.sqrt (p * (p + 1) / 2) ∧
      Real.sqrt (p * (p + 1) / 2) ≤ (p + 1) / Real.sqrt 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  constructor
  · calc p / Real.sqrt 2 = Real.sqrt (p ^ 2) / Real.sqrt 2 := by rw [Real.sqrt_sq hp]
      _ = Real.sqrt (p ^ 2 / 2) := (Real.sqrt_div' _ h2).symm
      _ ≤ Real.sqrt (p * (p + 1) / 2) := Real.sqrt_le_sqrt (by nlinarith)
  · calc Real.sqrt (p * (p + 1) / 2) ≤ Real.sqrt ((p + 1) ^ 2 / 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt ((p + 1) ^ 2) / Real.sqrt 2 := Real.sqrt_div' _ h2
      _ = (p + 1) / Real.sqrt 2 := by rw [Real.sqrt_sq (by linarith)]

lemma sum_range_succ_cast (n : ℕ) : ((∑ i ∈ Finset.range n, (i + 1) : ℕ) : ℝ) = n * (n + 1) / 2 := by
  have h := sum_range_succ_mul_two n
  have h' : ((∑ i ∈ Finset.range n, (i + 1) : ℕ) : ℝ) * 2 = n * (n + 1) := by exact_mod_cast h
  linarith

end Helpers

section Generic

/-- Directions from closeness after scaling by `κ > 0`. -/
lemma dir_of_close {d : ℕ} {v : Fin d → ℝ} (hv : ∀ r, 0 ≤ v r) (hV : 0 < ∑ r, v r)
    (s : Fin d → ℕ) {κ η ε : ℝ} (hκ : 0 < κ) (hxy : ∀ r, |κ * (s r : ℝ) - v r| ≤ η)
    (hηd : (d : ℝ) * η ≤ (∑ r, v r) / 2) (hηε : 2 * ((d : ℝ) + 1) * η / ∑ r, v r < ε) :
    ∀ r, |(s r : ℝ) / ∑ r', (s r' : ℝ) - v r / ∑ r', v r'| < ε := by
  obtain ⟨_, hxr⟩ := dir_close (x := fun r => κ * (s r : ℝ)) (y := v) hv hV hxy hηd
  intro r
  have h := hxr r
  beta_reduce at h
  have e2 : κ * (s r : ℝ) / ∑ r', κ * (s r' : ℝ) = (s r : ℝ) / ∑ r', (s r' : ℝ) := by
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hκ.ne']
  rw [e2] at h
  exact lt_of_le_of_lt h hηε

/-- `Φ_d(s) ≤ (2K + d)²/4 + (2D + 1)²/4` for `s_r = p_r(p_r + 1)/2` with `∑ p_r = 2K`, `p_r ≤ K + D`. -/
lemma phi_caps_bound {d : ℕ} [NeZero d] (p : Fin d → ℕ) {K D : ℝ}
    (hsum : ∑ r, (p r : ℝ) = 2 * K) (hp : ∀ r, (p r : ℝ) ≤ K + D) :
    PhiD (fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) ≤
      (2 * K + d) ^ 2 / 4 + (2 * D + 1) ^ 2 / 4 := by
  set u := Real.sqrt 2 with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsb := fun r => sqrt_tri_bounds (p r : ℝ) (Nat.cast_nonneg _)
  have hsq : ∀ r, Real.sqrt ((fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) r) =
      Real.sqrt ((p r : ℝ) * (p r + 1) / 2) := fun r => by simp only [sum_range_succ_cast]
  have hA : ∑ r, Real.sqrt ((fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) r) ≤
      (2 * K + d) / u := by
    calc _ ≤ ∑ r, ((p r : ℝ) + 1) / u := Finset.sum_le_sum fun r _ => by rw [hsq r]; exact (hsb r).2
      _ = (2 * K + d) / u := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hB : ∀ r, 2 * Real.sqrt ((fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) r) -
      ∑ r', Real.sqrt ((fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) r') ≤
        (2 * D + 1) / u := fun r => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hlow : ∑ r' ∈ Finset.univ.erase r, (p r' : ℝ) / u ≤ ∑ r' ∈ Finset.univ.erase r,
        Real.sqrt ((fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) r') :=
      Finset.sum_le_sum fun r' _ => by rw [hsq r']; exact (hsb r').1
    have herase : ∑ r' ∈ Finset.univ.erase r, (p r' : ℝ) / u = (2 * K - p r) / u := by
      rw [← Finset.sum_div, Finset.sum_erase_eq_sub (Finset.mem_univ r), hsum]
    have hup : Real.sqrt ((fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) r) ≤
        ((p r : ℝ) + 1) / u := by rw [hsq r]; exact (hsb r).2
    have hfin : ((p r : ℝ) + 1) / u - (2 * K - p r) / u ≤ (2 * D + 1) / u := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [hp r]) hu0.le
    linarith
  refine (PhiD_le hA hB).trans (le_of_eq ?_)
  rw [div_pow, div_pow, hu2]
  ring

/-- If `0 ≤ Φ ≤ X + Q`, `0 ≤ Q < ε X`, `X ≤ S` and `ε > 0`, then `(1 - ε) Φ < S`. -/
lemma ratio_lt {Φ X Q S ε : ℝ} (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ X + Q) (hQ0 : 0 ≤ Q) (hQ : Q < ε * X)
    (hXS : X ≤ S) (hε : 0 < ε) : (1 - ε) * Φ < S := by
  have hX : 0 < X := by
    by_contra h; push Not at h; nlinarith
  by_cases hε1 : ε ≤ 1
  · have h1 := mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 - ε)
    nlinarith
  · push Not at hε1
    have : (1 - ε) * Φ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hΦ0
    linarith

end Generic

section Case2Phi

/-- Pure algebra for the Case 2 bound on `Φ_d`. -/
lemma case2_alg {σ Ru D1 D2 P K N δ g d c0 : ℝ} (hσ0 : 0 ≤ σ) (hRu0 : 0 ≤ Ru) (hD1n : 0 ≤ D1)
    (hD2n : 0 ≤ D2) (hD12sum : D1 + D2 ≤ 2 * d + 1) (hD12sq : D1 ^ 2 / 2 + D2 ^ 2 / 2 = c0)
    (hσsq : σ ^ 2 = P * (P + 1) / 2 + N) (hRu2 : Ru ^ 2 = (2 * K - P) ^ 2 / 2) (hRuK : Ru ≤ 2 * K)
    (hσK : σ ≤ K * g) (hKP : (K - P) ^ 2 ≤ δ * K ^ 2 + 2 * d * K + d ^ 2) (hPup : P ≤ K + d) :
    (σ + (Ru + D1)) ^ 2 / 2 + (|σ - Ru| + D2) ^ 2 / 2 ≤
      K ^ 2 + N + (δ * K ^ 2 + (2 * d + 1 / 2 + (g + 2) * (2 * d + 1)) * K + (d ^ 2 + d / 2 + c0)) := by
  have hw : |σ - Ru| ≤ σ + Ru := by rw [abs_le]; constructor <;> linarith
  have hexp : (σ + (Ru + D1)) ^ 2 / 2 + (|σ - Ru| + D2) ^ 2 / 2 =
      σ ^ 2 + Ru ^ 2 + σ * D1 + Ru * D1 + (D1 ^ 2 / 2 + D2 ^ 2 / 2) + |σ - Ru| * D2 := by
    rw [add_sq (|σ - Ru|), sq_abs]; ring
  have hd0 : 0 ≤ 2 * d + 1 := le_trans (add_nonneg hD1n hD2n) hD12sum
  have c1 : |σ - Ru| * D2 ≤ (σ + Ru) * D2 := mul_le_mul_of_nonneg_right hw hD2n
  have c2 : (σ + Ru) * (D1 + D2) ≤ (σ + Ru) * (2 * d + 1) :=
    mul_le_mul_of_nonneg_left hD12sum (add_nonneg hσ0 hRu0)
  have c3 : (σ + Ru) * (2 * d + 1) ≤ (K * g + 2 * K) * (2 * d + 1) :=
    mul_le_mul_of_nonneg_right (add_le_add hσK hRuK) hd0
  have hsplit : σ ^ 2 + Ru ^ 2 = K ^ 2 + N + (K - P) ^ 2 + P / 2 := by
    rw [hσsq, hRu2]; ring
  rw [hexp, hD12sq]
  nlinarith only [c1, c2, c3, hsplit, hKP, hPup]

/-- The `Φ_d` bound for Case 2: `s_r = p_r(p_r + 1)/2 + [r = r_*] N`. -/
lemma case2_phi {d : ℕ} [NeZero d] (p : Fin d → ℕ) (rs : Fin d) (N : ℕ) (a' : Fin d → ℝ)
    {K δ G0 : ℝ} (hK1 : 1 ≤ K) (hKd : (d : ℝ) ≤ K) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd1 : (1 : ℝ) ≤ d)
    (hsum : ∑ r, (p r : ℝ) = 2 * K) (hpub : ∀ r, (p r : ℝ) ≤ K * a' r + d)
    (hplb : ∀ r, K * a' r - 1 ≤ (p r : ℝ)) (ha'le : ∀ r, a' r ≤ a' rs) (ha's1 : a' rs ≤ 1)
    (ha's0 : 1 - δ ≤ a' rs) (hN : (N : ℝ) ≤ K ^ 2 * G0) :
    PhiD (fun r => ((∑ i ∈ Finset.range (p r), (i + 1) + (if r = rs then N else 0) : ℕ) : ℝ)) ≤
      K ^ 2 + N + (δ * K ^ 2 + (2 * d + 1 / 2 + (((d + 1) * (d + 2) / 2 + G0 + 1) / 2 + 2) *
        (2 * d + 1)) * K + ((d : ℝ) ^ 2 + d / 2 + ((d - 1) ^ 2 + (d + 2) ^ 2) / 4)) := by
  classical
  set u := Real.sqrt 2 with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_sqrt.mpr (by norm_num)
  have hKpos : 0 < K := by linarith
  set P := (p rs : ℝ) with hP
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hPup : P ≤ K + d := by
    have := hpub rs; have := mul_le_mul_of_nonneg_left ha's1 hKpos.le; linarith
  have hPlow : K * (1 - δ) - 1 ≤ P := by
    have := hplb rs; have := mul_le_mul_of_nonneg_left ha's0 hKpos.le; linarith
  set sv : Fin d → ℝ := fun r =>
    ((∑ i ∈ Finset.range (p r), (i + 1) + (if r = rs then N else 0) : ℕ) : ℝ) with hsv
  have hsv_ne : ∀ r, r ≠ rs → sv r = (p r : ℝ) * (p r + 1) / 2 := fun r hr => by
    show ((∑ i ∈ Finset.range (p r), (i + 1) + (if r = rs then N else 0) : ℕ) : ℝ) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hr), add_zero, sum_range_succ_cast]
  have hsv_rs : sv rs = P * (P + 1) / 2 + N := by
    show ((∑ i ∈ Finset.range (p rs), (i + 1) + (if rs = rs then N else 0) : ℕ) : ℝ) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Nat.cast_add, sum_range_succ_cast]
  have hsb := fun r => sqrt_tri_bounds (p r : ℝ) (Nat.cast_nonneg _)
  set σ := Real.sqrt (sv rs) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσsq : σ ^ 2 = P * (P + 1) / 2 + N := by
    rw [hσ, Real.sq_sqrt (by rw [hsv_rs]; positivity), hsv_rs]
  have hσlow : P / u ≤ σ := by
    refine (hsb rs).1.trans (Real.sqrt_le_sqrt ?_)
    rw [hsv_rs]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  set E := ∑ r ∈ Finset.univ.erase rs, Real.sqrt (sv r) with hE
  have hEeq : ∀ r ∈ Finset.univ.erase rs, Real.sqrt (sv r) =
      Real.sqrt ((p r : ℝ) * (p r + 1) / 2) := fun r hr => by
    rw [hsv_ne r (Finset.ne_of_mem_erase hr)]
  have hcardE : ((Finset.univ.erase rs).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ rs), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)), Nat.cast_one]
  have hsumE : ∑ r ∈ Finset.univ.erase rs, (p r : ℝ) = 2 * K - P := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ rs), hsum]
  have hElow : (2 * K - P) / u ≤ E := by
    rw [← hsumE, Finset.sum_div]
    exact Finset.sum_le_sum fun r hr => by rw [hEeq r hr]; exact (hsb r).1
  have hEup : E ≤ (2 * K - P + (d - 1)) / u := by
    calc E ≤ ∑ r ∈ Finset.univ.erase rs, ((p r : ℝ) + 1) / u :=
          Finset.sum_le_sum fun r hr => by rw [hEeq r hr]; exact (hsb r).2
      _ = (2 * K - P + (d - 1)) / u := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, hsumE, Finset.sum_const, nsmul_eq_mul,
            mul_one, hcardE]
  have hSig : ∑ r, Real.sqrt (sv r) = σ + E := (Finset.add_sum_erase _ _ (Finset.mem_univ rs)).symm
  set Ru := (2 * K - P) / u with hRu
  have hRu0 : 0 ≤ Ru := div_nonneg (by linarith) hu0.le
  have hA : ∑ r, Real.sqrt (sv r) ≤ σ + (Ru + (d - 1) / u) := by
    rw [hSig, hRu, ← add_div]; linarith
  have hB : ∀ r, 2 * Real.sqrt (sv r) - ∑ r', Real.sqrt (sv r') ≤ |σ - Ru| + (d + 2) / u := by
    intro r
    rw [hSig]
    have hD2 : 0 ≤ ((d : ℝ) + 2) / u := by positivity
    by_cases hr : r = rs
    · rw [hr, ← hσ]
      have := le_abs_self (σ - Ru)
      linarith
    · have hmem : r ∈ Finset.univ.erase rs := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
      have hsingle : Real.sqrt (sv r) ≤ E :=
        Finset.single_le_sum (f := fun r => Real.sqrt (sv r)) (fun _ _ => Real.sqrt_nonneg _) hmem
      have hup : Real.sqrt (sv r) ≤ ((p r : ℝ) + 1) / u := by rw [hEeq r hmem]; exact (hsb r).2
      have hpr : (p r : ℝ) + 1 - P ≤ d + 2 := by
        have h1 := hpub r
        have h2 := mul_le_mul_of_nonneg_left (ha'le r) hKpos.le
        have h3 := hplb rs
        linarith
      have hdiff : ((p r : ℝ) + 1) / u - P / u ≤ ((d : ℝ) + 2) / u := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hpr hu0.le
      have := abs_nonneg (σ - Ru)
      linarith
  have hD1n : 0 ≤ ((d : ℝ) - 1) / u := div_nonneg (by linarith) hu0.le
  have hD2n : 0 ≤ ((d : ℝ) + 2) / u := by positivity
  have hD12sum : ((d : ℝ) - 1) / u + ((d : ℝ) + 2) / u ≤ 2 * d + 1 := by
    rw [← add_div]
    have := div_le_self (by linarith : (0 : ℝ) ≤ (d - 1) + (d + 2)) hu1
    linarith
  have hD12sq : (((d : ℝ) - 1) / u) ^ 2 / 2 + (((d : ℝ) + 2) / u) ^ 2 / 2 =
      (((d : ℝ) - 1) ^ 2 + (d + 2) ^ 2) / 4 := by
    rw [div_pow, div_pow, hu2]; ring
  have hRu2 : Ru ^ 2 = (2 * K - P) ^ 2 / 2 := by rw [hRu, div_pow, hu2]
  have hRuK : Ru ≤ 2 * K := by
    have := div_le_self (by linarith : (0 : ℝ) ≤ 2 * K - P) hu1
    rw [hRu]; linarith
  have hσK : σ ≤ K * (((d + 1) * (d + 2) / 2 + G0 + 1) / 2) := by
    have h1 : P * (P + 1) ≤ (K + d) * (K + d + 1) :=
      mul_le_mul hPup (by linarith) (by linarith) (by linarith)
    have h2a : K + d ≤ K * (d + 1) := by
      have := mul_le_mul_of_nonneg_right hK1 (by linarith : (0 : ℝ) ≤ d); linarith
    have h2b : K + d + 1 ≤ K * (d + 2) := by
      have := mul_le_mul_of_nonneg_right hK1 (by linarith : (0 : ℝ) ≤ d + 1); linarith
    have h2 : (K + d) * (K + d + 1) ≤ (K * (d + 1)) * (K * (d + 2)) :=
      mul_le_mul h2a h2b (by linarith) (by positivity)
    have hσ2 : σ ^ 2 ≤ K ^ 2 * ((d + 1) * (d + 2) / 2 + G0) := by
      rw [hσsq]
      have e : (K * (d + 1)) * (K * (d + 2)) = K ^ 2 * ((d + 1) * (d + 2)) := by ring
      linarith
    have h3 : 2 * σ * K ≤ σ ^ 2 + K ^ 2 := by have := sq_nonneg (σ - K); linarith
    have h4 : σ * (2 * K) ≤ (K * (((d + 1) * (d + 2) / 2 + G0 + 1) / 2)) * (2 * K) := by
      have e : (K * (((d + 1) * (d + 2) / 2 + G0 + 1) / 2)) * (2 * K) =
          K ^ 2 * ((d + 1) * (d + 2) / 2 + G0) + K ^ 2 := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hKP : (K - P) ^ 2 ≤ δ * K ^ 2 + 2 * d * K + d ^ 2 := by
    have h3 : |K - P| ≤ K * δ + d := abs_le.mpr ⟨by
      have := mul_nonneg hKpos.le hδ0; linarith, by linarith⟩
    have h4 : (K - P) ^ 2 ≤ (K * δ + d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h5 : δ ^ 2 ≤ δ := by
      have := mul_le_mul_of_nonneg_left hδ1 hδ0; nlinarith only [this]
    have h6 : K ^ 2 * δ ^ 2 ≤ K ^ 2 * δ := mul_le_mul_of_nonneg_left h5 (sq_nonneg K)
    have h7 : K * δ * d ≤ K * d := by
      have := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hKpos.le (by linarith : (0 : ℝ) ≤ d))
      linarith
    have e : (K * δ + d) ^ 2 = K ^ 2 * δ ^ 2 + 2 * (K * δ * d) + d ^ 2 := by ring
    linarith
  exact (PhiD_le (s := sv) hA hB).trans
    (case2_alg hσ0 hRu0 hD1n hD2n hD12sum hD12sq hσsq hRu2 hRuK hσK hKP hPup)

end Case2Phi

section Cases

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- **`d = 2`**: the identity matrix (`main.tex` line 392). -/
theorem cor13b_two (v : Fin 2 → ℝ) (hv : ∀ r, 0 ≤ v r) (hV : 0 < ∑ r, v r) (ε : ℝ) (hε : 0 < ε) :
    Cor13bWitness F 2 v ε := by
  classical
  set Y := ∑ r, v r with hY
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε + 8)
  have hK8 : (8 : ℝ) ≤ K := by
    have : 0 ≤ 8 / ε := by positivity
    linarith
  have hKpos : (0 : ℝ) < K := by linarith
  let s : Fin 2 → ℕ := fun r => ⌊(K : ℝ) * (v r / Y)⌋₊
  have hs1 : ∀ r, (s r : ℝ) ≤ K * (v r / Y) := fun r =>
    Nat.floor_le (mul_nonneg hKpos.le (div_nonneg (hv r) hV.le))
  have hs2 : ∀ r, (K : ℝ) * (v r / Y) - 1 < s r := fun r => by
    have := Nat.lt_floor_add_one ((K : ℝ) * (v r / Y)); linarith
  -- direction: `x_r = s_r / K` is `1/K`-close to `v_r / Y`
  have hyY : ∑ r, v r / Y = 1 := by rw [← Finset.sum_div, div_self hV.ne']
  have hxy : ∀ r, |(s r : ℝ) / K - v r / Y| ≤ 1 / K := fun r => by
    have h1 : (s r : ℝ) / K - v r / Y = ((s r : ℝ) - K * (v r / Y)) / K := by field_simp
    rw [h1, abs_div, abs_of_pos hKpos]
    refine div_le_div_of_nonneg_right ?_ hKpos.le
    exact abs_le.mpr ⟨by linarith [hs2 r], by linarith [hs1 r]⟩
  have hdir := dir_close (x := fun r => (s r : ℝ) / K) (y := fun r => v r / Y) (η := 1 / K)
    (fun r => div_nonneg (hv r) hV.le) (by rw [hyY]; norm_num) hxy
    (by
      rw [hyY]
      push_cast
      rw [mul_one_div, div_le_div_iff₀ hKpos (by norm_num)]
      linarith)
  obtain ⟨hxpos, hxr⟩ := hdir
  have hxsum : ∑ r, (s r : ℝ) / K = (∑ r, (s r : ℝ)) / K := by rw [Finset.sum_div]
  have hspos : 0 < ∑ r, (s r : ℝ) := by
    rw [hxsum] at hxpos; exact (div_pos_iff_of_pos_right hKpos).mp hxpos
  set N := ∑ r, s r with hN
  have hNr : ((N : ℕ) : ℝ) = ∑ r, (s r : ℝ) := by rw [hN]; push_cast; rfl
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := by rw [hNr]; exact hspos
    exact_mod_cast this
  have hSRN : N ≤ sliceRank (idD F 2 N) := sliceRank_idD_two_ge F N
  refine ⟨fun _ => Fin N, fun _ => inferInstance, fun _ => inferInstance, idD F 2 N, s, ?_, ?_, ?_, ?_⟩
  · exact ne_zero_of_sliceRank_pos (by omega)
  · rw [baseChange_idD]
    exact hasSliceDecompCounts_idD N s hN.symm
  · intro r
    have h := hxr r
    beta_reduce at h
    have e1 : (s r : ℝ) / K / ∑ r', (s r' : ℝ) / K = (s r : ℝ) / ∑ r', (s r' : ℝ) := by
      rw [hxsum]; field_simp
    have e2 : v r / Y / ∑ r', v r' / Y = v r / ∑ r', v r' := by rw [hyY, div_one]
    rw [e1, e2, hyY, div_one] at h
    calc |(s r : ℝ) / ∑ r', (s r' : ℝ) - v r / ∑ r', v r'| ≤ 2 * ((2 : ℕ) + 1) * (1 / K) := h
      _ < ε := by
          push_cast
          rw [mul_one_div, div_lt_iff₀ hKpos]
          have := (div_lt_iff₀ hε).mp (show 8 / ε < K by linarith)
          nlinarith
  · -- `Φ_2(s) ≤ s_1 + s_2 = N ≤ SR_F(I_N)`
    have hPhi : PhiD (fun r => (s r : ℝ)) ≤ N := by
      have hB : ∀ r : Fin 2, 2 * Real.sqrt ((fun r => (s r : ℝ)) r) -
          ∑ r', Real.sqrt ((fun r => (s r : ℝ)) r') ≤ |Real.sqrt (s 0) - Real.sqrt (s 1)| := by
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · show 2 * Real.sqrt (s 0) - ∑ r', Real.sqrt (s r') ≤ _
          rw [Fin.sum_univ_two]
          have := le_abs_self (Real.sqrt (s 0) - Real.sqrt (s 1))
          linarith
        · show 2 * Real.sqrt (s 1) - ∑ r', Real.sqrt (s r') ≤ _
          rw [Fin.sum_univ_two]
          have := neg_abs_le (Real.sqrt (s 0) - Real.sqrt (s 1))
          linarith
      have h := PhiD_le (s := fun r => (s r : ℝ))
        (A := Real.sqrt (s 0) + Real.sqrt (s 1))
        (le_of_eq (by show ∑ r, Real.sqrt (s r) = _; rw [Fin.sum_univ_two])) hB
      refine h.trans (le_of_eq ?_)
      rw [sq_abs, hNr, Fin.sum_univ_two]
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (s 0) : (0 : ℝ) ≤ s 0)
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (s 1) : (0 : ℝ) ≤ s 1)
      have e : (Real.sqrt (s 0) + Real.sqrt (s 1)) ^ 2 / 2 +
          (Real.sqrt (s 0) - Real.sqrt (s 1)) ^ 2 / 2 =
          Real.sqrt (s 0) ^ 2 + Real.sqrt (s 1) ^ 2 := by ring
      rw [e, h0, h1]
    have hSR : (N : ℝ) ≤ sliceRank (idD F 2 N) := by exact_mod_cast hSRN
    have hPhi0 := PhiD_nonneg (fun r => (s r : ℝ))
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    by_cases hε1 : ε ≤ 1
    · nlinarith
    · push Not at hε1; nlinarith

omit [Fintype F] [DecidableEq F] in
/-- **Single support**: if `v` is supported on one mode `r₀`, the single-entry tensor works. -/
theorem cor13b_single {d : ℕ} [NeZero d] (v : Fin d → ℝ) (r0 : Fin d) (hvr : 0 < v r0)
    (hv0 : ∀ r, r ≠ r0 → v r = 0) (ε : ℝ) (hε : 0 < ε) : Cor13bWitness F d v ε := by
  classical
  let s : Fin d → ℕ := fun r => if r = r0 then 1 else 0
  have hs : ∑ r, s r = 1 := by simp [s]
  have hT : idD F d 1 ≠ 0 := by
    intro h
    have h0 := congrFun h (fun _ => 0)
    simp [idD] at h0
  have hSR : 1 ≤ sliceRank (idD F d 1) := sliceRank_pos hT
  refine ⟨fun _ => Fin 1, fun _ => inferInstance, fun _ => inferInstance, idD F d 1, s, hT, ?_, ?_, ?_⟩
  · rw [baseChange_idD]
    exact hasSliceDecompCounts_idD 1 s hs
  · intro r
    have hsr : ∑ r', (s r' : ℝ) = 1 := by exact_mod_cast hs
    have hvsum : ∑ r', v r' = v r0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
        Finset.sum_eq_zero fun r' hr' => hv0 r' (Finset.ne_of_mem_erase hr'), add_zero]
    rw [hsr, hvsum, div_one]
    by_cases h : r = r0
    · subst h; simp [s, div_self hvr.ne', hε]
    · simp [s, h, hv0 r h, hε]
  · have hPhi : PhiD (fun r => (s r : ℝ)) ≤ 1 := by
      have h := PhiD_le (s := fun r => (s r : ℝ)) (A := 1) (B := 1)
        (le_of_eq (by
          rw [Finset.sum_eq_single r0]
          · simp [s]
          · intro b _ hb; simp [s, hb]
          · intro h; exact absurd (Finset.mem_univ r0) h))
        (fun r => by
          have h1 : Real.sqrt ((s r : ℕ) : ℝ) ≤ 1 := by
            rw [Real.sqrt_le_one]; by_cases h : r = r0 <;> simp [s, h]
          have h2 : 0 ≤ ∑ r', Real.sqrt ((fun r => (s r : ℝ)) r') :=
            Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
          have h3 : Real.sqrt ((fun r => (s r : ℝ)) r) ≤ ∑ r', Real.sqrt ((fun r => (s r : ℝ)) r') :=
            Finset.single_le_sum (f := fun r' => Real.sqrt ((fun r => (s r : ℝ)) r'))
              (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ r)
          simp only at h3 ⊢
          linarith)
      refine h.trans (le_of_eq ?_)
      norm_num
    have hPhi0 := PhiD_nonneg (fun r => (s r : ℝ))
    have hSRr : (1 : ℝ) ≤ sliceRank (idD F d 1) := by exact_mod_cast hSR
    by_cases hε1 : ε ≤ 1
    · nlinarith
    · push Not at hε1; nlinarith

omit [DecidableEq F] in
/-- **Case 1** (`max_r √v_r ≤ ∑_r √v_r - max_r √v_r`, `d ≥ 3`): the asymmetric tensor with mixed caps
(`main.tex` line 396). -/
theorem cor13b_case1 {d : ℕ} (hd : 3 ≤ d) (v : Fin d → ℝ) (hv : ∀ r, 0 ≤ v r)
    (hV : 0 < ∑ r, v r) (hcase : 2 * (⨆ r, Real.sqrt (v r)) ≤ ∑ r, Real.sqrt (v r))
    (ε : ℝ) (hε : 0 < ε) : Cor13bWitness F d v ε := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  -- the profile `a_r = 2 √v_r / ∑ √v`
  obtain ⟨a, c, ha0, ha1, hasum, hcpos, hav⟩ : ∃ (a : Fin d → ℝ) (c : ℝ), (∀ r, 0 ≤ a r) ∧
      (∀ r, a r ≤ 1) ∧ ∑ r, a r = 2 ∧ 0 < c ∧ ∀ r, c * a r ^ 2 = v r := by
    set t : Fin d → ℝ := fun r => Real.sqrt (v r) with ht
    have htm : ∀ r, t r ≤ ⨆ r, t r := fun r => le_ciSup (Set.finite_range t).bddAbove r
    have ht0 : ∀ r, 0 ≤ t r := fun r => Real.sqrt_nonneg _
    have hSpos : 0 < ∑ r, t r := by
      obtain ⟨r0, hr0⟩ : ∃ r, 0 < v r := by
        by_contra h; push Not at h
        have := Finset.sum_nonpos (s := Finset.univ) (fun r _ => h r); linarith
      exact lt_of_lt_of_le (Real.sqrt_pos.mpr hr0)
        (Finset.single_le_sum (f := t) (fun r _ => ht0 r) (Finset.mem_univ r0))
    refine ⟨fun r => 2 * t r / ∑ r', t r', (∑ r', t r') ^ 2 / 4,
      fun r => div_nonneg (by linarith [ht0 r]) hSpos.le,
      fun r => (div_le_one hSpos).mpr (by linarith [htm r]), ?_, by positivity, fun r => ?_⟩
    · rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp
    · show (∑ r', t r') ^ 2 / 4 * (2 * t r / ∑ r', t r') ^ 2 = v r
      rw [← Real.sq_sqrt (hv r)]; field_simp; ring
  set Y := ∑ r, v r with hY
  obtain ⟨ηs, hηsdef⟩ : ∃ ηs, ηs = min (ε * Y / (4 * (d + 1))) (Y / (2 * d)) := ⟨_, rfl⟩
  have hηs : 0 < ηs := by rw [hηsdef]; exact lt_min (by positivity) (by positivity)
  have hηs1 : ηs ≤ ε * Y / (4 * (d + 1)) := by rw [hηsdef]; exact min_le_left _ _
  have hηs2 : ηs ≤ Y / (2 * d) := by rw [hηsdef]; exact min_le_right _ _
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min 1 (ηs / (4 * c)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
  have hδc : 2 * c * δ ≤ ηs / 2 := by
    have h1 : δ ≤ ηs / (4 * c) := by rw [hδdef]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * c)
    have h3 : 2 * c * (ηs / (4 * c)) = ηs / 2 := by field_simp; ring
    linarith
  obtain ⟨a', ha'def⟩ : ∃ a' : Fin d → ℝ, a' = fun r => (1 - δ) * a r + δ * (2 / d) := ⟨_, rfl⟩
  have hmix : ∀ r, 0 < a' r ∧ a' r < 1 ∧ δ / 3 ≤ 1 - a' r ∧ |a' r - a r| ≤ δ ∧
      |a' r ^ 2 - a r ^ 2| ≤ 2 * δ := fun r => by
    rw [ha'def]; exact mix_props hd (ha0 r) (ha1 r) hδ0 hδ1
  have ha'sum : ∑ r, a' r = 2 := by
    rw [ha'def, Finset.sum_add_distrib, ← Finset.mul_sum, hasum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (d : ℝ) ^ 2 / 4 + (2 * d + 1) ^ 2 / 4 := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 + 3 * d / δ + 2 * c * (d + 2) ^ 2 / ηs + (d + c0) / ε)
  have hq1 : 0 ≤ 3 * (d : ℝ) / δ := by positivity
  have hq2 : 0 ≤ 2 * c * ((d : ℝ) + 2) ^ 2 / ηs := by positivity
  have hq3 : 0 ≤ ((d : ℝ) + c0) / ε := by positivity
  have hKR : (2 : ℝ) < K := by linarith
  have hK2 : 2 ≤ K := by exact_mod_cast hKR.le
  have hKpos : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hKd : (d : ℝ) ≤ K * (1 - a' ⟨d - 1, by omega⟩) := by
    have h1 : 3 * (d : ℝ) / δ < K := by linarith
    have h2 := (div_lt_iff₀ hδ0).mp h1
    have h3 := (hmix ⟨d - 1, by omega⟩).2.2.1
    have h4 := mul_le_mul_of_nonneg_left h3 hKpos.le
    linarith
  have hKη : c * ((d : ℝ) + 2) ^ 2 / K ≤ ηs / 2 := by
    have h1 : 2 * c * ((d : ℝ) + 2) ^ 2 / ηs < K := by linarith
    rw [div_lt_iff₀ hηs] at h1
    rw [div_le_iff₀ hKpos]
    linarith
  have hKε : (d : ℝ) * K + c0 < ε * K ^ 2 := by
    have h1 : ((d : ℝ) + c0) / ε < K := by linarith
    rw [div_lt_iff₀ hε] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hKpos
    have h3 : c0 ≤ K * c0 := le_mul_of_one_le_left hc00 hK1
    nlinarith only [h2, h3]
  -- the caps
  obtain ⟨p, hpdef⟩ : ∃ p : Fin d → ℕ, p = approxCaps (by omega) a' K := ⟨_, rfl⟩
  obtain ⟨hpsum, hplast, _, hpub⟩ :=
    approxCaps_props (by omega) a' (fun r => (hmix r).1) (fun r => (hmix r).2.1) ha'sum K hKd
  have hplb := approxCaps_ge (by omega) a' (fun r => (hmix r).1) ha'sum K
  rw [← hpdef] at hpsum hplast hpub hplb
  have hpsumR : ∑ r, (p r : ℝ) = 2 * K := by exact_mod_cast hpsum
  have hpr : ∀ r, (p r : ℝ) ≤ K + d := fun r => by
    have h1 := hpub r
    have h2 := mul_le_mul_of_nonneg_left (hmix r).2.1.le hKpos.le
    linarith
  have : NeZero K := ⟨by omega⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  obtain ⟨T, hTdef⟩ : ∃ T : TensorD F (fun r : Fin d => ArcIdx (fidx p K ⟨d - 1, by omega⟩) p K r),
      T = asymD (by omega) p K (FiniteField.Extension.frob F (ringChar F) K)
        (extBasis F (ringChar F) K) := ⟨_, rfl⟩
  have hSR : sliceRank T = K * (K + 1) := by
    rw [hTdef]; exact asym_sliceRank_exact F (ringChar F) hd p K hplast hpsum hK2 _ _
  have hSRr : ((K : ℝ) ^ 2) ≤ (sliceRank T : ℝ) := by
    rw [hSR]; push_cast; nlinarith only [hKpos]
  have hdec : HasSliceDecompCounts (baseChange (algebraMap F (AlgebraicClosure F)) T)
      (fun r => ∑ i ∈ Finset.range (p r), (i + 1)) := by
    rw [hTdef]; exact hasSliceDecompCounts_asym F (ringChar F) hd p K
  refine ⟨_, fun _ => inferInstance, fun _ => inferInstance, T,
    fun r => ∑ i ∈ Finset.range (p r), (i + 1), ?_, hdec, ?_, ?_⟩
  · exact ne_zero_of_sliceRank_pos (by rw [hSR]; exact Nat.mul_pos (by omega) (by omega))
  · -- direction
    have hκpos : 0 < 2 * c / (K : ℝ) ^ 2 := by positivity
    refine dir_of_close hv hV _ hκpos (η := ηs) (fun r => ?_) ?_ ?_
    · have hsq := sq_close (x := (p r : ℝ)) (a := a' r) (K := K) (D := d) hK1
        (hmix r).1.le (hmix r).2.1.le (by linarith) (hplb r) (hpub r)
      have e1 : 2 * c / (K : ℝ) ^ 2 * ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ) - v r =
          c * ((p r : ℝ) * (p r + 1) / K ^ 2 - a' r ^ 2) + c * (a' r ^ 2 - a r ^ 2) := by
        rw [sum_range_succ_cast, ← hav r]; field_simp; ring
      rw [e1]
      have h1 := abs_add_le (c * ((p r : ℝ) * (p r + 1) / K ^ 2 - a' r ^ 2)) (c * (a' r ^ 2 - a r ^ 2))
      rw [abs_mul, abs_mul, abs_of_pos hcpos] at h1
      have h2 := mul_le_mul_of_nonneg_left hsq hcpos.le
      have h3 := mul_le_mul_of_nonneg_left (hmix r).2.2.2.2 hcpos.le
      have h4 : c * (((d : ℝ) + 2) ^ 2 / K) = c * ((d : ℝ) + 2) ^ 2 / K := by ring
      linarith
    · rw [le_div_iff₀ (by positivity)] at hηs2; linarith
    · rw [div_lt_iff₀ hV]
      rw [le_div_iff₀ (by positivity)] at hηs1
      have hεY : 0 < ε * Y := by positivity
      linarith
  · -- ratio
    have hPhi := phi_caps_bound p hpsumR hpr
    have hPhi' : PhiD (fun r => ((∑ i ∈ Finset.range (p r), (i + 1) : ℕ) : ℝ)) ≤
        (K : ℝ) ^ 2 + ((d : ℝ) * K + c0) := hPhi.trans (le_of_eq (by rw [hc0]; ring))
    exact ratio_lt (PhiD_nonneg _) hPhi' (by positivity) hKε hSRr hε

omit [DecidableEq F] in
/-- **Case 2** (`0 < R < max_r √v_r`, `d ≥ 3`, `r_*` a maximizing mode): `T^{(p,K)} ⊕ I_N` for the
boundary profile (`main.tex` lines 397–401). -/
theorem cor13b_case2 {d : ℕ} (hd : 3 ≤ d) (v : Fin d → ℝ) (hv : ∀ r, 0 ≤ v r)
    (hV : 0 < ∑ r, v r) (rs : Fin d)
    (hRpos : 0 < ∑ r ∈ Finset.univ.erase rs, Real.sqrt (v r))
    (hcase : ∑ r ∈ Finset.univ.erase rs, Real.sqrt (v r) < Real.sqrt (v rs))
    (ε : ℝ) (hε : 0 < ε) : Cor13bWitness F d v ε := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  obtain ⟨R, hRdef⟩ : ∃ R, R = ∑ r ∈ Finset.univ.erase rs, Real.sqrt (v r) := ⟨_, rfl⟩
  rw [← hRdef] at hRpos hcase
  have htR : ∀ r, r ≠ rs → Real.sqrt (v r) ≤ R := fun r hr => by
    rw [hRdef]
    exact Finset.single_le_sum (f := fun r => Real.sqrt (v r)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  -- boundary profile
  obtain ⟨a, ha0, ha1, hasum, has1, hav⟩ : ∃ a : Fin d → ℝ, (∀ r, 0 ≤ a r) ∧ (∀ r, a r ≤ 1) ∧
      ∑ r, a r = 2 ∧ a rs = 1 ∧ ∀ r, r ≠ rs → R ^ 2 * a r ^ 2 = v r := by
    refine ⟨fun r => if r = rs then 1 else Real.sqrt (v r) / R, fun r => ?_, fun r => ?_, ?_,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), fun r hr => ?_⟩
    · show (0 : ℝ) ≤ if r = rs then 1 else Real.sqrt (v r) / R
      by_cases h : r = rs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; positivity
    · show (if r = rs then (1 : ℝ) else Real.sqrt (v r) / R) ≤ 1
      by_cases h : r = rs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), div_le_one hRpos]; exact htR r h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rs), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        Finset.sum_congr rfl fun r hr => ite_eq_right_of_eq_false _ _
          (eq_false (Finset.ne_of_mem_erase hr)), ← Finset.sum_div, ← hRdef, div_self hRpos.ne']
      norm_num
    · show R ^ 2 * (if r = rs then 1 else Real.sqrt (v r) / R) ^ 2 = v r
      rw [ite_eq_right_of_eq_false _ _ (eq_false hr), div_pow, Real.sq_sqrt (hv r)]
      field_simp
  have ha_le : ∀ r, a r ≤ a rs := fun r => by rw [has1]; exact ha1 r
  set c := R ^ 2 with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = v rs - c := ⟨_, rfl⟩
  have hΔ : 0 < Δ := by
    have h1 : R ^ 2 < Real.sqrt (v rs) ^ 2 := pow_lt_pow_left₀ hcase hRpos.le (by norm_num)
    rw [Real.sq_sqrt (hv rs)] at h1
    rw [hΔdef, hc]; linarith
  set Y := ∑ r, v r with hY
  obtain ⟨ηs, hηsdef⟩ : ∃ ηs, ηs = min (ε * Y / (4 * (d + 1))) (Y / (2 * d)) := ⟨_, rfl⟩
  have hηs : 0 < ηs := by rw [hηsdef]; exact lt_min (by positivity) (by positivity)
  have hηs1 : ηs ≤ ε * Y / (4 * (d + 1)) := by rw [hηsdef]; exact min_le_left _ _
  have hηs2 : ηs ≤ Y / (2 * d) := by rw [hηsdef]; exact min_le_right _ _
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min 1 (ηs / (8 * c))) (ε / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]; exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 2 := by rw [hδdef]; exact min_le_right _ _
  have hδc : 2 * c * δ ≤ ηs / 4 := by
    have h1 : δ ≤ ηs / (8 * c) := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * c)
    have h3 : 2 * c * (ηs / (8 * c)) = ηs / 4 := by field_simp; ring
    linarith
  obtain ⟨a', ha'def⟩ : ∃ a' : Fin d → ℝ, a' = fun r => (1 - δ) * a r + δ * (2 / d) := ⟨_, rfl⟩
  have hmix : ∀ r, 0 < a' r ∧ a' r < 1 ∧ δ / 3 ≤ 1 - a' r ∧ |a' r - a r| ≤ δ ∧
      |a' r ^ 2 - a r ^ 2| ≤ 2 * δ := fun r => by
    rw [ha'def]; exact mix_props hd (ha0 r) (ha1 r) hδ0 hδ1
  have ha'sum : ∑ r, a' r = 2 := by
    rw [ha'def, Finset.sum_add_distrib, ← Finset.mul_sum, hasum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have ha'le : ∀ r, a' r ≤ a' rs := fun r => by
    rw [ha'def]
    have := mul_le_mul_of_nonneg_left (ha_le r) (by linarith : (0 : ℝ) ≤ 1 - δ)
    show (1 - δ) * a r + δ * (2 / d) ≤ (1 - δ) * a rs + δ * (2 / d)
    linarith
  have ha's0 : 1 - δ ≤ a' rs := by
    rw [ha'def]
    show 1 - δ ≤ (1 - δ) * a rs + δ * (2 / d)
    rw [has1]
    have : 0 ≤ δ * (2 / (d : ℝ)) := by positivity
    linarith
  obtain ⟨G0, hG0def⟩ : ∃ G0, G0 = Δ / (2 * c) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G0 := by rw [hG0def]; positivity
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 2 * d + 1 / 2 + (((d + 1) * (d + 2) / 2 + G0 + 1) / 2 + 2) *
      (2 * d + 1) := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = (d : ℝ) ^ 2 + d / 2 + ((d - 1) ^ 2 + (d + 2) ^ 2) / 4 := ⟨_, rfl⟩
  have hC1n : 0 ≤ C1 := by rw [hC1]; positivity
  have hC0n : 0 ≤ C0 := by rw [hC0]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 + d + 3 * d / δ + 2 * c * (d + 2) ^ 2 / ηs + 8 * c / ηs +
    2 * (C1 + C0) / ε)
  have hq1 : 0 ≤ 3 * (d : ℝ) / δ := by positivity
  have hq2 : 0 ≤ 2 * c * ((d : ℝ) + 2) ^ 2 / ηs := by positivity
  have hq3 : 0 ≤ 8 * c / ηs := by positivity
  have hq4 : 0 ≤ 2 * (C1 + C0) / ε := by positivity
  have hKR : (2 : ℝ) < K := by linarith
  have hK2 : 2 ≤ K := by exact_mod_cast hKR.le
  have hKpos : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hKdR : (d : ℝ) ≤ K := by linarith
  have hKd : (d : ℝ) ≤ K * (1 - a' ⟨d - 1, by omega⟩) := by
    have h1 : 3 * (d : ℝ) / δ < K := by linarith
    have h2 := (div_lt_iff₀ hδ0).mp h1
    have h3 := (hmix ⟨d - 1, by omega⟩).2.2.1
    have h4 := mul_le_mul_of_nonneg_left h3 hKpos.le
    linarith
  have hKη1 : c * ((d : ℝ) + 2) ^ 2 / K ≤ ηs / 2 := by
    have h1 : 2 * c * ((d : ℝ) + 2) ^ 2 / ηs < K := by linarith
    rw [div_lt_iff₀ hηs] at h1
    rw [div_le_iff₀ hKpos]
    linarith
  have hKη2 : 2 * c / (K : ℝ) ^ 2 ≤ ηs / 4 := by
    have h1 : 8 * c / ηs < K := by linarith
    rw [div_lt_iff₀ hηs] at h1
    rw [div_le_iff₀ (by positivity)]
    have h2 : (K : ℝ) ≤ K ^ 2 := by nlinarith only [hK1]
    have h3 := mul_le_mul_of_nonneg_left h2 hηs.le
    linarith
  have hKε : C1 * K + C0 < ε / 2 * K ^ 2 := by
    have h1 : 2 * (C1 + C0) / ε < K := by linarith
    rw [div_lt_iff₀ hε] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hKpos
    have h3 : C0 ≤ K * C0 := le_mul_of_one_le_left hC0n hK1
    nlinarith only [h2, h3]
  -- caps and the identity block
  obtain ⟨p, hpdef⟩ : ∃ p : Fin d → ℕ, p = approxCaps (by omega) a' K := ⟨_, rfl⟩
  obtain ⟨hpsum, hplast, _, hpub⟩ :=
    approxCaps_props (by omega) a' (fun r => (hmix r).1) (fun r => (hmix r).2.1) ha'sum K hKd
  have hplb := approxCaps_ge (by omega) a' (fun r => (hmix r).1) ha'sum K
  rw [← hpdef] at hpsum hplast hpub hplb
  have hpsumR : ∑ r, (p r : ℝ) = 2 * K := by exact_mod_cast hpsum
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊(K : ℝ) ^ 2 * G0⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ (K : ℝ) ^ 2 * G0 := by rw [hNdef]; exact Nat.floor_le (by positivity)
  have hN2 : (K : ℝ) ^ 2 * G0 - 1 < N := by
    rw [hNdef]; have := Nat.lt_floor_add_one ((K : ℝ) ^ 2 * G0); linarith
  have : NeZero K := ⟨by omega⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  obtain ⟨T, hTdef⟩ : ∃ T : TensorD F (fun r : Fin d =>
      ArcIdx (fidx p K ⟨d - 1, by omega⟩) p K r ⊕ Fin N),
      T = dsum (asymD (by omega) p K (FiniteField.Extension.frob F (ringChar F) K)
        (extBasis F (ringChar F) K)) (idD F d N) := ⟨_, rfl⟩
  have hSR : K * (K + 1) + N ≤ sliceRank T := by
    rw [hTdef]; exact sliceRank_dsum_asym_ge F (ringChar F) hd p K hplast hpsum hK2 N
  have hdec : HasSliceDecompCounts (baseChange (algebraMap F (AlgebraicClosure F)) T)
      (fun r => ∑ i ∈ Finset.range (p r), (i + 1) + (if r = rs then N else 0)) := by
    rw [hTdef, baseChange_dsum]
    refine hasSliceDecompCounts_dsum (hasSliceDecompCounts_asym F (ringChar F) hd p K) ?_
    rw [baseChange_idD]
    exact hasSliceDecompCounts_idD N _ (by simp)
  refine ⟨_, fun _ => inferInstance, fun _ => inferInstance, T,
    fun r => ∑ i ∈ Finset.range (p r), (i + 1) + (if r = rs then N else 0), ?_, hdec, ?_, ?_⟩
  · exact ne_zero_of_sliceRank_pos (by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K + 1); omega)
  · -- direction
    have hκpos : 0 < 2 * c / (K : ℝ) ^ 2 := by positivity
    refine dir_of_close hv hV _ hκpos (η := ηs) (fun r => ?_) ?_ ?_
    · have hsq := sq_close (x := (p r : ℝ)) (a := a' r) (K := K) (D := d) hK1
        (hmix r).1.le (hmix r).2.1.le hd1 (hplb r) (hpub r)
      have hcore : |c * ((p r : ℝ) * (p r + 1) / K ^ 2 - a' r ^ 2) + c * (a' r ^ 2 - a r ^ 2)| ≤
          ηs / 2 + ηs / 4 := by
        have h1 := abs_add_le (c * ((p r : ℝ) * (p r + 1) / K ^ 2 - a' r ^ 2))
          (c * (a' r ^ 2 - a r ^ 2))
        rw [abs_mul, abs_mul, abs_of_pos hcpos] at h1
        have h2 := mul_le_mul_of_nonneg_left hsq hcpos.le
        have h3 := mul_le_mul_of_nonneg_left (hmix r).2.2.2.2 hcpos.le
        have h4 : c * (((d : ℝ) + 2) ^ 2 / K) = c * ((d : ℝ) + 2) ^ 2 / K := by ring
        linarith
      by_cases hr : r = rs
      · subst hr
        have hcast : ((∑ i ∈ Finset.range (p r), (i + 1) + (if r = r then N else 0) : ℕ) : ℝ) =
            (p r : ℝ) * (p r + 1) / 2 + N := by
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Nat.cast_add, sum_range_succ_cast]
        have hvrs : v r = c * a r ^ 2 + Δ := by rw [has1, hΔdef]; ring
        have hNc : |2 * c / (K : ℝ) ^ 2 * N - Δ| ≤ ηs / 4 := by
          have hupper : 2 * c / (K : ℝ) ^ 2 * N ≤ Δ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left hN1 (by positivity : (0 : ℝ) ≤ 2 * c)
            have e2 : 2 * c * ((K : ℝ) ^ 2 * G0) = Δ * K ^ 2 := by rw [hG0def]; field_simp
            linarith
          have hlower : Δ - 2 * c / (K : ℝ) ^ 2 ≤ 2 * c / (K : ℝ) ^ 2 * N := by
            have h1 := mul_le_mul_of_nonneg_left hN2.le hκpos.le
            have e2 : 2 * c / (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 * G0 - 1) = Δ - 2 * c / (K : ℝ) ^ 2 := by
              rw [hG0def]; field_simp
            linarith
          rw [abs_le]; constructor <;> linarith
        rw [hcast, hvrs]
        have e3 : 2 * c / (K : ℝ) ^ 2 * ((p r : ℝ) * (p r + 1) / 2 + N) - (c * a r ^ 2 + Δ) =
            (c * ((p r : ℝ) * (p r + 1) / K ^ 2 - a' r ^ 2) + c * (a' r ^ 2 - a r ^ 2)) +
              (2 * c / (K : ℝ) ^ 2 * N - Δ) := by field_simp; ring
        rw [e3]
        have := abs_add_le (c * ((p r : ℝ) * (p r + 1) / K ^ 2 - a' r ^ 2) + c * (a' r ^ 2 - a r ^ 2))
          (2 * c / (K : ℝ) ^ 2 * N - Δ)
        linarith
      · have hcast : ((∑ i ∈ Finset.range (p r), (i + 1) + (if r = rs then N else 0) : ℕ) : ℝ) =
            (p r : ℝ) * (p r + 1) / 2 := by
          rw [ite_eq_right_of_eq_false _ _ (eq_false hr), add_zero, sum_range_succ_cast]
        rw [hcast, ← hav r hr]
        have e3 : 2 * c / (K : ℝ) ^ 2 * ((p r : ℝ) * (p r + 1) / 2) - R ^ 2 * a r ^ 2 =
            c * ((p r : ℝ) * (p r + 1) / K ^ 2 - a' r ^ 2) + c * (a' r ^ 2 - a r ^ 2) := by
          rw [hc]; field_simp; ring
        rw [e3]
        linarith
    · rw [le_div_iff₀ (by positivity)] at hηs2; linarith
    · rw [div_lt_iff₀ hV]
      rw [le_div_iff₀ (by positivity)] at hηs1
      have hεY : 0 < ε * Y := by positivity
      linarith
  · -- ratio
    have hPhi := case2_phi p rs N a' hK1 hKdR hδ0.le hδ1 hd1 hpsumR hpub hplb ha'le
      (hmix rs).2.1.le ha's0 hN1
    rw [← hC1, ← hC0] at hPhi
    have hSRr : (K : ℝ) ^ 2 + N ≤ (sliceRank T : ℝ) := by
      have : ((K * (K + 1) + N : ℕ) : ℝ) ≤ (sliceRank T : ℝ) := by exact_mod_cast hSR
      push_cast at this; nlinarith only [this, hKpos]
    have hQ : δ * K ^ 2 + C1 * K + C0 < ε * ((K : ℝ) ^ 2 + N) := by
      have h1 := mul_le_mul_of_nonneg_right hδε (sq_nonneg (K : ℝ))
      have h2 : 0 ≤ ε * (N : ℝ) := by positivity
      nlinarith only [h1, h2, hKε]
    exact ratio_lt (PhiD_nonneg _) (by linarith) (by positivity) hQ hSRr hε

end Cases

section Main

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- **Corollary 1.3(2)** over every finite field (`main.tex` lines 129, 392–401): for `d ≥ 2`, every
`v ∈ ℝ_{≥0}^d \ {0}` and every `ε > 0`, there is a nonzero order-`d` tensor `T` over `F` admitting an
`F̄`-slice decomposition with mode counts `s` such that `max_r |s_r/‖s‖₁ - v_r/‖v‖₁| < ε` and
`SR_F(T) > (1 - ε) Φ_d(s)`. No named premises. -/
theorem cor13_part2 {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℝ) (hv : ∀ r, 0 ≤ v r)
    (hv1 : ∃ r, v r ≠ 0) (ε : ℝ) (hε : 0 < ε) : Cor13bWitness F d v ε := by
  classical
  have hV : 0 < ∑ r, v r := by
    obtain ⟨r0, hr0⟩ := hv1
    exact lt_of_lt_of_le (lt_of_le_of_ne (hv r0) (Ne.symm hr0))
      (Finset.single_le_sum (fun r _ => hv r) (Finset.mem_univ r0))
  rcases Nat.lt_or_ge d 3 with h2 | h3
  · obtain rfl : d = 2 := by omega
    exact cor13b_two F v hv hV ε hε
  have : NeZero d := ⟨by omega⟩
  obtain ⟨rs, hrs⟩ : ∃ rs, Real.sqrt (v rs) = ⨆ r, Real.sqrt (v r) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact exists_eq_ciSup_of_finite
  have hle : ∀ r, Real.sqrt (v r) ≤ Real.sqrt (v rs) := fun r => by
    rw [hrs]; exact le_ciSup (Set.finite_range fun r => Real.sqrt (v r)).bddAbove r
  set R := ∑ r ∈ Finset.univ.erase rs, Real.sqrt (v r) with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rcases hR0.lt_or_eq with hRpos | hReq
  · by_cases hc : Real.sqrt (v rs) ≤ R
    · refine cor13b_case1 F h3 v hv hV ?_ ε hε
      rw [← hrs, ← Finset.add_sum_erase _ _ (Finset.mem_univ rs), ← hRdef]
      linarith
    · push Not at hc
      exact cor13b_case2 F h3 v hv hV rs hRpos hc ε hε
  · -- `R = 0`: `v` is supported on `rs`
    have hzero : ∀ r, r ≠ rs → v r = 0 := fun r hr => by
      have h1 : Real.sqrt (v r) ≤ R :=
        Finset.single_le_sum (f := fun r => Real.sqrt (v r)) (fun _ _ => Real.sqrt_nonneg _)
          (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
      rw [← hReq] at h1
      have h2 : Real.sqrt (v r) = 0 := le_antisymm h1 (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (hv r)).mp h2
    have hvrs : 0 < v rs := by
      have hsum : ∑ r, v r = v rs := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rs),
          Finset.sum_eq_zero fun r hr => hzero r (Finset.ne_of_mem_erase hr), add_zero]
      rw [← hsum]; exact hV
    exact cor13b_single F v rs hvrs hzero ε hε

end Main

end TensorRanksII
