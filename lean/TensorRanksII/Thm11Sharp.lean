/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.ArcCover
import TensorRanksII.Asym

/-!
# Theorem 1.1(2): `C(α)` is best possible over every finite field (`main.tex` lines 109–112, 357–387)

For a finite field `F = F_q`, `d ≥ 1` and `α ∈ ℝ_{>0}^d`,
`sup_{T ≠ 0} SR_F(T) / rk^α_{G,F}(T) = C(α)`, stated as its two defining properties (`thm11_part2`).

* If `C(α) = max_r 1/α_r` (`S_α ≤ 2 M_α`, which includes `d ≤ 2`): the rank-one tensor
  `e_1 ⊗ ⋯ ⊗ e_1` has `SR = 1` and `rk^α_G ≤ min_r α_r` (`rkG_rankOne_le`), so it attains `C(α)`
  (`main.tex` line 357).
* If `2 M_α < S_α` (so `d ≥ 3` and `C(α) = S_α/2`): with `a_r = 2/(α_r S_α) ∈ (0, 1)`, `∑_r a_r = 2`,
  choose `N` large and integers `p_r ≈ N a_r` with `∑_r p_r = 2N` (`approxCaps`); the asymmetric tensor
  `T = T^{(p,N)}` (here `n = 1`, `q₀ = N`) has `SR_{F_q}(T) = N(N + 1)` (`asym_sliceRank_exact`, no
  premises) and `rk^α_{G,F}(T) ≤ ∑_r α_r p_r(p_r + 1)/2` (`rkG_arcTensor_le`), whence
  `SR/rk^α_G → S_α/2` (`main.tex` lines 359–387). (For large `ε` some `p_r` with `r ≠ d - 1` may be `0`,
  outside the paper's range `1 ≤ p_r`; the cited results hold for such caps as well, and the witness
  only needs to exist.)

Premises: the interface `DerksenGStableRankD` over `F` and `F̄` (inhabited and unique, see
`DerksenGStableRankD.lp`), the named premise `H_Derksen_BaseChangeD`, and, through Theorem 1.1(1)
(used for the upper bound and for `rk^α_G(T) > 0`), the named premise `H_WW16_jointMix`.
-/

open scoped BigOperators

namespace TensorRanksII

section Arith

lemma sum_range_succ_mul_two (m : ℕ) : (∑ i ∈ Finset.range m, (i + 1)) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-- The final estimate: if `S U ≤ 2 N² + c N`, `S c < 4 ε N`, `0 < U` and `N² ≤ X`, then
`X / U > S/2 - ε`. -/
lemma ratio_final {S ε c N U X : ℝ} (hS : 0 < S) (hε : 0 < ε) (hN0 : 0 < N) (hc0 : 0 ≤ c)
    (hU : S * U ≤ 2 * N ^ 2 + c * N) (hcN : S * c < 4 * ε * N) (hUpos : 0 < U) (hX : N ^ 2 ≤ X) :
    S / 2 - ε < X / U := by
  rw [lt_div_iff₀ hUpos]
  have hN2 : 0 < N ^ 2 := by positivity
  by_cases hc : S / 2 - ε ≤ 0
  · linarith [mul_le_mul_of_nonneg_right hc hUpos.le]
  · push Not at hc
    have h1 : (S / 2 - ε) * (S * U) ≤ (S / 2 - ε) * (2 * N ^ 2 + c * N) :=
      mul_le_mul_of_nonneg_left hU hc.le
    have h3 : S / 2 * (c * N) < 2 * ε * N ^ 2 := by
      have := mul_lt_mul_of_pos_right hcN hN0
      nlinarith
    have h4 : 0 ≤ ε * (c * N) := mul_nonneg hε.le (mul_nonneg hc0 hN0.le)
    have h2 : (S / 2 - ε) * (2 * N ^ 2 + c * N) < S * N ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left hX hS.le
    have h5 : (S / 2 - ε) * U * S < X * S := by nlinarith
    exact lt_of_mul_lt_mul_right h5 hS.le

end Arith

section RankOne

variable {F : Type*} [Field F] [PerfectField F] {d : ℕ}

/-- The rank-one tensor `e_1 ⊗ ⋯ ⊗ e_1`. -/
def rankOneD (F : Type*) [Field F] (d : ℕ) : TensorD F (fun _ : Fin d => Fin 1) := fun _ => 1

omit [PerfectField F] in
lemma rankOneD_ne_zero : rankOneD F d ≠ 0 := fun h => one_ne_zero (congrFun h (fun _ => 0))

/-- `rk^α_{G,F}(e_1 ⊗ ⋯ ⊗ e_1) ≤ α_{r₁}` for every mode `r₁` (`main.tex` line 357; Derksen proves
equality with `min_r α_r`, [Der22, Corollary 3.3]). -/
theorem rkG_rankOne_le (DF : DerksenGStableRankD F d) {α : Fin d → ℝ} (hα : ∀ r, 0 < α r)
    (r1 : Fin d) : DF.rkG α (rankOneD F d) ≤ α r1 := by
  classical
  have hw : IsFracCoverD (suppD (glActD (fun _ => 1) (rankOneD F d)))
      (fun r (_ : Fin 1) => if r = r1 then (1 : ℝ) else 0) := by
    refine ⟨fun r j => by dsimp only; split_ifs <;> norm_num, fun i _ => ?_⟩
    simp
  have h := DF.rkG_le_lp α (rankOneD F d) (fun _ => 1) _ hα (fun _ => isUnit_one) hw
  refine h.trans (le_of_eq ?_)
  unfold lpObjD
  simp

end RankOne

section Approx

/-- Integer approximation `p_r ≈ N a_r` with `∑_r p_r = 2N`: `p_r = ⌊N a_r⌋` for `r ≠ d - 1` and
`p_{d-1} = 2N - ∑_{r ≠ d-1} ⌊N a_r⌋`. -/
noncomputable def approxCaps {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) (N : ℕ) : Fin d → ℕ :=
  fun r => if r = ⟨d - 1, by omega⟩ then
    2 * N - ∑ s ∈ Finset.univ.erase ⟨d - 1, by omega⟩, ⌊(N : ℝ) * a s⌋₊
  else ⌊(N : ℝ) * a r⌋₊

lemma approxCaps_props {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) (ha0 : ∀ r, 0 < a r)
    (ha1 : ∀ r, a r < 1) (hsum : ∑ r, a r = 2) (N : ℕ)
    (hN : (d : ℝ) ≤ (N : ℝ) * (1 - a ⟨d - 1, by omega⟩)) :
    ∑ r, approxCaps hd a N r = 2 * N ∧
    approxCaps hd a N ⟨d - 1, by omega⟩ + 1 ≤ N ∧
    (∀ r, approxCaps hd a N r ≤ N) ∧
    (∀ r, (approxCaps hd a N r : ℝ) ≤ (N : ℝ) * a r + d) := by
  set rl : Fin d := ⟨d - 1, by omega⟩ with hrl
  set S' := ∑ s ∈ Finset.univ.erase rl, ⌊(N : ℝ) * a s⌋₊ with hS'
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hfl_le : ∀ s, (⌊(N : ℝ) * a s⌋₊ : ℝ) ≤ (N : ℝ) * a s :=
    fun s => Nat.floor_le (mul_nonneg hNnn (ha0 s).le)
  have hfl_gt : ∀ s, (N : ℝ) * a s - 1 < (⌊(N : ℝ) * a s⌋₊ : ℝ) :=
    fun s => by have := Nat.lt_floor_add_one ((N : ℝ) * a s); linarith
  have hsumErase : ∑ s ∈ Finset.univ.erase rl, a s = 2 - a rl := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ rl), hsum]
  have hS'le : (S' : ℝ) ≤ (N : ℝ) * (2 - a rl) := by
    rw [hS', Nat.cast_sum, ← hsumErase, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => hfl_le s
  have hcardE : ((Finset.univ.erase rl).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ rl), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hd, Nat.cast_one]
  have hS'gt : (N : ℝ) * (2 - a rl) - ((d : ℝ) - 1) ≤ (S' : ℝ) := by
    have h1 : ∑ s ∈ Finset.univ.erase rl, ((N : ℝ) * a s - 1) ≤
        ∑ s ∈ Finset.univ.erase rl, (⌊(N : ℝ) * a s⌋₊ : ℝ) :=
      Finset.sum_le_sum fun s _ => (hfl_gt s).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumErase, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcardE] at h1
    rw [hS', Nat.cast_sum]
    linarith
  have hS'leN : S' ≤ 2 * N := by
    have h1 : (S' : ℝ) ≤ 2 * N := by nlinarith [ha0 rl]
    exact_mod_cast h1
  have hp_rl : approxCaps hd a N rl = 2 * N - S' := ite_eq_left_of_eq_true _ _ (eq_true rfl)
  have hp_ne : ∀ r, r ≠ rl → approxCaps hd a N r = ⌊(N : ℝ) * a r⌋₊ :=
    fun r hr => ite_eq_right_of_eq_false _ _ (eq_false hr)
  have hp_rl_real : (approxCaps hd a N rl : ℝ) = 2 * N - S' := by
    rw [hp_rl, Nat.cast_sub hS'leN, Nat.cast_mul, Nat.cast_ofNat]
  have hp_rl_lt : (approxCaps hd a N rl : ℝ) < (N : ℝ) * a rl + d - 1 + 1 := by
    rw [hp_rl_real]
    linarith
  have hlast : approxCaps hd a N rl + 1 ≤ N := by
    have h1 : (approxCaps hd a N rl : ℝ) + 1 < (N : ℝ) + 1 := by nlinarith
    have h2 : approxCaps hd a N rl + 1 < N + 1 := by exact_mod_cast h1
    omega
  refine ⟨?_, hlast, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rl), hp_rl,
      Finset.sum_congr rfl fun s hs => hp_ne s (Finset.ne_of_mem_erase hs), ← hS']
    omega
  · intro r
    by_cases hr : r = rl
    · rw [hr]; omega
    · rw [hp_ne r hr]
      have h1 : (⌊(N : ℝ) * a r⌋₊ : ℝ) ≤ N := by
        have := hfl_le r
        have := ha1 r
        nlinarith
      exact_mod_cast h1
  · intro r
    by_cases hr : r = rl
    · rw [hr]
      have := hp_rl_lt
      linarith
    · rw [hp_ne r hr]
      have := hfl_le r
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith

end Approx

section Sharp

variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

/-- `rk^α_{G,F}(T) > 0` for every nonzero `T`, from Theorem 1.1(1). -/
lemma rkG_pos [NeZero d] (DF : DerksenGStableRankD F d) (hWW : H_WW16_jointMix d)
    {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) {J : Fin d → Type} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] (T : TensorD F J) (hT : T ≠ 0) : 0 < DF.rkG α T := by
  have h := thm11_part1 DF hWW hα T
  have hSR : (1 : ℝ) ≤ (sliceRank T : ℝ) := by exact_mod_cast sliceRank_pos hT
  have hC := Calpha_pos hα
  by_contra hle
  push Not at hle
  nlinarith [mul_le_mul_of_nonneg_left hle hC.le]

/-- **Theorem 1.1(2)** over every finite field (`main.tex` lines 109–112, 357–387):
`sup_{T ≠ 0} SR_F(T) / rk^α_{G,F}(T) = C(α)`, stated as its two defining properties. Assumes
Derksen's linear-programming characterization over `F` and `F̄` (`DerksenGStableRankD`), his
base-change invariance (`H_Derksen_BaseChangeD`), and joint mixability (`H_WW16_jointMix`, through
Theorem 1.1(1)). -/
theorem thm11_part2 [NeZero d] (DF : DerksenGStableRankD F d)
    (Dbar : DerksenGStableRankD (AlgebraicClosure F) d) (hBC : H_Derksen_BaseChangeD DF Dbar)
    (hWW : H_WW16_jointMix d) {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) :
    (∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J),
      T ≠ 0 → (sliceRank T : ℝ) / DF.rkG α T ≤ Calpha α) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (J : Fin d → Type) (_ : ∀ r, Fintype (J r))
      (_ : ∀ r, DecidableEq (J r)) (T : TensorD F J), T ≠ 0 ∧
        Calpha α - ε < (sliceRank T : ℝ) / DF.rkG α T) := by
  classical
  refine ⟨fun T hT => ?_, fun ε hε => ?_⟩
  · -- upper bound: Theorem 1.1(1)
    have hpos := rkG_pos DF hWW hα T hT
    rw [div_le_iff₀ hpos]
    exact thm11_part1 DF hWW hα T
  have hS := Salpha_pos hα
  rcases le_or_gt (Salpha α) (2 * Malpha α) with hcase | hcase
  · -- `C(α) = M_α`: the rank-one tensor attains `C(α)`
    obtain ⟨r1, hr1⟩ := exists_Malpha_eq α
    have hCeq : Calpha α = Malpha α := max_eq_left (by linarith)
    have hpos := rkG_pos DF hWW hα (rankOneD F d) rankOneD_ne_zero
    have hle := rkG_rankOne_le DF hα r1
    have hSR : (1 : ℝ) ≤ (sliceRank (rankOneD F d) : ℝ) := by
      exact_mod_cast sliceRank_pos (rankOneD_ne_zero (F := F))
    refine ⟨fun _ => Fin 1, fun _ => inferInstance, fun _ => inferInstance, rankOneD F d,
      rankOneD_ne_zero, ?_⟩
    rw [hCeq, ← hr1]
    have h1 : (α r1)⁻¹ ≤ (sliceRank (rankOneD F d) : ℝ) / DF.rkG α (rankOneD F d) := by
      rw [le_div_iff₀ hpos, inv_mul_le_iff₀ (hα r1)]
      nlinarith
    linarith
  -- `2 M_α < S_α`: the asymmetric family
  have hd3 : 3 ≤ d := by
    by_contra hd
    push Not at hd
    have h1 : Salpha α ≤ (d : ℝ) * Malpha α := by
      unfold Salpha
      calc ∑ r, (α r)⁻¹ ≤ ∑ _r : Fin d, Malpha α :=
            Finset.sum_le_sum fun r _ => inv_le_Malpha α r
        _ = (d : ℝ) * Malpha α := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM : 0 ≤ Malpha α := le_trans (inv_pos.mpr (hα 0)).le (inv_le_Malpha α 0)
    have h2 : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
    nlinarith [mul_le_mul_of_nonneg_right h2 hM]
  have hCeq : Calpha α = Salpha α / 2 := max_eq_right (by linarith)
  set S := Salpha α with hSdef
  set a : Fin d → ℝ := fun r => 2 / (α r * S) with ha_def
  have ha0 : ∀ r, 0 < a r := fun r => div_pos two_pos (mul_pos (hα r) hS)
  have ha1 : ∀ r, a r < 1 := fun r => by
    have h1 : 2 * (α r)⁻¹ < S := by linarith [inv_le_Malpha α r]
    show 2 / (α r * S) < 1
    rw [div_lt_one (mul_pos (hα r) hS)]
    have h2 : α r * (2 * (α r)⁻¹) = 2 := by
      rw [mul_left_comm, mul_inv_cancel₀ (hα r).ne', mul_one]
    nlinarith [mul_lt_mul_of_pos_left h1 (hα r)]
  have hαa : ∀ r, α r * a r = 2 / S := fun r => by
    show α r * (2 / (α r * S)) = 2 / S
    field_simp [(hα r).ne', hS.ne']
  have hasum : ∑ r, a r = 2 := by
    have : ∀ r, a r = 2 / S * (α r)⁻¹ := fun r => by
      show 2 / (α r * S) = 2 / S * (α r)⁻¹
      field_simp [(hα r).ne', hS.ne']
    rw [Finset.sum_congr rfl fun r _ => this r, ← Finset.mul_sum]
    show 2 / S * S = 2
    field_simp
  have hApos : 0 < ∑ r, α r := Finset.sum_pos (fun r _ => hα r) Finset.univ_nonempty
  set c : ℝ := (d : ℝ) * (2 * d + 1) * 2 + S * ((d : ℝ) * (d + 1) * ∑ r, α r) with hc
  have hc0 : 0 ≤ c := by positivity
  set rl : Fin d := ⟨d - 1, by omega⟩ with hrl
  -- choose `N`
  obtain ⟨N, hN⟩ := exists_nat_gt (2 + (d : ℝ) / (1 - a rl) + S * c / (4 * ε))
  have h1a : 0 < 1 - a rl := by linarith [ha1 rl]
  have hdpos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNd : (d : ℝ) ≤ (N : ℝ) * (1 - a rl) := by
    have h1 : (d : ℝ) / (1 - a rl) < N := by
      have : 0 ≤ S * c / (4 * ε) := by positivity
      linarith
    have := (div_lt_iff₀ h1a).mp h1
    linarith
  have hN2 : 2 ≤ N := by
    have h1 : (2 : ℝ) < N := by
      have : 0 ≤ (d : ℝ) / (1 - a rl) := div_nonneg hdpos h1a.le
      have : 0 ≤ S * c / (4 * ε) := by positivity
      linarith
    exact_mod_cast h1.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcN : S * c < 4 * ε * N := by
    have h1 : S * c / (4 * ε) < N := by
      have : 0 ≤ (d : ℝ) / (1 - a rl) := div_nonneg hdpos h1a.le
      linarith
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).mp h1
    linarith
  obtain ⟨hpsum, hplast, hpcap, hpbound⟩ :=
    approxCaps_props (by omega) a ha0 ha1 hasum N hNd
  set pc := approxCaps (by omega) a N with hpc
  have : NeZero N := ⟨by omega⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let K := FiniteField.Extension F (ringChar F) N
  let σ : K ≃ₐ[F] K := FiniteField.Extension.frob F (ringChar F) N
  let bK := extBasis F (ringChar F) N
  let T := asymD (by omega) pc N σ bK
  have hSR : sliceRank T = N * (N + 1) :=
    asym_sliceRank_exact F (ringChar F) hd3 pc N hplast hpsum hN2 σ bK
  have hT : T ≠ 0 := by
    apply ne_zero_of_sliceRank_pos
    rw [hSR]
    exact Nat.mul_pos (by omega) (by omega)
  have hσgen : ∀ g : K ≃ₐ[F] K, ∃ m : Fin N, g = σ ^ m.val := fun g => by
    obtain ⟨i, hi, hgi⟩ := FiniteField.Extension.exists_frob_pow_eq F (ringChar F) N g
    exact ⟨⟨i, hi⟩, hgi.symm⟩
  have hrk : DF.rkG α T ≤ ∑ r, α r * ((∑ i ∈ Finset.range (pc r), (i + 1) : ℕ) : ℝ) :=
    rkG_arcTensor_le (fidx pc N rl) pc DF Dbar hBC (FiniteField.finrank_extension F (ringChar F) N)
      σ hσgen bK (le_sum_fidx _ _ _) (fidx_le _ _ _) hpcap hα
  have hpos := rkG_pos DF hWW hα T hT
  -- `S · U ≤ 2 N² + c N`
  set U := ∑ r, α r * ((∑ i ∈ Finset.range (pc r), (i + 1) : ℕ) : ℝ) with hU
  have hgauss : ∀ r, ((∑ i ∈ Finset.range (pc r), (i + 1) : ℕ) : ℝ) =
      (pc r : ℝ) * ((pc r : ℝ) + 1) / 2 := fun r => by
    have h := sum_range_succ_mul_two (pc r)
    have h' : ((∑ i ∈ Finset.range (pc r), (i + 1) : ℕ) : ℝ) * 2 = (pc r : ℝ) * ((pc r : ℝ) + 1) := by
      exact_mod_cast h
    linarith
  have hterm : ∀ r, α r * ((∑ i ∈ Finset.range (pc r), (i + 1) : ℕ) : ℝ) ≤
      (2 * (N : ℝ) ^ 2 / S * a r + (2 * d + 1) * N * (2 / S) + (d : ℝ) * (d + 1) * α r) / 2 := by
    intro r
    rw [hgauss r]
    have hx0 : (0 : ℝ) ≤ pc r := Nat.cast_nonneg _
    have hxb := hpbound r
    have hy0 : 0 ≤ (N : ℝ) * a r + d := add_nonneg (mul_nonneg hNpos.le (ha0 r).le) hdpos
    have hmono : (pc r : ℝ) * ((pc r : ℝ) + 1) ≤ ((N : ℝ) * a r + d) * ((N : ℝ) * a r + d + 1) :=
      mul_le_mul hxb (by linarith) (by linarith) hy0
    have hid : α r * (((N : ℝ) * a r + d) * ((N : ℝ) * a r + d + 1)) =
        (N : ℝ) ^ 2 * (α r * a r) * a r + (2 * d + 1) * N * (α r * a r) + (d : ℝ) * (d + 1) * α r := by
      ring
    rw [hαa r] at hid
    have h2 : α r * ((pc r : ℝ) * ((pc r : ℝ) + 1) / 2) ≤
        α r * (((N : ℝ) * a r + d) * ((N : ℝ) * a r + d + 1)) / 2 := by
      have := mul_le_mul_of_nonneg_left hmono (hα r).le
      linarith
    rw [hid] at h2
    have h3 : (N : ℝ) ^ 2 * (2 / S) * a r = 2 * (N : ℝ) ^ 2 / S * a r := by ring
    linarith
  have hUle : U ≤ (2 * (N : ℝ) ^ 2 / S * 2 + d * ((2 * d + 1) * N * (2 / S)) +
      (d : ℝ) * (d + 1) * ∑ r, α r) / 2 := by
    calc U ≤ ∑ r, (2 * (N : ℝ) ^ 2 / S * a r + (2 * d + 1) * N * (2 / S) +
          (d : ℝ) * (d + 1) * α r) / 2 := Finset.sum_le_sum fun r _ => hterm r
      _ = _ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            hasum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
  have hSU : S * U ≤ 2 * (N : ℝ) ^ 2 + c * N := by
    have h1 := mul_le_mul_of_nonneg_left hUle hS.le
    have h2 : S * ((2 * (N : ℝ) ^ 2 / S * 2 + d * ((2 * d + 1) * N * (2 / S)) +
        (d : ℝ) * (d + 1) * ∑ r, α r) / 2) =
        2 * (N : ℝ) ^ 2 + (d : ℝ) * (2 * d + 1) * N + S * ((d : ℝ) * (d + 1) * ∑ r, α r) / 2 := by
      field_simp
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have e1 : 0 ≤ (d : ℝ) * (2 * d + 1) * N := by positivity
    have e2 : 0 ≤ S * ((d : ℝ) * (d + 1) * ∑ r, α r) := by positivity
    have e3 := mul_le_mul_of_nonneg_left hN1 e2
    have h3 : (d : ℝ) * (2 * d + 1) * N + S * ((d : ℝ) * (d + 1) * ∑ r, α r) / 2 ≤ c * N := by
      rw [hc]
      nlinarith
    linarith
  have hUpos : 0 < U := lt_of_lt_of_le hpos hrk
  have hratio : S / 2 - ε < ((N * (N + 1) : ℕ) : ℝ) / U := by
    refine ratio_final hS hε hNpos hc0 hSU hcN hUpos ?_
    push_cast
    nlinarith
  refine ⟨_, fun _ => inferInstance, fun _ => inferInstance, T, hT, ?_⟩
  rw [hCeq]
  calc S / 2 - ε < ((N * (N + 1) : ℕ) : ℝ) / U := hratio
    _ ≤ ((N * (N + 1) : ℕ) : ℝ) / DF.rkG α T :=
        div_le_div_of_nonneg_left (by positivity) hpos hrk
    _ = (sliceRank T : ℝ) / DF.rkG α T := by rw [hSR]

end Sharp

end TensorRanksII
