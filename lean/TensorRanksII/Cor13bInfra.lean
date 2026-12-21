/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.DSum

/-!
# Infrastructure for Corollary 1.3(2) (`main.tex` lines 129, 392–401)

* `hasSliceDecompCounts_asym`: the asymmetric tensor `T^{(p,q₀)}` admits an `F̄`-slice decomposition
  with `s_r = ∑_{i < M_r} (i + 1) = M_r (M_r + 1)/2` slices in mode `r` (the cover `𝒮`, line 371).
* `sliceRank_dsum_asym_ge`: `SR_{F_q}(T^{(p,q₀)} ⊕ I_N) ≥ L₀(L₀ + 1) + N` (line 397), by additivity of
  analytic rank over a large coprime extension and Lovett's inequality.
* `sliceRank_idD_two_ge`: `SR_F(I_N) ≥ N` for `d = 2`.
* `PhiD_le`: `Φ_d(s) ≤ A²/2 + B²/2` whenever `∑_r √s_r ≤ A` and `2√s_r - ∑_{r'} √s_{r'} ≤ B` for all
  `r`.
* `dir_close`: closeness of normalized directions.
* `approxCaps_ge`: the lower bound `p_r ≥ N a_r - 1` for the integer approximation.
-/

open scoped BigOperators

namespace TensorRanksII

section AsymCounts

variable (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The asymmetric tensor (over `F_q`, `K = F_{q^{L0}}`, `σ` = Frobenius) admits an `F̄`-slice
decomposition with `∑_{i < M_r} (i + 1)` slices in mode `r` (`main.tex` line 371). -/
theorem hasSliceDecompCounts_asym {d : ℕ} (hd : 3 ≤ d) (M : Fin d → ℕ) (L0 : ℕ) [NeZero L0] :
    HasSliceDecompCounts (baseChange (algebraMap F (AlgebraicClosure F))
      (asymD (by omega) M L0 (FiniteField.Extension.frob F p L0) (extBasis F p L0)))
      (fun r => ∑ i ∈ Finset.range (M r), (i + 1)) := by
  have : NeZero d := ⟨by omega⟩
  have hσ : ∀ g : FiniteField.Extension F p L0 ≃ₐ[F] FiniteField.Extension F p L0,
      ∃ m : Fin L0, g = FiniteField.Extension.frob F p L0 ^ m.val := fun g => by
    obtain ⟨i, hi, hgi⟩ := FiniteField.Extension.exists_frob_pow_eq F p L0 g
    exact ⟨⟨i, hi⟩, hgi.symm⟩
  obtain ⟨G, hG, hdec⟩ := arcTensor_baseChange_decomp (fidx M L0 ⟨d - 1, by omega⟩) M
    (FiniteField.finrank_extension F p L0) (FiniteField.Extension.frob F p L0) hσ
    (IsAlgClosed.lift : FiniteField.Extension F p L0 →ₐ[F] AlgebraicClosure F) (extBasis F p L0)
    (le_sum_fidx _ _ _) (fidx_le _ _ _)
  have h := hasSliceDecompCounts_of_finset (fun r => arcCoverIdx M r) _ G hG _ hdec
  have hc : (fun r => (arcCoverIdx M r).card) = fun r => ∑ i ∈ Finset.range (M r), (i + 1) :=
    funext fun r => card_arcCoverIdx M r
  rw [hc] at h
  exact h

end AsymCounts

section SRBounds

variable (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- `SR_{F_q}(T^{(p,q₀)} ⊕ I_N) ≥ L₀(L₀ + 1) + N` (`main.tex` line 397). -/
theorem sliceRank_dsum_asym_ge {d : ℕ} (hd : 3 ≤ d) (M : Fin d → ℕ) (L0 : ℕ)
    (hMrl : M ⟨d - 1, by omega⟩ + 1 ≤ L0) (hMsum : ∑ r, M r = 2 * L0) (hL0 : 2 ≤ L0) [NeZero L0]
    (N : ℕ) :
    L0 * (L0 + 1) + N ≤ sliceRank (dsum
      (asymD (by omega) M L0 (FiniteField.Extension.frob F p L0) (extBasis F p L0)) (idD F d N)) := by
  classical
  set T := dsum (asymD (by omega) M L0 (FiniteField.Extension.frob F p L0) (extBasis F p L0))
    (idD F d N) with hT
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by exact_mod_cast hq2)
  set Cerr := Real.log (Casym (by omega) M L0 : ℝ) + N * Real.log ((d : ℝ) - 1) with hCerr
  obtain ⟨t, ht⟩ := exists_nat_gt (Cerr / Real.log (Fintype.card F : ℝ))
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
  obtain ⟨τ, bL, hbc⟩ := asymExt_baseChange F p (by omega) M L0 hL0 (L0 * t + 1) hcop
    (FiniteField.Extension.frob F p L0) (extBasis F p L0)
  have hcardE : Fintype.card E = Fintype.card F ^ (L0 * t + 1) := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hcardL : Fintype.card L = Fintype.card E ^ L0 := by
    rw [Fintype.card_eq_nat_card (α := L), FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hTE : baseChange (algebraMap F E) T = dsum (asymD (by omega) M L0 τ bL) (idD E d N) := by
    rw [hT, baseChange_dsum, hbc, baseChange_idD]
  have hAR1 := asym_AR_ge (E := E) (L := L) hd M L0 hMrl hMsum τ bL hcardL
  have hAR2 := analyticRank_idD_ge (E := E) (by omega : 2 ≤ d) N (⟨d - 1, by omega⟩ : Fin d)
  have hARsum := analyticRank_dsum (by omega : 2 ≤ d) (⟨d - 1, by omega⟩ : Fin d)
    (asymD (by omega) M L0 τ bL) (idD E d N)
  have : NeZero d := ⟨by omega⟩
  have hSRbc : sliceRank (baseChange (algebraMap F E) T) ≤ sliceRank T := sliceRank_baseChange_le _ _
  have hLov := analyticRank_le_sliceRank (by omega : 2 ≤ d) ⟨d - 1, by omega⟩
    (baseChange (algebraMap F E) T)
  rw [hTE] at hLov hSRbc
  rw [hARsum] at hLov
  have hlogE : Real.log (Fintype.card E : ℝ) =
      ((L0 * t + 1 : ℕ) : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [hcardE, Nat.cast_pow, Real.log_pow]
  have hmpos : (0 : ℝ) < ((L0 * t + 1 : ℕ) : ℝ) := by positivity
  have hlogE_pos : 0 < Real.log (Fintype.card E : ℝ) := by rw [hlogE]; positivity
  have htm : (t : ℝ) ≤ ((L0 * t + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ_of_le (Nat.le_mul_of_pos_left t (by omega))
  have herr : Cerr / Real.log (Fintype.card E : ℝ) < 1 := by
    rw [div_lt_one hlogE_pos, hlogE]
    have := (div_lt_iff₀ hlogq).mp (lt_of_lt_of_le ht htm)
    linarith
  have hsplit : Cerr / Real.log (Fintype.card E : ℝ) =
      Real.log (Casym (by omega) M L0 : ℝ) / Real.log (Fintype.card E : ℝ) +
        N * Real.log ((d : ℝ) - 1) / Real.log (Fintype.card E : ℝ) := by
    rw [hCerr, add_div]
  have hbc_r : (sliceRank (dsum (asymD (by omega) M L0 τ bL) (idD E d N)) : ℝ) ≤
      (sliceRank T : ℝ) := by exact_mod_cast hSRbc
  have hlt : ((L0 * (L0 + 1) : ℕ) : ℝ) + N < (sliceRank T : ℝ) + 1 := by
    linarith
  have hlt' : L0 * (L0 + 1) + N < sliceRank T + 1 := by exact_mod_cast hlt
  omega

/-- `SR_F(I_N) ≥ N` for `d = 2`, via `AR_F(I_N) ≥ N` (`analyticRank_idD_ge` with `log(2 - 1) = 0`). -/
theorem sliceRank_idD_two_ge [DecidableEq F] (N : ℕ) : N ≤ sliceRank (idD F 2 N) := by
  have h1 := analyticRank_idD_ge (E := F) (le_refl 2) N (0 : Fin 2)
  have h2 := analyticRank_le_sliceRank (le_refl 2) (0 : Fin 2) (idD F 2 N)
  have h3 : Real.log ((2 : ℕ) - 1 : ℝ) = 0 := by norm_num
  push_cast at h1
  rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.log_one, mul_zero, zero_div, sub_zero] at h1
  exact_mod_cast h1.trans h2

end SRBounds

section PhiBound

variable {d : ℕ}

/-- **Upper bound for `Φ_d`**: if `∑_r √s_r ≤ A` and `2√s_r - ∑_{r'} √s_{r'} ≤ B` for every `r`, then
`Φ_d(s) ≤ A²/2 + B²/2`. -/
theorem PhiD_le [NeZero d] {s : Fin d → ℝ} {A B : ℝ} (hA : ∑ r, Real.sqrt (s r) ≤ A)
    (hB : ∀ r, 2 * Real.sqrt (s r) - ∑ r', Real.sqrt (s r') ≤ B) :
    PhiD s ≤ A ^ 2 / 2 + B ^ 2 / 2 := by
  classical
  set t : Fin d → ℝ := fun r => Real.sqrt (s r) with ht
  set T := ∑ r, t r with hT
  set m := ⨆ r, t r with hm
  obtain ⟨rs, hrs⟩ : ∃ rs, t rs = m := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
    exact exists_eq_ciSup_of_finite
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun r _ => Real.sqrt_nonneg _
  have hTA : T ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hT0 hA 2
  unfold PhiD
  show (if m ≤ T - m then T ^ 2 / 2 else m ^ 2 + (T - m) ^ 2) ≤ A ^ 2 / 2 + B ^ 2 / 2
  split_ifs with hcase
  · nlinarith [sq_nonneg B]
  · push Not at hcase
    have h1 : m ^ 2 + (T - m) ^ 2 = T ^ 2 / 2 + (2 * m - T) ^ 2 / 2 := by ring
    have h2 : 2 * m - T ≤ B := by rw [← hrs]; exact hB rs
    have h3 : 0 ≤ 2 * m - T := by linarith
    have h4 : (2 * m - T) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h3 h2 2
    rw [h1]
    linarith

end PhiBound

section Direction

variable {d : ℕ}

/-- **Closeness of directions**: if `|x_r - y_r| ≤ η` for all `r`, `y ≥ 0`, `Y = ∑ y > 0` and
`d η ≤ Y/2`, then `|x_r/∑x - y_r/Y| ≤ 2(d + 1)η/Y` and `∑ x > 0`. -/
theorem dir_close {x y : Fin d → ℝ} {η : ℝ} (hy : ∀ r, 0 ≤ y r) (hY : 0 < ∑ r, y r)
    (hxy : ∀ r, |x r - y r| ≤ η) (hη : (d : ℝ) * η ≤ (∑ r, y r) / 2) :
    0 < ∑ r, x r ∧
      ∀ r, |x r / ∑ r', x r' - y r / ∑ r', y r'| ≤ 2 * (d + 1) * η / ∑ r', y r' := by
  set X := ∑ r, x r with hX
  set Y := ∑ r, y r with hYdef
  have hXY : |X - Y| ≤ d * η := by
    rw [hX, hYdef, ← Finset.sum_sub_distrib]
    calc |∑ r, (x r - y r)| ≤ ∑ r, |x r - y r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin d, η := Finset.sum_le_sum fun r _ => hxy r
      _ = d * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hXpos : Y / 2 ≤ X := by
    have := (abs_le.mp hXY).1
    linarith
  have hX0 : 0 < X := by linarith
  refine ⟨hX0, fun r => ?_⟩
  have hyr : y r ≤ Y := Finset.single_le_sum (fun r _ => hy r) (Finset.mem_univ r)
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) (hxy r)
  have key : x r / X - y r / Y = ((x r - y r) * Y + y r * (Y - X)) / (X * Y) := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (mul_pos hX0 hY), div_le_div_iff₀ (mul_pos hX0 hY) hY]
  have h1 : |(x r - y r) * Y + y r * (Y - X)| ≤ η * Y + Y * (d * η) := by
    calc |(x r - y r) * Y + y r * (Y - X)| ≤ |(x r - y r) * Y| + |y r * (Y - X)| := abs_add_le _ _
      _ = |x r - y r| * Y + y r * |Y - X| := by
          rw [abs_mul, abs_mul, abs_of_pos hY, abs_of_nonneg (hy r)]
      _ ≤ η * Y + Y * (d * η) := by
          have h2 : |Y - X| ≤ d * η := by rw [abs_sub_comm]; exact hXY
          have h3 := mul_le_mul_of_nonneg_right (hxy r) hY.le
          have h4 : y r * |Y - X| ≤ Y * (d * η) :=
            mul_le_mul hyr h2 (abs_nonneg _) hY.le
          linarith
  have h5 : (η * Y + Y * (d * η)) * Y ≤ 2 * (d + 1) * η * (X * Y) := by
    have h6 : η * (d + 1) * Y * Y ≤ 2 * (d + 1) * η * X * Y := by
      have : 0 ≤ η * (d + 1) * Y := by positivity
      nlinarith
    nlinarith
  calc |(x r - y r) * Y + y r * (Y - X)| * Y ≤ (η * Y + Y * (d * η)) * Y :=
        mul_le_mul_of_nonneg_right h1 hY.le
    _ ≤ 2 * (d + 1) * η * (X * Y) := h5

end Direction

section ApproxLower

/-- The lower bound `p_r ≥ N a_r - 1` for `approxCaps`. -/
lemma approxCaps_ge {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) (ha0 : ∀ r, 0 < a r)
    (hsum : ∑ r, a r = 2) (N : ℕ) (r : Fin d) :
    (N : ℝ) * a r - 1 ≤ (approxCaps hd a N r : ℝ) := by
  set rl : Fin d := ⟨d - 1, by omega⟩ with hrl
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_cases hr : r = rl
  · set S' := ∑ s ∈ Finset.univ.erase rl, ⌊(N : ℝ) * a s⌋₊ with hS'
    have hfl_le : ∀ s, (⌊(N : ℝ) * a s⌋₊ : ℝ) ≤ (N : ℝ) * a s :=
      fun s => Nat.floor_le (mul_nonneg hNnn (ha0 s).le)
    have hsumErase : ∑ s ∈ Finset.univ.erase rl, a s = 2 - a rl := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ rl), hsum]
    have hS'le : (S' : ℝ) ≤ (N : ℝ) * (2 - a rl) := by
      rw [hS', Nat.cast_sum, ← hsumErase, Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hfl_le s
    have hS'leN : S' ≤ 2 * N := by
      have h1 : (S' : ℝ) ≤ 2 * N := by nlinarith [ha0 rl]
      exact_mod_cast h1
    have hp : approxCaps hd a N rl = 2 * N - S' := ite_eq_left_of_eq_true _ _ (eq_true rfl)
    rw [hr, hp, Nat.cast_sub hS'leN, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · have hp : approxCaps hd a N r = ⌊(N : ℝ) * a r⌋₊ := ite_eq_right_of_eq_false _ _ (eq_false hr)
    rw [hp]
    have := Nat.lt_floor_add_one ((N : ℝ) * a r)
    linarith

end ApproxLower

end TensorRanksII
