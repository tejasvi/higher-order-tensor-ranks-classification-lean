/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.ArcCount

/-!
# The order-`d` cyclic-arc simplex family (Section 2, `main.tex` lines 230–275)

For caps `M : Fin d → ℕ`, a degree `L0`, and a distinguished mode `rl` (the mode `d` of the paper),
put `S(i) = ∑_{r ≠ rl} i_r`, `z(i) = #{r ≠ rl : i_r = 0}`, `θ = L0 - M rl` and `t(i) = S(i) - θ + 1`.
The monomial set `ℐ = ℐ_A ⊔ ℐ_B ⊔ ℐ_C` (`main.tex` lines 238–243; with `M r = 2n`, `L0 = dn`,
`θ = (d-2)n` this is exactly the symmetric family, and with `M r = p_r n`, `L0 = q_0 n` it is the
asymmetric family of `main.tex` lines 361–366) consists of

* (A) tuples `(i, 0)` with `S(i) ≥ L0`: one copy if `z(i) = 0`, and `t(i)` copies if `z(i) ≥ 1`;
* (B) tuples `(i_1, …, i_d) ∈ ∏_r {1, …, M r}` with `∑_r i_r = L0`;
* (C) tuples `(i, i_rl)` with `θ ≤ S(i) ≤ L0 - 1`, `z(i) ≥ 1` and `L0 - S(i) ≤ i_rl ≤ M rl`.

* `FamMon`, `fidx`: the monomials and their index tuples; `fidx_le`, `le_sum_fidx`.
* `simplexD`: the order-`d` tensor `T_{n,d}` built from a cyclic degree-`dn` extension.
* `simplexD_sliceRank_le`: **Lemma 2.1(2)**, `SR_F(T_{n,d}) ≤ dn(dn + 1)`.
* `simplexD_baseChange_sliceRank_le`: **Lemma 2.1(1)**, `SR_E(T_{n,d}) ≤ dn(2n + 1)` for every field
  `E` receiving `K` (in particular `E = F̄`).
-/

open scoped BigOperators

namespace TensorRanksII

section Family

variable {d : ℕ} (M : Fin d → ℕ) (L0 : ℕ) (rl : Fin d)

/-- Raw monomial labels: a family tag (`0 = A`, `1 = B`, `2 = C`), an index tuple
`(i_r)_r ∈ ∏_r {0, …, M r}`, and a copy index. -/
abbrev FamRaw := Fin 3 × (∀ r, Fin (M r + 1)) × Fin (L0 + 2)

/-- The `r`-th entry `i_r` of a raw label. -/
def famIdx (m : FamRaw M L0) (r : Fin d) : ℕ := (m.2.1 r).val

/-- `S(i) = ∑_{r ≠ rl} i_r`. -/
def famS (m : FamRaw M L0) : ℕ := ∑ r ∈ Finset.univ.erase rl, famIdx M L0 m r

/-- `z(i) = #{r ≠ rl : i_r = 0}`. -/
def famZ (m : FamRaw M L0) : ℕ :=
  (Finset.univ.filter fun r => r ≠ rl ∧ famIdx M L0 m r = 0).card

/-- Membership in the monomial set `ℐ = ℐ_A ⊔ ℐ_B ⊔ ℐ_C`. For family (A) with `z(i) ≥ 1`, the copy
index `ℓ` ranges over `ℓ + θ ≤ S(i)`, i.e. `0 ≤ ℓ < t(i)`. -/
def famValid (m : FamRaw M L0) : Prop :=
  (m.1 = 0 ∧ famIdx M L0 m rl = 0 ∧ L0 ≤ famS M L0 rl m ∧
    (famZ M L0 rl m = 0 → m.2.2.val = 0) ∧
    (1 ≤ famZ M L0 rl m → m.2.2.val + (L0 - M rl) ≤ famS M L0 rl m)) ∨
  (m.1 = 1 ∧ (∀ r, 1 ≤ famIdx M L0 m r) ∧ ∑ r, famIdx M L0 m r = L0 ∧ m.2.2.val = 0) ∨
  (m.1 = 2 ∧ L0 - M rl ≤ famS M L0 rl m ∧ famS M L0 rl m + 1 ≤ L0 ∧ 1 ≤ famZ M L0 rl m ∧
    L0 ≤ famS M L0 rl m + famIdx M L0 m rl ∧ m.2.2.val = 0)

instance : DecidablePred (famValid M L0 rl) := fun m => by
  unfold famValid; infer_instance

/-- The monomials `μ ∈ ℐ`. -/
abbrev FamMon := {m : FamRaw M L0 // famValid M L0 rl m}

/-- Explicit instances (the default instance search on the nested Pi/Sum/Subtype types exceeds
`synthInstance.maxSize` downstream). -/
instance instDecidableEqFamMon : DecidableEq (FamMon M L0 rl) := inferInstance

instance instFintypeFamMon : Fintype (FamMon M L0 rl) := inferInstance

/-- The index tuple `(i_1(μ), …, i_d(μ))` of a monomial. -/
def fidx (μ : FamMon M L0 rl) (r : Fin d) : ℕ := famIdx M L0 μ.1 r

lemma fidx_le (μ : FamMon M L0 rl) (r : Fin d) : fidx M L0 rl μ r ≤ M r :=
  Nat.lt_succ_iff.mp (μ.1.2.1 r).isLt

lemma sum_eq_add_famS (m : FamRaw M L0) :
    ∑ r, famIdx M L0 m r = famIdx M L0 m rl + famS M L0 rl m :=
  (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rl)).symm

/-- Every monomial has `∑_r i_r(μ) ≥ L0` (`main.tex` line 238). -/
lemma le_sum_fidx (μ : FamMon M L0 rl) : L0 ≤ ∑ r, fidx M L0 rl μ r := by
  unfold fidx
  rw [sum_eq_add_famS M L0 rl]
  rcases μ.2 with ⟨_, h0, hS, _, _⟩ | ⟨_, _, hsum, _⟩ | ⟨_, _, _, _, hle, _⟩
  · omega
  · rw [← sum_eq_add_famS M L0 rl]; omega
  · omega

end Family

section SimplexD

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The symmetric order-`d` cyclic-arc simplex tensor `T_{n,d}` (`main.tex` line 255) built from an
extension `K / F` with `σ ∈ Aut(K / F)` and an `F`-basis `bK` of `K` of size `dn`: caps `M r = 2n`,
`L0 = dn`, and the last mode `rl = d - 1` contracted in the zero set. -/
noncomputable def simplexD (d n : ℕ) (hd : 1 ≤ d) (σ : K ≃ₐ[F] K)
    (bK : Module.Basis (Fin (d * n)) F K) :
    TensorD F (fun r : Fin d => ArcIdx (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩)
      (fun _ : Fin d => 2 * n) (d * n) r) :=
  arcTensor (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩) (fun _ => 2 * n) σ bK

/-- **Lemma 2.1(2)** (`main.tex` line 263): `SR_F(T_{n,d}) ≤ dn(dn + 1)` for every field `F`. -/
theorem simplexD_sliceRank_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (σ : K ≃ₐ[F] K)
    (bK : Module.Basis (Fin (d * n)) F K) :
    sliceRank (simplexD d n hd σ bK) ≤ d * n * (d * n + 1) := by
  have hL0 : 1 ≤ d * n := Nat.mul_pos (by omega) (by omega)
  have hcapsum : ∑ _r : Fin d, (fun _ : Fin d => 2 * n) _r = 2 * (d * n) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hle : d * n ≤ ∑ _r : Fin d, (fun _ : Fin d => 2 * n) _r + 1 := by
    rw [hcapsum]; exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by norm_num))
  have h := arcTensor_sliceRank_le (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩)
    (fun _ => 2 * n) σ bK (fidx_le _ _ _) (le_sum_fidx _ _ _) hL0 hle
  refine h.trans (le_of_eq ?_)
  rw [hcapsum, two_mul, add_assoc, Nat.add_sub_cancel_left]

lemma sum_range_succ_two_mul (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (i + 1) = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- **Lemma 2.1(1)** (`main.tex` line 262): for a cyclic Galois extension `K / F` of degree `dn` with
generator `σ`, and any `F`-algebra map `τ₀ : K → E` into a field `E` (for instance `E = F̄`),
`SR_E(T_{n,d}) ≤ dn(2n + 1)`. -/
theorem simplexD_baseChange_sliceRank_le {d n : ℕ} (hd : 1 ≤ d) [NeZero d]
    [FiniteDimensional F K] [IsGalois F K] (hdim : Module.finrank F K = d * n) (σ : K ≃ₐ[F] K)
    (hσ : ∀ g : K ≃ₐ[F] K, ∃ m : Fin (d * n), g = σ ^ m.val)
    {E : Type*} [Field E] [Algebra F E] (τ₀ : K →ₐ[F] E) (bK : Module.Basis (Fin (d * n)) F K) :
    sliceRank (baseChange (algebraMap F E) (simplexD d n hd σ bK)) ≤ d * n * (2 * n + 1) := by
  have h := arcTensor_baseChange_sliceRank_le
    (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩) (fun _ => 2 * n) hdim σ hσ τ₀ bK
    (le_sum_fidx _ _ _) (fidx_le _ _ _)
  refine h.trans (le_of_eq ?_)
  simp only [sum_range_succ_two_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

end SimplexD

end TensorRanksII
