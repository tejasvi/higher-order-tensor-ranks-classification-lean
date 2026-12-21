/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.OrderDCount

/-!
# Proposition 2.2 (`main.tex` lines 277–302)

* `od_case_large`: strata with `S^* ≥ θ` and `z^* ≥ 1` have at most `z^{t} · Q^{θ - 1 + R_in}`
  points, using the `t = S^* - θ + 1` monomials `(A, i^*, ℓ)` (if `S^* ≥ L0`) or `(C, i^*, k)` (if
  `S^* < L0`) and their dedicated auxiliary tuples.
* `od_card_formZeroSet_le`: the general bound
  `#Z(E) ≤ (∏_{s ≠ rl} (M s + 1)) · zmax^tmax · Q^{θ - 1 + R_in}`.
* `prop_order_d_count`: **Proposition 2.2** for the symmetric family `M r = 2n`, `L0 = dn`
  (`d ≥ 3`, `n ≥ 1`), with `C_{d,n} = (2n + 1)^{d-1} ⌊d/2⌋^{(d-2)n+1}`:
  `#Z(E) ≤ C_{d,n} · Q^{(d-2)n - 1 + R_in}` over every finite field extension `L / E` and every
  `τ ∈ Gal(L / E)`, `Q = |L|` (`main.tex` line 280, where `2(d-1)n + R_in - (dn + 1) = (d-2)n - 1 + R_in`).
* `prop_order_d_count_tensor`: the same bound for the coefficient tensor `T_{n,d;L,τ}`.
-/

open scoped BigOperators

namespace TensorRanksII

section Prop22

variable {d : ℕ} (M : Fin d → ℕ) (L0 : ℕ) (rl : Fin d)
variable {E L : Type*} [Field E] [Fintype E] [DecidableEq E] [Field L] [Fintype L] [DecidableEq L]
  [Algebra E L]

lemma od_case_large (τ : L ≃ₐ[E] L) (p : {s : Fin d // s ≠ rl} → ℕ) (hp : ∀ s, p s ≤ M s.1)
    (hMrl : M rl + 1 ≤ L0) (hMsum : ∑ r, M r ≤ 2 * L0) (hS : L0 - M rl ≤ ∑ s, p s)
    (hz1 : 1 ≤ odZ rl p) (P : Finset (ODFlat M L0 rl → L))
    (hP : ∀ y ∈ P, odPat M L0 rl y = p ∧
      odUnflat M L0 rl y ∈ formZeroSet (arcForm (fidx M L0 rl) M τ) rl) :
    P.card ≤ odZ rl p ^ (∑ s, p s + 1 - (L0 - M rl)) *
      Fintype.card L ^ (L0 - M rl - 1 + odRin M L0 rl) := by
  classical
  have hSM : ∑ s, p s ≤ ∑ s : {s : Fin d // s ≠ rl}, M s.1 := Finset.sum_le_sum fun s _ => hp s
  have hsubM := sum_subtype_M M rl
  have ht_le : ∑ s, p s + 1 - (L0 - M rl) ≤ L0 + 1 := by omega
  obtain ⟨Jb, hcard, hJ1, hJ3⟩ : ∃ Jb : Finset (FamMon M L0 rl),
      Jb.card = ∑ s, p s + 1 - (L0 - M rl) ∧ (∀ μ ∈ Jb, ∀ s, fidx M L0 rl μ s.1 = p s) ∧
      (∀ μ ∈ Jb, ∀ μ' ∈ Jb, μ' ≠ μ →
        fidx M L0 rl μ rl = 0 ∨ fidx M L0 rl μ rl ≠ fidx M L0 rl μ' rl) := by
    by_cases hL : L0 ≤ ∑ s, p s
    · let f : Fin (∑ s, p s + 1 - (L0 - M rl)) → FamMon M L0 rl := fun j =>
        ⟨(0, odTup M rl p hp 0 (Nat.zero_le _), ⟨j.val, by have := j.isLt; omega⟩),
          Or.inl ⟨rfl, famIdx_odTup_rl M L0 rl p hp 0 _ 0 _, by rw [famS_odTup]; exact hL,
            fun h => absurd h (by rw [famZ_odTup]; omega),
            fun _ => by
              rw [famS_odTup]
              exact (by have := j.isLt; omega : j.val + (L0 - M rl) ≤ ∑ s, p s)⟩⟩
      have hinj : Function.Injective f := fun j j' h => Fin.ext (by
        have := congrArg (fun μ : FamMon M L0 rl => μ.1.2.2.val) h
        simpa [f] using this)
      refine ⟨Finset.univ.image f, by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], ?_, ?_⟩
      · intro μ hμ s
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hμ
        exact famIdx_odTup_ne M L0 rl p hp 0 _ 0 _ s
      · intro μ hμ _ _ _
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hμ
        exact Or.inl (famIdx_odTup_rl M L0 rl p hp 0 _ 0 _)
    · push Not at hL
      let f : Fin (∑ s, p s + 1 - (L0 - M rl)) → FamMon M L0 rl := fun j =>
        ⟨(2, odTup M rl p hp (L0 - ∑ s, p s + j.val) (by have := j.isLt; omega), ⟨0, by omega⟩),
          Or.inr (Or.inr ⟨rfl, by rw [famS_odTup]; exact hS, by rw [famS_odTup]; omega,
            by rw [famZ_odTup]; exact hz1, by rw [famS_odTup, famIdx_odTup_rl]; omega, rfl⟩)⟩
      have hval : ∀ j, fidx M L0 rl (f j) rl = L0 - ∑ s, p s + j.val := fun j =>
        famIdx_odTup_rl M L0 rl p hp _ _ 2 _
      have hinj : Function.Injective f := fun j j' h => Fin.ext (by
        have h1 := congrArg (fun μ : FamMon M L0 rl => fidx M L0 rl μ rl) h
        simp only [hval] at h1
        omega)
      refine ⟨Finset.univ.image f, by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], ?_, ?_⟩
      · intro μ hμ s
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hμ
        exact famIdx_odTup_ne M L0 rl p hp _ _ 2 _ s
      · intro μ hμ μ' hμ' hne
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hμ
        obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hμ'
        refine Or.inr ?_
        rw [hval, hval]
        intro h
        apply hne
        congr 1
        exact Fin.ext (by omega)
  have hded_card : ∀ μ ∈ Jb, (odDed M L0 rl μ).card = odZ rl p := fun μ hμ => by
    rw [card_odDed]
    unfold odZ
    congr 1
    ext s
    simp [hJ1 μ hμ s]
  have htz : Jb.card * odZ rl p ≤ odRin M L0 rl := by
    have hU : (Jb.biUnion (odDed M L0 rl)).card = Jb.card * odZ rl p := by
      rw [Finset.card_biUnion (fun μ _ μ' _ hne => odDed_disjoint M L0 rl hne),
        Finset.sum_congr rfl hded_card, Finset.sum_const, smul_eq_mul]
    rw [← hU, ← card_odAux]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun μ _ => odDed_subset_aux M L0 rl μ)
  have hgen := od_case_blocks M L0 rl τ p hz1 Jb hJ1 hJ3 P hP
  rw [hcard] at hgen htz
  obtain ⟨z', hz'⟩ : ∃ z', odZ rl p = z' + 1 := ⟨odZ rl p - 1, by omega⟩
  rw [hz'] at hgen htz ⊢
  rw [Nat.add_sub_cancel, mul_pow, ← pow_mul] at hgen
  refine hgen.trans (le_of_eq ?_)
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  congr 2
  have h1 : (∑ s, p s + 1 - (L0 - M rl)) * (z' + 1) =
      z' * (∑ s, p s + 1 - (L0 - M rl)) + (∑ s, p s + 1 - (L0 - M rl)) := by ring
  rw [h1] at htz ⊢
  generalize z' * (∑ s, p s + 1 - (L0 - M rl)) = A at htz ⊢
  omega

/-- The general point-count bound behind Proposition 2.2. -/
theorem od_card_formZeroSet_le (hMrl : M rl + 1 ≤ L0) (hMsum : ∑ r, M r ≤ 2 * L0)
    (zmax tmax : ℕ) (hzmax : 1 ≤ zmax)
    (hzt : ∀ p : {s : Fin d // s ≠ rl} → ℕ, (∀ s, p s ≤ M s.1) → L0 - M rl ≤ ∑ s, p s →
      1 ≤ odZ rl p → odZ rl p ≤ zmax ∧ ∑ s, p s + 1 - (L0 - M rl) ≤ tmax)
    (τ : L ≃ₐ[E] L) :
    (formZeroSet (arcForm (fidx M L0 rl) M τ) rl).card ≤
      (∏ s : {s : Fin d // s ≠ rl}, (M s.1 + 1)) * zmax ^ tmax *
        Fintype.card L ^ (L0 - M rl - 1 + odRin M L0 rl) := by
  classical
  have hQ : 1 ≤ Fintype.card L := Fintype.card_pos
  let Zf := (formZeroSet (arcForm (fidx M L0 rl) M τ) rl).image (odFlat M L0 rl)
  have hcard : (formZeroSet (arcForm (fidx M L0 rl) M τ) rl).card = Zf.card :=
    (Finset.card_image_of_injective _ (odFlat_injective M L0 rl)).symm
  have hmemZ : ∀ y ∈ Zf, odUnflat M L0 rl y ∈ formZeroSet (arcForm (fidx M L0 rl) M τ) rl := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hx
  let pats := Fintype.piFinset (fun s : {s : Fin d // s ≠ rl} => Finset.range (M s.1 + 1))
  have hmaps : ((Zf : Set (ODFlat M L0 rl → L))).MapsTo (odPat M L0 rl) pats := fun y _ =>
    Fintype.mem_piFinset.mpr fun s =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (odPat_le M L0 rl y s))
  rw [hcard, Finset.card_eq_sum_card_fiberwise hmaps]
  have hpats : pats.card = ∏ s : {s : Fin d // s ≠ rl}, (M s.1 + 1) := by
    simp [pats, Fintype.card_piFinset]
  have hbound : ∀ p ∈ pats, (Zf.filter fun y => odPat M L0 rl y = p).card ≤
      zmax ^ tmax * Fintype.card L ^ (L0 - M rl - 1 + odRin M L0 rl) := by
    intro p hpm
    have hp : ∀ s, p s ≤ M s.1 := fun s =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hpm s))
    have hPp : ∀ y ∈ Zf.filter (fun y => odPat M L0 rl y = p), odPat M L0 rl y = p :=
      fun y hy => (Finset.mem_filter.mp hy).2
    by_cases hS : ∑ s, p s < L0 - M rl
    · calc _ ≤ Fintype.card L ^ (∑ s, p s) * Fintype.card L ^ odRin M L0 rl :=
            od_case_small M L0 rl p _ hPp
        _ = Fintype.card L ^ (∑ s, p s + odRin M L0 rl) := (pow_add _ _ _).symm
        _ ≤ Fintype.card L ^ (L0 - M rl - 1 + odRin M L0 rl) :=
            Nat.pow_le_pow_right hQ (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (pow_pos hzmax _)
    · push Not at hS
      by_cases hz : odZ rl p = 0
      · have hempty : Zf.filter (fun y => odPat M L0 rl y = p) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y hy hpat
          exact od_case_empty M L0 rl τ p hp hMrl hS hz y (hmemZ y hy) hpat
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hz1 : 1 ≤ odZ rl p := Nat.one_le_iff_ne_zero.mpr hz
        obtain ⟨hzle, htle⟩ := hzt p hp hS hz1
        calc _ ≤ odZ rl p ^ (∑ s, p s + 1 - (L0 - M rl)) *
              Fintype.card L ^ (L0 - M rl - 1 + odRin M L0 rl) :=
            od_case_large M L0 rl τ p hp hMrl hMsum hS hz1 _
              (fun y hy => ⟨hPp y hy, hmemZ y (Finset.mem_filter.mp hy).1⟩)
          _ ≤ _ := Nat.mul_le_mul_right _
              ((Nat.pow_le_pow_left hzle _).trans (Nat.pow_le_pow_right hzmax htle))
  calc _ ≤ ∑ _p ∈ pats, zmax ^ tmax * Fintype.card L ^ (L0 - M rl - 1 + odRin M L0 rl) :=
        Finset.sum_le_sum hbound
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, hpats]; ring

end Prop22

section Symmetric

variable {E L : Type*} [Field E] [Fintype E] [DecidableEq E] [Field L] [Fintype L] [DecidableEq L]
  [Algebra E L]

lemma card_subtype_ne_last {d : ℕ} (rl : Fin d) : Fintype.card {s : Fin d // s ≠ rl} = d - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne' Finset.univ rl,
    Finset.card_erase_of_mem (Finset.mem_univ rl), Finset.card_univ, Fintype.card_fin]

/-- The constant `C_{d,n} = (2n + 1)^{d-1} ⌊d/2⌋^{(d-2)n+1}` of `main.tex` line 138. -/
def Cdn (d n : ℕ) : ℕ := (2 * n + 1) ^ (d - 1) * (d / 2) ^ ((d - 2) * n + 1)

/-- **Proposition 2.2** (`main.tex` lines 277–281) for the symmetric family (`d ≥ 3`, `n ≥ 1`):
over every finite field extension `L / E` and every `τ ∈ Gal(L / E)`, with `Q = |L|`, the zero set of
the form `T_{n,d;L,τ}` (contracting the last mode) satisfies
`#Z(E) ≤ C_{d,n} · Q^{(d-2)n - 1 + R_in}`. -/
theorem prop_order_d_count {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) (τ : L ≃ₐ[E] L) :
    (formZeroSet (arcForm (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩)
      (fun _ => 2 * n) τ) ⟨d - 1, by omega⟩).card ≤
      Cdn d n * Fintype.card L ^ ((d - 2) * n - 1 +
        odRin (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩) := by
  classical
  set rl : Fin d := ⟨d - 1, by omega⟩
  have hθ : d * n - 2 * n = (d - 2) * n := (Nat.sub_mul d 2 n).symm
  have hdn : 3 * n ≤ d * n := Nat.mul_le_mul_right n hd
  have hMrl : (fun _ : Fin d => 2 * n) rl + 1 ≤ d * n := by
    show 2 * n + 1 ≤ d * n
    generalize d * n = D at hdn ⊢
    omega
  have hMsum : ∑ r : Fin d, (fun _ : Fin d => 2 * n) r ≤ 2 * (d * n) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
  have hcardsub := card_subtype_ne_last rl
  have hzt : ∀ p : {s : Fin d // s ≠ rl} → ℕ, (∀ s, p s ≤ (fun _ : Fin d => 2 * n) s.1) →
      d * n - (fun _ : Fin d => 2 * n) rl ≤ ∑ s, p s → 1 ≤ odZ rl p →
      odZ rl p ≤ d / 2 ∧ ∑ s, p s + 1 - (d * n - (fun _ : Fin d => 2 * n) rl) ≤ (d - 2) * n + 1 := by
    intro p hp hS hz1
    simp only at hp hS ⊢
    rw [hθ] at hS ⊢
    set K := (Finset.univ.filter fun s : {s : Fin d // s ≠ rl} => ¬ p s = 0).card with hK
    have hKz : odZ rl p + K = d - 1 := by
      unfold odZ
      rw [hK, Finset.card_filter_add_card_filter_not, Finset.card_univ, hcardsub]
    have hsumK : ∑ s, p s ≤ K * (2 * n) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => p s = 0)]
      have h0 : ∑ s ∈ Finset.univ.filter (fun s : {s : Fin d // s ≠ rl} => p s = 0), p s = 0 :=
        Finset.sum_eq_zero fun s hs => (Finset.mem_filter.mp hs).2
      rw [h0, zero_add, hK, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun s _ => hp s
    have h1 : (d - 2) * n ≤ (2 * K) * n := by
      calc (d - 2) * n ≤ ∑ s, p s := hS
        _ ≤ K * (2 * n) := hsumK
        _ = (2 * K) * n := by ring
    have h2 : d - 2 ≤ 2 * K := Nat.le_of_mul_le_mul_right h1 (by omega)
    refine ⟨(Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega), ?_⟩
    have hK2 : K ≤ d - 2 := by omega
    have h3 : ∑ s, p s ≤ 2 * ((d - 2) * n) := by
      calc ∑ s, p s ≤ K * (2 * n) := hsumK
        _ ≤ (d - 2) * (2 * n) := Nat.mul_le_mul_right _ hK2
        _ = 2 * ((d - 2) * n) := by ring
    generalize (d - 2) * n = X at h3 hS ⊢
    omega
  have h := od_card_formZeroSet_le (fun _ : Fin d => 2 * n) (d * n) rl hMrl hMsum (d / 2)
    ((d - 2) * n + 1) (by omega) hzt τ
  refine h.trans (le_of_eq ?_)
  unfold Cdn
  simp only [Finset.prod_const, Finset.card_univ, hcardsub]
  rw [hθ]

/-- **Proposition 2.2** for the coefficient tensor `T_{n,d;L,τ}` in any `E`-basis of `L`. -/
theorem prop_order_d_count_tensor {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) (τ : L ≃ₐ[E] L)
    (bL : Module.Basis (Fin (d * n)) E L) :
    (zeroSet ⟨d - 1, by omega⟩ (simplexD d n (by omega) τ bL)).card ≤
      Cdn d n * Fintype.card L ^ ((d - 2) * n - 1 +
        odRin (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩) := by
  unfold simplexD arcTensor
  rw [card_zeroSet_coeffTensor]
  exact prop_order_d_count hd hn τ

end Symmetric

end TensorRanksII
