/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.ArcTensor
import Mathlib.FieldTheory.Finite.Basic

/-!
# Counting tools for Proposition 2.2 (`main.tex` lines 277–302)

* `keep`, `merge`, `supported`, `card_supported`: functions on a finite index type that vanish
  off a finite set, and their number `|L|^{|R|}`.
* `card_le_blocks`: block-by-block counting: if a set `P` of functions satisfies, for each block
  `D j`, a condition `C j` that is insensitive to zeroing the other blocks, and for every fixing of
  the coordinates outside `D j` at most `g j` block values satisfy `C j`, then
  `|P| ≤ (∏ j, g j) · |P restricted to the complement of the blocks|`.
* `card_prod_eq_le`: `#{u : ∏_{a ∈ D} u a = b} ≤ |D| · |L|^{|D| - 1}` (`main.tex` line 295).
* `maxSup`: the support pattern `i_r^* = max({0} ∪ {i : x_r^{(i)} ≠ 0})` (`main.tex` line 291).
* `arc_eqA`, `arc_eqK`: if `x` lies in the zero set of a cyclic-arc form over a finite field
  extension `L / E` (contracting the mode `rl`), then the equations `(eq:ord-d-A)` and
  `(eq:ord-d-k)` hold in `L` (`main.tex` lines 285–290), by nondegeneracy of `Tr_{L/E}`.
-/

open scoped BigOperators

namespace TensorRanksII

section Supported

variable {α L : Type*} [Fintype α] [DecidableEq α] [Fintype L] [DecidableEq L] [Zero L]

/-- Keep the coordinates in `S` and set the others to `0`. -/
def keep (S : Finset α) (x : α → L) : α → L := fun a => if a ∈ S then x a else 0

/-- The coordinates in `S` from `u`, the others from `y`. -/
def merge (S : Finset α) (u y : α → L) : α → L := fun a => if a ∈ S then u a else y a

/-- The functions vanishing off `R`. -/
def supported (R : Finset α) : Finset (α → L) := Finset.univ.filter fun u => ∀ a, a ∉ R → u a = 0

lemma card_supported (R : Finset α) : (supported (L := L) R).card = Fintype.card L ^ R.card := by
  classical
  unfold supported
  rw [← Fintype.card_subtype]
  let e : {u : α → L // ∀ a, a ∉ R → u a = 0} ≃ (R → L) :=
    { toFun := fun u a => u.1 a.1
      invFun := fun w => ⟨fun a => if h : a ∈ R then w ⟨a, h⟩ else 0, fun a ha => by simp [ha]⟩
      left_inv := fun u => by
        ext a
        by_cases h : a ∈ R
        · simp [h]
        · simp [h, u.2 a h]
      right_inv := fun w => by ext a; simp [a.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe]

lemma keep_mem_supported (R : Finset α) (x : α → L) : keep R x ∈ supported R := by
  simp only [supported, keep, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a ha; simp [ha]

lemma card_image_keep_le (P : Finset (α → L)) (R : Finset α) :
    (P.image (keep R)).card ≤ Fintype.card L ^ R.card := by
  rw [← card_supported R]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  exact keep_mem_supported R x

/-- One block: `|P| ≤ g · |P with the block zeroed|`. -/
lemma card_le_one_block (P : Finset (α → L)) (D : Finset α) (C : (α → L) → Prop)
    [DecidablePred C] (hC : ∀ x ∈ P, C x) (g : ℕ)
    (hg : ∀ y : α → L, ((supported D).filter fun u => C (merge D u y)).card ≤ g) :
    P.card ≤ g * (P.image (keep Dᶜ)).card := by
  rw [Finset.card_eq_sum_card_image (keep Dᶜ) P, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y _ => le_trans (Finset.card_le_card_of_injOn (keep D) ?_ ?_) (hg y)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨keep_mem_supported D x, ?_⟩
    have hmerge : merge D (keep D x) y = x := by
      funext a
      rw [← hx.2]
      by_cases ha : a ∈ D
      · simp [merge, keep, ha]
      · simp [merge, keep, ha]
    rw [hmerge]; exact hC x hx.1
  · intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
    funext a
    by_cases ha : a ∈ D
    · have := congrFun h a; simpa [keep, ha] using this
    · have h1 := congrFun hx₁.2 a
      have h2 := congrFun hx₂.2 a
      simp only [keep, Finset.mem_compl, ha, not_false_eq_true, ↓reduceIte] at h1 h2
      rw [h1, h2]

omit [Fintype L] [DecidableEq L] in
lemma keep_compl_keep_compl (S T : Finset α) (x : α → L) :
    keep Sᶜ (keep Tᶜ x) = keep (T ∪ S)ᶜ x := by
  funext a
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [keep, hS, hT]

/-- Block-by-block counting (`main.tex` line 295, "conditioning on all auxiliary coordinates outside
these `t*` tuples decouples the equations"). -/
lemma card_le_blocks {ι : Type*} [DecidableEq ι] (Jb : Finset ι) (D : ι → Finset α)
    (C : ι → (α → L) → Prop) [∀ j, DecidablePred (C j)]
    (hloc : ∀ j ∈ Jb, ∀ j' ∈ Jb, j' ≠ j → ∀ x, (C j (keep (D j')ᶜ x) ↔ C j x))
    (g : ι → ℕ) (hg : ∀ j ∈ Jb, ∀ y : α → L, ((supported (D j)).filter fun u =>
      C j (merge (D j) u y)).card ≤ g j) :
    ∀ P : Finset (α → L), (∀ j ∈ Jb, ∀ x ∈ P, C j x) →
      P.card ≤ (∏ j ∈ Jb, g j) * (P.image (keep (Jb.biUnion D)ᶜ)).card := by
  induction Jb using Finset.induction_on with
  | empty =>
    intro P _
    have hid : keep ((∅ : Finset ι).biUnion D)ᶜ = (id : (α → L) → (α → L)) :=
      funext fun x => funext fun a => by simp [keep]
    rw [Finset.prod_empty, one_mul, hid, Finset.image_id]
  | insert j0 Jb hj0 ih =>
    intro P hP
    have hloc' : ∀ j ∈ Jb, ∀ j' ∈ Jb, j' ≠ j → ∀ x, (C j (keep (D j')ᶜ x) ↔ C j x) :=
      fun j hj j' hj' hne x => hloc j (Finset.mem_insert_of_mem hj) j'
        (Finset.mem_insert_of_mem hj') hne x
    have hg' : ∀ j ∈ Jb, ∀ y : α → L, ((supported (D j)).filter fun u =>
        C j (merge (D j) u y)).card ≤ g j := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have h1 := card_le_one_block P (D j0) (C j0)
      (fun x hx => hP j0 (Finset.mem_insert_self _ _) x hx) (g j0)
      (hg j0 (Finset.mem_insert_self _ _))
    have hP1 : ∀ j ∈ Jb, ∀ x ∈ P.image (keep (D j0)ᶜ), C j x := by
      intro j hj x hx
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      have hne : j0 ≠ j := fun h => hj0 (h ▸ hj)
      exact (hloc j (Finset.mem_insert_of_mem hj) j0 (Finset.mem_insert_self _ _) hne x0).mpr
        (hP j (Finset.mem_insert_of_mem hj) x0 hx0)
    have h2 := ih hloc' hg' (P.image (keep (D j0)ᶜ)) hP1
    have himg : (P.image (keep (D j0)ᶜ)).image (keep (Jb.biUnion D)ᶜ) =
        P.image (keep ((insert j0 Jb).biUnion D)ᶜ) := by
      rw [Finset.image_image, Finset.biUnion_insert]
      congr 1
      funext x
      exact keep_compl_keep_compl _ _ x
    rw [himg] at h2
    rw [Finset.prod_insert hj0]
    calc P.card ≤ g j0 * (P.image (keep (D j0)ᶜ)).card := h1
      _ ≤ g j0 * ((∏ j ∈ Jb, g j) * (P.image (keep ((insert j0 Jb).biUnion D)ᶜ)).card) :=
        Nat.mul_le_mul_left _ h2
      _ = _ := by ring

end Supported

section ProductEquation

variable {α L : Type*} [Fintype α] [DecidableEq α] [Field L] [Fintype L] [DecidableEq L]

/-- `#{u supported on D : ∏_{a ∈ D} u a = b} ≤ |D| · |L|^{|D| - 1}` for `D ≠ ∅` (`main.tex` line
295: `(Q - 1)^{z-1}` solutions if `b ≠ 0` and `Q^z - (Q-1)^z ≤ z Q^{z-1}` if `b = 0`). -/
lemma card_prod_eq_le (D : Finset α) (hD : D.Nonempty) (b : L) :
    ((supported D).filter fun u => ∏ a ∈ D, u a = b).card ≤
      D.card * Fintype.card L ^ (D.card - 1) := by
  obtain ⟨a0, ha0⟩ := hD
  have hcard : (D.erase a0).card = D.card - 1 := Finset.card_erase_of_mem ha0
  by_cases hb : b = 0
  · have hsub : ((supported D).filter fun u => ∏ a ∈ D, u a = b) ⊆
        D.biUnion fun a1 => supported (D.erase a1) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨hsup, hprod⟩ := hu
      rw [hb, Finset.prod_eq_zero_iff] at hprod
      obtain ⟨a1, ha1, hu1⟩ := hprod
      refine Finset.mem_biUnion.mpr ⟨a1, ha1, ?_⟩
      simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and] at hsup ⊢
      intro a ha
      by_cases h : a = a1
      · rw [h]; exact hu1
      · exact hsup a (fun h' => ha (Finset.mem_erase.mpr ⟨h, h'⟩))
    calc _ ≤ (D.biUnion fun a1 => supported (L := L) (D.erase a1)).card := Finset.card_le_card hsub
      _ ≤ ∑ a1 ∈ D, (supported (L := L) (D.erase a1)).card := Finset.card_biUnion_le
      _ = ∑ _a1 ∈ D, Fintype.card L ^ (D.card - 1) :=
          Finset.sum_congr rfl fun a1 ha1 => by rw [card_supported, Finset.card_erase_of_mem ha1]
      _ = D.card * Fintype.card L ^ (D.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  · have hinj : Set.InjOn (keep (D.erase a0))
        (((supported D).filter fun u => ∏ a ∈ D, u a = b : Finset (α → L)) : Set (α → L)) := by
      intro u₁ hu₁ u₂ hu₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
      have hrest : ∀ a ∈ D.erase a0, u₁ a = u₂ a := fun a ha => by
        have := congrFun h a; simpa [keep, ha] using this
      have hP : ∏ a ∈ D.erase a0, u₁ a = ∏ a ∈ D.erase a0, u₂ a := Finset.prod_congr rfl hrest
      have h1 := hu₁.2
      have h2 := hu₂.2
      rw [← Finset.mul_prod_erase D _ ha0] at h1 h2
      have hne : ∏ a ∈ D.erase a0, u₁ a ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact hb h1.symm
      rw [hP] at h1 hne
      have ha0eq : u₁ a0 = u₂ a0 := mul_right_cancel₀ hne (h1.trans h2.symm)
      have s1 := hu₁.1
      have s2 := hu₂.1
      simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and] at s1 s2
      funext a
      by_cases haD : a ∈ D
      · by_cases h' : a = a0
        · rw [h']; exact ha0eq
        · exact hrest a (Finset.mem_erase.mpr ⟨h', haD⟩)
      · rw [s1 a haD, s2 a haD]
    calc _ ≤ (supported (L := L) (D.erase a0)).card :=
          Finset.card_le_card_of_injOn _ (fun u _ => keep_mem_supported _ u) hinj
      _ = Fintype.card L ^ (D.card - 1) := by rw [card_supported, hcard]
      _ ≤ D.card * Fintype.card L ^ (D.card - 1) :=
          Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨a0, ha0⟩)

end ProductEquation

section MaxSup

variable {L : Type*} [Zero L] [DecidableEq L]

/-- The support pattern `max({0} ∪ {i + 1 : v i ≠ 0})` of a main-coordinate vector
(`main.tex` line 291, with 1-based indices). -/
def maxSup {c : ℕ} (v : Fin c → L) : ℕ :=
  (({0} : Finset ℕ) ∪ (Finset.univ.filter fun i : Fin c => v i ≠ 0).image
    (fun i => i.val + 1)).max' (by simp)

lemma maxSup_le {c : ℕ} (v : Fin c → L) : maxSup v ≤ c := by
  refine Finset.max'_le _ _ _ fun x hx => ?_
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨i, _, rfl⟩
  · omega
  · exact i.isLt

lemma eq_zero_of_maxSup_lt {c : ℕ} {v : Fin c → L} {i : Fin c} (h : maxSup v < i.val + 1) :
    v i = 0 := by
  by_contra hne
  have hmem : i.val + 1 ∈ ({0} : Finset ℕ) ∪
      (Finset.univ.filter fun j : Fin c => v j ≠ 0).image (fun j => j.val + 1) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, hne, rfl⟩
  have hle : i.val + 1 ≤ maxSup v := Finset.le_max' _ _ hmem
  omega

lemma apply_maxSup_ne_zero {c : ℕ} {v : Fin c → L} (hpos : 0 < maxSup v) :
    v ⟨maxSup v - 1, by have := maxSup_le v; omega⟩ ≠ 0 := by
  have hmem := Finset.max'_mem
    (({0} : Finset ℕ) ∪ (Finset.univ.filter fun i : Fin c => v i ≠ 0).image
      (fun i => i.val + 1)) (by simp)
  change maxSup v ∈ _ at hmem
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with h0 | ⟨i, hi, hieq⟩
  · omega
  · have hidx : (⟨maxSup v - 1, by have := maxSup_le v; omega⟩ : Fin c) = i := by
      ext; dsimp only; omega
    rwa [hidx]

end MaxSup

section TraceFacts

variable {E L : Type*} [Field E] [Fintype E] [Field L] [Fintype L] [Algebra E L]

lemma eq_zero_of_trace_mul (a : L) (h : ∀ y : L, Algebra.trace E L (a * y) = 0) : a = 0 := by
  have : FiniteDimensional E L := Module.Finite.of_finite
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have : Algebra.IsSeparable E L := inferInstance
  have htr_ne : Algebra.trace E L ≠ 0 := Algebra.trace_ne_zero E L
  obtain ⟨w, hw⟩ : ∃ w : L, Algebra.trace E L w ≠ 0 := by
    by_contra hc; push Not at hc; exact htr_ne (LinearMap.ext hc)
  by_contra ha
  have h0 := h (a⁻¹ * w)
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at h0
  exact hw h0

omit [Fintype E] [Fintype L] in
lemma trace_mul_zpow_neg (τ : L ≃ₐ[E] L) (k : ℤ) (a y : L) :
    Algebra.trace E L (a * (τ ^ (-k)) y) = Algebra.trace E L ((τ ^ k) a * y) := by
  have h := Algebra.trace_eq_of_algEquiv (τ ^ k) (a * (τ ^ (-k)) y)
  rw [map_mul (τ ^ k)] at h
  have hinv : (τ ^ k) ((τ ^ (-k)) y) = y := by
    rw [← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
  rw [hinv] at h
  exact h.symm

end TraceFacts

section ArcEquations

variable {d : ℕ} {Mon : Type*} [Fintype Mon] [DecidableEq Mon]
variable (idx : Mon → Fin d → ℕ) (cap : Fin d → ℕ)
variable {E L : Type*} [Field E] [Fintype E] [DecidableEq E] [Field L] [Fintype L] [DecidableEq L]
  [Algebra E L]

/-- `P_μ(x) = ∏_{s ≠ rl} f_{s,μ}(x_s)` for a point `x` of the input modes `s ≠ rl`. -/
noncomputable def arcP (τ : L ≃ₐ[E] L) (rl : Fin d) (μ : Mon)
    (x : ∀ s : {s : Fin d // s ≠ rl}, Coord idx cap s.1 → L) : L :=
  ∏ s, facL idx cap τ μ s.1 (x s)

/-- The full point extending `x` by `z` in the contracted mode `rl`. -/
noncomputable def arcExt (rl : Fin d) (x : ∀ s : {s : Fin d // s ≠ rl}, Coord idx cap s.1 → L)
    (z : Coord idx cap rl → L) : ∀ r, Coord idx cap r → L :=
  Function.update (fun r => if h : r = rl then 0 else x ⟨r, h⟩) rl z

omit [Fintype Mon] [DecidableEq Mon] [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] in
lemma arcExt_ne (rl : Fin d) (x : ∀ s : {s : Fin d // s ≠ rl}, Coord idx cap s.1 → L)
    (z : Coord idx cap rl → L) (s : Fin d) (hs : s ≠ rl) : arcExt idx cap rl x z s = x ⟨s, hs⟩ := by
  simp [arcExt, hs]

omit [DecidableEq Mon] [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] in
lemma arcForm_arcExt (τ : L ≃ₐ[E] L) (rl : Fin d)
    (x : ∀ s : {s : Fin d // s ≠ rl}, Coord idx cap s.1 → L) (z : Coord idx cap rl → L) :
    arcForm idx cap τ (arcExt idx cap rl x z) =
      ∑ μ, Algebra.trace E L (facL idx cap τ μ rl z * arcP idx cap τ rl μ x) := by
  rw [arcForm_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rl)]
  congr 1
  · simp [arcExt]
  · unfold arcP
    rw [Finset.prod_subtype (Finset.univ.erase rl) (p := fun s => s ≠ rl) (fun s => by simp)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [arcExt_ne idx cap rl x z s.1 s.2]

omit [Fintype E] in
lemma arcForm_arcExt_eq_zero (τ : L ≃ₐ[E] L) (rl : Fin d)
    (x : ∀ s : {s : Fin d // s ≠ rl}, Coord idx cap s.1 → L)
    (hx : x ∈ formZeroSet (arcForm idx cap τ) rl) (z : Coord idx cap rl → L) :
    arcForm idx cap τ (arcExt idx cap rl x z) = 0 := by
  classical
  unfold formZeroSet at hx
  rw [Finset.mem_filter] at hx
  exact hx.2 _ (fun s hs => arcExt_ne idx cap rl x z s hs)

omit [Fintype Mon] [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] in
lemma facL_single_inr (τ : L ≃ₐ[E] L) (rl : Fin d) (μ μ0 : Mon) (h0 : idx μ0 rl = 0) (y : L)
    (hμ : μ ≠ μ0) :
    facL idx cap τ μ rl (Pi.single (Sum.inr ⟨μ0, h0⟩) y) = 0 := by
  classical
  by_cases h : idx μ rl = 0
  · rw [facL_aux idx cap τ μ rl h]
    simp [hμ]
  · by_cases h' : idx μ rl - 1 < cap rl
    · rw [facL_main idx cap τ μ rl h h']; simp
    · simp [facL, h, h']

/-- Equations `(eq:ord-d-A)` (`main.tex` line 287): for every monomial `μ` with `i_rl(μ) = 0`,
`P_μ(x) = 0` in `L`. -/
theorem arc_eqA (τ : L ≃ₐ[E] L) (rl : Fin d)
    (x : ∀ s : {s : Fin d // s ≠ rl}, Coord idx cap s.1 → L)
    (hx : x ∈ formZeroSet (arcForm idx cap τ) rl) (μ0 : Mon) (h0 : idx μ0 rl = 0) :
    arcP idx cap τ rl μ0 x = 0 := by
  classical
  refine eq_zero_of_trace_mul (E := E) _ fun y => ?_
  have hz := arcForm_arcExt_eq_zero idx cap τ rl x hx (Pi.single (Sum.inr ⟨μ0, h0⟩) y)
  rw [arcForm_arcExt, Finset.sum_eq_single μ0] at hz
  · rw [facL_aux idx cap τ μ0 rl h0, Pi.single_eq_same, mul_comm] at hz; exact hz
  · intro μ _ hμ
    rw [facL_single_inr idx cap τ rl μ μ0 h0 y hμ, zero_mul, map_zero]
  · intro h; exact absurd (Finset.mem_univ μ0) h

/-- Equations `(eq:ord-d-k)` (`main.tex` lines 288–289): for every main index `k + 1` of the mode `rl`,
`∑_{μ : i_rl(μ) = k + 1} τ^{s_rl(μ)}(P_μ(x)) = 0` in `L`. -/
theorem arc_eqK (τ : L ≃ₐ[E] L) (rl : Fin d)
    (x : ∀ s : {s : Fin d // s ≠ rl}, Coord idx cap s.1 → L)
    (hx : x ∈ formZeroSet (arcForm idx cap τ) rl) (k : Fin (cap rl)) :
    ∑ μ ∈ Finset.univ.filter (fun μ => idx μ rl = k.val + 1),
      (τ ^ (pre idx μ rl : ℤ)) (arcP idx cap τ rl μ x) = 0 := by
  classical
  refine eq_zero_of_trace_mul (E := E) _ fun y => ?_
  have hz := arcForm_arcExt_eq_zero idx cap τ rl x hx (Pi.single (Sum.inl k) y)
  rw [arcForm_arcExt] at hz
  rw [Finset.sum_mul, map_sum, Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) hz
  by_cases hk : idx μ rl = k.val + 1
  · have hne : idx μ rl ≠ 0 := by omega
    have hlt : idx μ rl - 1 < cap rl := by have := k.isLt; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk), facL_main idx cap τ μ rl hne hlt]
    have hk' : (⟨idx μ rl - 1, hlt⟩ : Fin (cap rl)) = k := Fin.ext (by simp only; omega)
    rw [hk', Pi.single_eq_same, mul_comm ((τ ^ (-(pre idx μ rl : ℤ))) y), trace_mul_zpow_neg]
  · have hfac : facL idx cap τ μ rl (Pi.single (Sum.inl k) y) = 0 := by
      by_cases h : idx μ rl = 0
      · rw [facL_aux idx cap τ μ rl h]; simp
      · by_cases h' : idx μ rl - 1 < cap rl
        · rw [facL_main idx cap τ μ rl h h']
          have hk' : (⟨idx μ rl - 1, h'⟩ : Fin (cap rl)) ≠ k := fun he => hk (by
            have := congrArg Fin.val he; simp only at this; omega)
          simp [hk']
        · simp [facL, h, h']
    rw [hfac, zero_mul, map_zero]
    simp [hk]

end ArcEquations

end TensorRanksII
