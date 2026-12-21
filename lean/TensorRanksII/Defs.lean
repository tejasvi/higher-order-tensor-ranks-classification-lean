/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Order-`d` tensors: slice rank, zero sets, analytic rank, Lovett's inequality

Foundations for the Lean formalization of *Higher-Order Slice-Rank Stability, Weighted G-Stable
Rank Rounding, Non-Commutative Rank, and Complete Classification of Geometric Rank ≤ 3 Tensors*
(`main.tex` §1, lines 83–89).

An order-`d` tensor over `F` is a coefficient array `T : (∀ r : Fin d, J r) → F`, where the finite
type `J r` indexes the coordinates of mode `r`.

* `HasSliceDecomp T n`, `sliceRank T`: `T` is a sum of `n` slices, each a linear form in one mode
  times a `(d-1)`-linear form in the other modes (`main.tex` line 85). Decompositions are stored
  sorted by mode: `k r` slices in mode `r`, `∑ r, k r = n`.
* `sliceRank_le_of_cover`: a coordinate cover `C r ⊆ J r` of the support bounds the slice rank.
* `baseChange`, `sliceRank_baseChange_le`: `SR_E(T_E) ≤ SR_F(T)`.
* `zeroSet r0 T`, `analyticRank r0 T`: over a finite field, contracting the mode `r0`,
  `Z_T(F) = {x = (x_s)_{s ≠ r0} : T(x, ·) ≡ 0}` and `AR_F(T) = ∑_{s ≠ r0} |J s| - log_q #Z_T(F)`
  (`main.tex` line 87).
* `analyticRank_le_sliceRank`: Lovett's inequality `AR_F(T) ≤ SR_F(T)` for every `d ≥ 2`, proved
  here from scratch by a kernel-counting argument (no external hypothesis).
* `coeffTensor`, `card_zeroSet_coeffTensor`: the coefficient tensor of an `F`-multilinear form in
  chosen bases, and the identification of its zero set with the form-level zero set.
-/

open scoped BigOperators

namespace TensorRanksII

section SliceRank

variable {d : ℕ} {J : Fin d → Type*}

/-- An order-`d` tensor over `F` with coordinate index type `J r` in mode `r` (coefficient array). -/
abbrev TensorD (F : Type*) (J : Fin d → Type*) := (∀ r, J r) → F

variable {F : Type*} [CommRing F] [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]

/-- `T` is a sum of `n` slices, sorted by mode: `k r` slices in mode `r`, the `l`-th one being
`i ↦ v r l (i r) * W r l i`, where `W r l` does not depend on the mode-`r` index. -/
def HasSliceDecomp (T : TensorD F J) (n : ℕ) : Prop :=
  ∃ (k : Fin d → ℕ) (v : ∀ r, Fin (k r) → J r → F) (W : ∀ r, Fin (k r) → TensorD F J),
    ∑ r, k r = n ∧
    (∀ r l (i j : ∀ s, J s), (∀ s, s ≠ r → i s = j s) → W r l i = W r l j) ∧
    ∀ i, T i = ∑ r, ∑ l, v r l (i r) * W r l i

/-- The slice rank `SR_F(T)`: the least length of a slice decomposition. -/
noncomputable def sliceRank (T : TensorD F J) : ℕ := sInf {n | HasSliceDecomp T n}

omit [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] in
lemma sliceRank_le_of_decomp {T : TensorD F J} {n : ℕ} (h : HasSliceDecomp T n) :
    sliceRank T ≤ n := Nat.sInf_le h

omit [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] in
/-- A decomposition indexed by finsets `s r` of slices in each mode `r` has length `∑ r, |s r|`. -/
lemma hasSliceDecomp_of_sum {β : Fin d → Type*} (s : ∀ r, Finset (β r))
    (v : ∀ r, β r → J r → F) (W : ∀ r, β r → TensorD F J)
    (hW : ∀ r α (i j : ∀ s, J s), (∀ s', s' ≠ r → i s' = j s') → W r α i = W r α j)
    (T : TensorD F J) (hT : ∀ i, T i = ∑ r, ∑ α ∈ s r, v r α (i r) * W r α i) :
    HasSliceDecomp T (∑ r, (s r).card) := by
  refine ⟨fun r => (s r).card, fun r l => v r ((s r).equivFin.symm l).1,
    fun r l => W r ((s r).equivFin.symm l).1, rfl, fun r l i j h => hW r _ i j h, fun i => ?_⟩
  rw [hT i]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_coe_sort (s r)]
  exact (Equiv.sum_comp (s r).equivFin.symm (fun x => v r x.1 (i r) * W r x.1 i)).symm

omit [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] in
lemma sliceRank_le_of_sum {β : Fin d → Type*} (s : ∀ r, Finset (β r))
    (v : ∀ r, β r → J r → F) (W : ∀ r, β r → TensorD F J)
    (hW : ∀ r α (i j : ∀ s, J s), (∀ s', s' ≠ r → i s' = j s') → W r α i = W r α j)
    (T : TensorD F J) (hT : ∀ i, T i = ∑ r, ∑ α ∈ s r, v r α (i r) * W r α i) :
    sliceRank T ≤ ∑ r, (s r).card :=
  sliceRank_le_of_decomp (hasSliceDecomp_of_sum s v W hW T hT)

/-- Every tensor of order `d ≥ 1` has a slice decomposition. -/
lemma hasSliceDecomp_exists [NeZero d] (T : TensorD F J) : ∃ n, HasSliceDecomp T n := by
  classical
  refine ⟨_, hasSliceDecomp_of_sum (β := fun _ => ∀ r, J r) (fun _ => Finset.univ)
    (fun r c a => if a = c r then 1 else 0)
    (fun r c i => if r = 0 ∧ (∀ s, s ≠ r → i s = c s) then T c else 0) ?_ T ?_⟩
  · intro r c i j h
    have hiff : (∀ s, s ≠ r → i s = c s) ↔ (∀ s, s ≠ r → j s = c s) :=
      ⟨fun hi s hs => (h s hs).symm.trans (hi s hs), fun hj s hs => (h s hs).trans (hj s hs)⟩
    simp only [hiff]
  · intro i
    rw [Finset.sum_eq_single (0 : Fin d)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hc
        by_cases h0 : i 0 = c 0
        · have hrest : ¬ ∀ s, s ≠ 0 → i s = c s := by
            intro hrest; apply hc; funext s
            by_cases hs : s = 0
            · rw [hs]; exact h0.symm
            · exact (hrest s hs).symm
          simp [hrest]
        · simp [h0]
      · simp
    · intro r _ hr; simp [hr]
    · simp

lemma hasSliceDecomp_sliceRank [NeZero d] (T : TensorD F J) : HasSliceDecomp T (sliceRank T) :=
  Nat.sInf_mem (hasSliceDecomp_exists T)

/-- Base change of coefficients along a ring homomorphism `φ : F → E`. -/
def baseChange {E : Type*} [CommRing E] (φ : F →+* E) (T : TensorD F J) : TensorD E J :=
  fun i => φ (T i)

/-- `SR_E(T_E) ≤ SR_F(T)`. -/
lemma sliceRank_baseChange_le [NeZero d] {E : Type*} [CommRing E] (φ : F →+* E)
    (T : TensorD F J) : sliceRank (baseChange φ T) ≤ sliceRank T := by
  obtain ⟨k, v, W, hk, hW, hT⟩ := hasSliceDecomp_sliceRank T
  refine sliceRank_le_of_decomp ⟨k, fun r l a => φ (v r l a), fun r l i => φ (W r l i), hk,
    fun r l i j h => congrArg φ (hW r l i j h), fun i => ?_⟩
  simp only [baseChange, hT i, map_sum, map_mul]

omit [∀ r, Fintype (J r)] in
/-- Coordinate-cover bound: if `T i = 0` whenever `i r ∉ C r` for every mode `r`, then
`SR_F(T) ≤ ∑ r, |C r|`. -/
theorem sliceRank_le_of_cover (C : ∀ r, Finset (J r)) (T : TensorD F J)
    (hT : ∀ i, (∀ r, i r ∉ C r) → T i = 0) : sliceRank T ≤ ∑ r, (C r).card := by
  classical
  refine sliceRank_le_of_sum (β := J) C (fun r c a => if a = c then 1 else 0)
    (fun r c i => if (∀ r', r' < r → i r' ∉ C r') then T (Function.update i r c) else 0) ?_ T ?_
  · intro r c i j h
    have hiff : (∀ r', r' < r → i r' ∉ C r') ↔ (∀ r', r' < r → j r' ∉ C r') := by
      constructor
      · intro hi r' hr'; rw [← h r' (ne_of_lt hr')]; exact hi r' hr'
      · intro hj r' hr'; rw [h r' (ne_of_lt hr')]; exact hj r' hr'
    have hupd : Function.update i r c = Function.update j r c := by
      funext s
      by_cases hs : s = r
      · subst hs; simp
      · rw [Function.update_of_ne hs, Function.update_of_ne hs]; exact h s hs
    simp only [hiff, hupd]
  · intro i
    -- every term with `i r ≠ c` vanishes; the remaining terms are indicator-weighted copies of `T i`
    have hterm : ∀ r, (∑ c ∈ C r, (if i r = c then (1 : F) else 0) *
        (if (∀ r', r' < r → i r' ∉ C r') then T (Function.update i r c) else 0)) =
        if (i r ∈ C r ∧ ∀ r', r' < r → i r' ∉ C r') then T i else 0 := by
      intro r
      by_cases hmem : i r ∈ C r
      · rw [Finset.sum_eq_single (i r)]
        · simp [hmem, Function.update_eq_self]
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · simp [hmem]
        · intro c hc
          have : i r ≠ c := fun h => hmem (h ▸ hc)
          simp [this]
    simp_rw [hterm]
    by_cases hex : ∃ r, i r ∈ C r
    · let P : Finset (Fin d) := Finset.univ.filter fun r => i r ∈ C r
      have hP : P.Nonempty := by
        obtain ⟨r, hr⟩ := hex; exact ⟨r, by simp [P, hr]⟩
      set r₁ := P.min' hP
      have hr₁mem : i r₁ ∈ C r₁ := by
        have := P.min'_mem hP; simpa [P] using this
      have hr₁min : ∀ r', r' < r₁ → i r' ∉ C r' := by
        intro r' hr' hmem
        have : r₁ ≤ r' := P.min'_le r' (by simp [P, hmem])
        exact absurd hr' (not_lt.mpr this)
      rw [Finset.sum_eq_single r₁]
      · exact (ite_eq_left_of_eq_true _ _ (eq_true ⟨hr₁mem, hr₁min⟩)).symm
      · intro r _ hr
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · have : i r ∉ C r := hr₁min r hlt
          simp [this]
        · have : ¬ (∀ r', r' < r → i r' ∉ C r') := fun h => h r₁ hgt hr₁mem
          simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hex
      rw [hT i hex]
      refine (Finset.sum_eq_zero fun r _ => ?_).symm
      simp [hex r]

end SliceRank

section PtDef

variable {d : ℕ}

/-- Input points for the zero set with contracted mode `r0`: one vector `x s : J s → F` for every
mode `s ≠ r0`. -/
abbrev Pt (F : Type*) (J : Fin d → Type*) (r0 : Fin d) := ∀ s : {s : Fin d // s ≠ r0}, J s.1 → F

end PtDef

section Helpers

variable {d : ℕ} {J : Fin d → Type*} {F : Type*} [CommRing F]

/-- Product over all modes splits off the mode `r`. -/
lemma prod_split (r : Fin d) (y : ∀ r, J r → F) (i : ∀ s, J s) :
    ∏ r', y r' (i r') = y r (i r) * ∏ r' ∈ Finset.univ.erase r, y r' (i r') :=
  (Finset.mul_prod_erase Finset.univ (fun r' => y r' (i r')) (Finset.mem_univ r)).symm

variable [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]

/-- Splitting a sum over multi-indices at the mode `r`, when the summand is a function of `i r`
times a function independent of `i r`. -/
lemma sum_mul_indep (r : Fin d) (a0 : J r) (h : J r → F) (g : TensorD F J)
    (hg : ∀ i j : ∀ s, J s, (∀ s, s ≠ r → i s = j s) → g i = g j) :
    ∑ i, h (i r) * g i = (∑ a, h a) * ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r = a0), g i := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun i : ∀ s, J s => i r), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r = a), h (i r) * g i
      = ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r = a), h a * g i :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = h a * ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r = a), g i := by
        rw [Finset.mul_sum]
    _ = h a * ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r = a0), g i := by
        congr 1
        refine Finset.sum_nbij' (fun i => Function.update i r a0) (fun i => Function.update i r a)
          ?_ ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro i _; simp
        · intro i hi
          have hia : i r = a := (Finset.mem_filter.mp hi).2
          funext s
          by_cases hs : s = r
          · rw [hs]; simp [hia]
          · simp [Function.update_of_ne hs]
        · intro i hi
          have hia : i r = a0 := (Finset.mem_filter.mp hi).2
          funext s
          by_cases hs : s = r
          · rw [hs]; simp [hia]
          · simp [Function.update_of_ne hs]
        · intro i _
          refine hg _ _ fun s hs => ?_
          rw [Function.update_of_ne hs]

end Helpers

section AnalyticRank

variable {d : ℕ} {J : Fin d → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluation of the multilinear form of `T` at `y = (y r)_r`: `∑ i, T i ∏ r, y r (i r)`. -/
def evalD (T : TensorD F J) (y : ∀ r, J r → F) : F := ∑ i, T i * ∏ r, y r (i r)

/-- `y` extends the input point `x` (it agrees with `x` in every mode `s ≠ r0`). -/
def Extends {r0 : Fin d} (x : Pt F J r0) (y : ∀ r, J r → F) : Prop :=
  ∀ s (hs : s ≠ r0), y s = x ⟨s, hs⟩

/-- The zero set `Z_T(F) = {x : T(x, ·) ≡ 0}`, contracting the mode `r0`: the points `x` at which the
form of `T` vanishes for every value of the mode-`r0` argument. -/
noncomputable def zeroSet (r0 : Fin d) (T : TensorD F J) : Finset (Pt F J r0) := by
  classical
  exact Finset.univ.filter fun x => ∀ y, Extends x y → evalD T y = 0

/-- Analytic rank `AR_F(T) = ∑_{s ≠ r0} |J s| - log_q #Z_T(F)` over a finite field of size `q`. -/
noncomputable def analyticRank (r0 : Fin d) (T : TensorD F J) : ℝ :=
  ((∑ s : {s : Fin d // s ≠ r0}, Fintype.card (J s.1) : ℕ) : ℝ) -
    Real.log ((zeroSet r0 T).card : ℝ) / Real.log (Fintype.card F : ℝ)

lemma mem_zeroSet {r0 : Fin d} {T : TensorD F J} {x : Pt F J r0} :
    x ∈ zeroSet r0 T ↔ ∀ y, Extends x y → evalD T y = 0 := by
  classical
  unfold zeroSet; simp

lemma exists_ne_of_two_le (hd : 2 ≤ d) (r0 : Fin d) : ∃ s : Fin d, s ≠ r0 := by
  by_cases h : r0.val = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩

lemma zero_mem_zeroSet (hd : 2 ≤ d) (r0 : Fin d) (T : TensorD F J) : 0 ∈ zeroSet r0 T := by
  rw [mem_zeroSet]
  intro y hy
  obtain ⟨s, hs⟩ := exists_ne_of_two_le hd r0
  unfold evalD
  refine Finset.sum_eq_zero fun i _ => ?_
  have hys : y s = 0 := by rw [hy s hs]; rfl
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hys]; rfl), mul_zero]

lemma zeroSet_card_pos (hd : 2 ≤ d) (r0 : Fin d) (T : TensorD F J) : 0 < (zeroSet r0 T).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_zeroSet hd r0 T⟩

/-- Elementary lower bound on `#Z_T(F)` from a slice decomposition of length `n` (`d ≥ 2`):
`q^{∑_{s ≠ r0} |J s|} ≤ q^n · #Z_T(F)`. -/
theorem card_zeroSet_ge_of_decomp (hd : 2 ≤ d) (r0 : Fin d) (T : TensorD F J) {n : ℕ}
    (hdec : HasSliceDecomp T n) :
    (Fintype.card F) ^ (∑ s : {s : Fin d // s ≠ r0}, Fintype.card (J s.1)) ≤
      (Fintype.card F) ^ n * (zeroSet r0 T).card := by
  classical
  obtain ⟨k, v, W, hk, hW, hT⟩ := hdec
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  -- trivial case: there is no multi-index at all
  by_cases hemp : IsEmpty (∀ s, J s)
  · have hall : zeroSet r0 T = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true, mem_zeroSet]
      intro y _
      unfold evalD
      exact Finset.sum_eq_zero fun i _ => (hemp.false i).elim
    rw [hall, Finset.card_univ, Fintype.card_pi]
    have : ∏ s : {s : Fin d // s ≠ r0}, Fintype.card (J s.1 → F) =
        (Fintype.card F) ^ (∑ s : {s : Fin d // s ≠ r0}, Fintype.card (J s.1)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [Fintype.card_fun]
    rw [this]
    exact Nat.le_mul_of_pos_left _ (pow_pos hq_pos n)
  rw [not_isEmpty_iff] at hemp
  obtain ⟨i0⟩ := hemp
  obtain ⟨s₀, hs₀⟩ := exists_ne_of_two_le hd r0
  let sst : {s : Fin d // s ≠ r0} := ⟨s₀, hs₀⟩
  -- mode-`s` linear constraints from the slices in mode `s ≠ r0`
  let φ : ∀ s : {s : Fin d // s ≠ r0}, (J s.1 → F) →ₗ[F] (Fin (k s.1) → F) := fun s =>
    { toFun := fun u l => ∑ a, v s.1 l a * u a
      map_add' := fun u₁ u₂ => by ext l; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring }
  let Ks : ∀ s : {s : Fin d // s ≠ r0}, Submodule F (J s.1 → F) := fun s => LinearMap.ker (φ s)
  -- the mode-`r0` slices give multilinear constraints `G l x = 0`
  let G : Fin (k r0) → Pt F J r0 → F := fun l x =>
    ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r0 = i0 r0),
      W r0 l i * ∏ s : {s : Fin d // s ≠ r0}, x s (i s.1)
  -- membership criterion
  have hmem : ∀ x : Pt F J r0, (∀ s, x s ∈ Ks s) → (∀ l, G l x = 0) → x ∈ zeroSet r0 T := by
    intro x hx hG
    rw [mem_zeroSet]
    intro y hy
    have hfac : ∀ r (l : Fin (k r)), ∑ i, v r l (i r) * W r l i * ∏ r', y r' (i r') =
        (∑ a, v r l a * y r a) * ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r = i0 r),
          W r l i * ∏ r' ∈ Finset.univ.erase r, y r' (i r') := by
      intro r l
      have h1 : ∑ i, v r l (i r) * W r l i * ∏ r', y r' (i r') =
          ∑ i, (v r l (i r) * y r (i r)) *
            (W r l i * ∏ r' ∈ Finset.univ.erase r, y r' (i r')) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [prod_split r y i]; ring
      rw [h1]
      refine sum_mul_indep r (i0 r) (fun a => v r l a * y r a)
        (fun i => W r l i * ∏ r' ∈ Finset.univ.erase r, y r' (i r')) ?_
      intro i j hij
      show W r l i * ∏ r' ∈ Finset.univ.erase r, y r' (i r') =
        W r l j * ∏ r' ∈ Finset.univ.erase r, y r' (j r')
      rw [hW r l i j hij]
      congr 1
      refine Finset.prod_congr rfl fun r' hr' => ?_
      rw [hij r' (Finset.ne_of_mem_erase hr')]
    have hterm0 : ∀ l : Fin (k r0), ∑ i, v r0 l (i r0) * W r0 l i * ∏ r', y r' (i r') = 0 := by
      intro l
      rw [hfac r0 l]
      have hGx : (∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r0 = i0 r0),
          W r0 l i * ∏ r' ∈ Finset.univ.erase r0, y r' (i r')) = G l x := by
        simp only [G]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.prod_subtype (Finset.univ.erase r0) (p := fun s => s ≠ r0) (fun s => by simp)]
        refine Finset.prod_congr rfl fun s _ => ?_
        show y s.1 (i s.1) = x s (i s.1)
        rw [hy s.1 s.2]
      rw [hGx, hG l, mul_zero]
    have htermr : ∀ r (hr : r ≠ r0) (l : Fin (k r)),
        ∑ i, v r l (i r) * W r l i * ∏ r', y r' (i r') = 0 := by
      intro r hr l
      rw [hfac r l]
      have hxr : (∑ a, v r l a * y r a) = φ ⟨r, hr⟩ (x ⟨r, hr⟩) l := by
        rw [hy r hr]; rfl
      have h0 : φ ⟨r, hr⟩ (x ⟨r, hr⟩) = 0 := LinearMap.mem_ker.mp (hx ⟨r, hr⟩)
      rw [hxr, h0, Pi.zero_apply, zero_mul]
    unfold evalD
    simp_rw [hT, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hr : r = r0
    · subst hr; exact hterm0 l
    · exact htermr r hr l
  -- the `s₀`-component of the constraints is linear for fixed other components
  let P : Pt F J r0 → (∀ s, J s) → F := fun x i => ∏ s ∈ Finset.univ.erase sst, x s (i s.1)
  let ψ : Pt F J r0 → (J s₀ → F) →ₗ[F] (Fin (k r0) → F) := fun x =>
    { toFun := fun u l => ∑ i ∈ Finset.univ.filter (fun i : ∀ s, J s => i r0 = i0 r0),
        W r0 l i * (u (i s₀) * P x i)
      map_add' := fun u₁ u₂ => by
        ext l
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      map_smul' := fun c u => by
        ext l
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hGψ : ∀ x u l, G l (Function.update x sst u) = ψ x u l := by
    intro x u l
    simp only [G, ψ, P, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sst), Function.update_self]
    congr 2
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  -- combined constraint map on the `s₀`-component
  let Θ : Pt F J r0 → (J s₀ → F) →ₗ[F] ((Fin (k s₀) → F) × (Fin (k r0) → F)) := fun x =>
    LinearMap.prod (φ sst) (ψ x)
  have hΘ_dim : ∀ x, Fintype.card (J s₀) ≤
      Module.finrank F (LinearMap.ker (Θ x)) + (k s₀ + k r0) := fun x => by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Θ x)
    have hdom : Module.finrank F (J s₀ → F) = Fintype.card (J s₀) :=
      Module.finrank_fintype_fun_eq_card F
    have hcod : Module.finrank F (LinearMap.range (Θ x)) ≤ k s₀ + k r0 := by
      calc Module.finrank F (LinearMap.range (Θ x))
          ≤ Module.finrank F ((Fin (k s₀) → F) × (Fin (k r0) → F)) := Submodule.finrank_le _
        _ = k s₀ + k r0 := by
          rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  have hKs_dim : ∀ s, Fintype.card (J s.1) ≤ Module.finrank F (Ks s) + k s.1 := fun s => by
    have hrn := LinearMap.finrank_range_add_finrank_ker (φ s)
    have hdom : Module.finrank F (J s.1 → F) = Fintype.card (J s.1) :=
      Module.finrank_fintype_fun_eq_card F
    have hcod : Module.finrank F (LinearMap.range (φ s)) ≤ k s.1 := by
      calc Module.finrank F (LinearMap.range (φ s))
          ≤ Module.finrank F (Fin (k s.1) → F) := Submodule.finrank_le _
        _ = k s.1 := Module.finrank_fin_fun F
    change Fintype.card (J s.1) ≤ Module.finrank F (LinearMap.ker (φ s)) + k s.1
    omega
  -- the box `Y0` of outer points and the fibers over it
  let Kfin : ∀ s : {s : Fin d // s ≠ r0}, Finset (J s.1 → F) := fun s =>
    if s = sst then {0} else Finset.univ.filter (fun u => u ∈ Ks s)
  let Y0 : Finset (Pt F J r0) := Fintype.piFinset Kfin
  let fib : Pt F J r0 → Finset (Pt F J r0) := fun y =>
    (Finset.univ.filter (fun u : J s₀ → F => u ∈ LinearMap.ker (Θ y))).image
      (fun u => Function.update y sst u)
  have hfib_sub : ∀ y ∈ Y0, fib y ⊆ zeroSet r0 T := by
    intro y hy z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have hu' : u ∈ LinearMap.ker (Θ y) := (Finset.mem_filter.mp hu).2
    have huK : φ sst u = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hu')
    have huG : ψ y u = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hu')
    refine hmem _ (fun s => ?_) (fun l => ?_)
    · by_cases hs : s = sst
      · rw [hs, Function.update_self]; exact LinearMap.mem_ker.mpr huK
      · rw [Function.update_of_ne hs]
        have hys := Fintype.mem_piFinset.mp hy s
        simp only [Kfin, hs, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hys
        exact hys
    · rw [hGψ, huG, Pi.zero_apply]
  have hfib_card : ∀ y, (fib y).card =
      (Fintype.card F) ^ Module.finrank F (LinearMap.ker (Θ y)) := fun y => by
    rw [Finset.card_image_of_injective]
    · rw [← Fintype.card_subtype]
      exact (Fintype.card_congr (Equiv.refl _)).trans
        (Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (Θ y)))
    · intro u₁ u₂ h
      have := congrFun h sst
      simpa using this
  have h0Y : ∀ y ∈ Y0, y sst = 0 := fun y hy => by
    have := Fintype.mem_piFinset.mp hy sst
    simpa [Kfin] using this
  have hdisj : (Y0 : Set (Pt F J r0)).PairwiseDisjoint fib := by
    intro y₁ hy₁ y₂ hy₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨u₂, _, h⟩ := Finset.mem_image.mp hz₂
    funext s
    by_cases hs : s = sst
    · rw [hs, h0Y _ hy₁, h0Y _ hy₂]
    · have := congrFun h s
      rw [Function.update_of_ne hs, Function.update_of_ne hs] at this
      exact this.symm
  have hZ : ∑ y ∈ Y0, (fib y).card ≤ (zeroSet r0 T).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr hfib_sub)
  -- cardinality of the box
  have hKcard : ∀ s, (Finset.univ.filter (fun u => u ∈ Ks s)).card =
      (Fintype.card F) ^ Module.finrank F (Ks s) := fun s => by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (Equiv.refl _)).trans
      (Module.card_eq_pow_finrank (K := F) (V := Ks s))
  have hY0 : Y0.card = ∏ s ∈ Finset.univ.erase sst,
      (Finset.univ.filter (fun u => u ∈ Ks s)).card := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sst)]
    have h1 : (Kfin sst).card = 1 := by simp [Kfin]
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun s hs => ?_
    simp [Kfin, Finset.ne_of_mem_erase hs]
  -- final count
  have hsum_split : (∑ s : {s : Fin d // s ≠ r0}, Fintype.card (J s.1)) =
      Fintype.card (J s₀) + ∑ s ∈ Finset.univ.erase sst, Fintype.card (J s.1) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sst)).symm
  have hk_split : n = (k s₀ + k r0) + ∑ s ∈ Finset.univ.erase sst, k s.1 := by
    rw [← hk]
    have h1 : ∑ r, k r = k r0 + ∑ r ∈ Finset.univ.erase r0, k r :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)).symm
    have h2 : ∑ r ∈ Finset.univ.erase r0, k r = ∑ s : {s : Fin d // s ≠ r0}, k s.1 :=
      Finset.sum_subtype (Finset.univ.erase r0) (p := fun s => s ≠ r0) (fun s => by simp) _
    have h3 : ∑ s : {s : Fin d // s ≠ r0}, k s.1 =
        k s₀ + ∑ s ∈ Finset.univ.erase sst, k s.1 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sst)).symm
    rw [h1, h2, h3]; ring
  have hbox : (Fintype.card F) ^ (∑ s ∈ Finset.univ.erase sst, Fintype.card (J s.1)) ≤
      (Fintype.card F) ^ (∑ s ∈ Finset.univ.erase sst, k s.1) * Y0.card := by
    rw [hY0, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun s _ => ?_
    rw [hKcard s, ← pow_add]
    exact Nat.pow_le_pow_right hq_pos (by have := hKs_dim s; omega)
  calc (Fintype.card F) ^ (∑ s : {s : Fin d // s ≠ r0}, Fintype.card (J s.1))
      = (Fintype.card F) ^ Fintype.card (J s₀) *
          (Fintype.card F) ^ (∑ s ∈ Finset.univ.erase sst, Fintype.card (J s.1)) := by
        rw [hsum_split, pow_add]
    _ ≤ (Fintype.card F) ^ Fintype.card (J s₀) *
          ((Fintype.card F) ^ (∑ s ∈ Finset.univ.erase sst, k s.1) * Y0.card) :=
        Nat.mul_le_mul_left _ hbox
    _ = (Fintype.card F) ^ (∑ s ∈ Finset.univ.erase sst, k s.1) *
          ∑ _y ∈ Y0, (Fintype.card F) ^ Fintype.card (J s₀) := by
        rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ (Fintype.card F) ^ (∑ s ∈ Finset.univ.erase sst, k s.1) *
          ∑ y ∈ Y0, (Fintype.card F) ^ (k s₀ + k r0) * (fib y).card := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun y _ => ?_)
        rw [hfib_card y, ← pow_add]
        exact Nat.pow_le_pow_right hq_pos (by have := hΘ_dim y; omega)
    _ = (Fintype.card F) ^ n * ∑ y ∈ Y0, (fib y).card := by
        rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, hk_split]; ring_nf
    _ ≤ (Fintype.card F) ^ n * (zeroSet r0 T).card := Nat.mul_le_mul_left _ hZ

/-- **Lovett's inequality** `AR_F(T) ≤ SR_F(T)` (`main.tex` line 89, [Lov19]) for every order
`d ≥ 2`, every contracted mode `r0`, and every finite field `F`, proved from scratch. -/
theorem analyticRank_le_sliceRank (hd : 2 ≤ d) (r0 : Fin d) (T : TensorD F J) :
    analyticRank r0 T ≤ (sliceRank T : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  have hcard_ge := card_zeroSet_ge_of_decomp hd r0 T (hasSliceDecomp_sliceRank T)
  set N := ∑ s : {s : Fin d // s ≠ r0}, Fintype.card (J s.1)
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hz_pos : (0 : ℝ) < ((zeroSet r0 T).card : ℝ) := by exact_mod_cast zeroSet_card_pos hd r0 T
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hreal : ((Fintype.card F : ℝ)) ^ N ≤
      ((Fintype.card F : ℝ)) ^ (sliceRank T) * ((zeroSet r0 T).card : ℝ) := by
    exact_mod_cast hcard_ge
  have hlog := Real.log_le_log (pow_pos hq_pos N) hreal
  rw [Real.log_pow, Real.log_mul (pow_pos hq_pos _).ne' hz_pos.ne', Real.log_pow] at hlog
  unfold analyticRank
  have h1 : (N : ℝ) * Real.log (Fintype.card F : ℝ) - Real.log ((zeroSet r0 T).card : ℝ) ≤
      (sliceRank T : ℝ) * Real.log (Fintype.card F : ℝ) := by linarith
  have h2 := (div_le_iff₀ hlogq_pos).mpr h1
  rw [sub_div, mul_div_cancel_right₀ _ hlogq_pos.ne'] at h2
  exact h2

end AnalyticRank

section FormBridge

variable {d : ℕ} {J : Fin d → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
variable {F : Type*} [Field F]
variable {V : Fin d → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module F (V r)]

/-- The coefficient tensor of an `F`-multilinear form `f` in bases `b r` of the spaces `V r`. -/
noncomputable def coeffTensor (f : MultilinearMap F V F) (b : ∀ r, Module.Basis (J r) F (V r)) : TensorD F J :=
  fun i => f (fun r => b r (i r))

omit [∀ r, DecidableEq (J r)] in
lemma evalD_coeffTensor [Fintype F] [DecidableEq F] (f : MultilinearMap F V F)
    (b : ∀ r, Module.Basis (J r) F (V r)) (y : ∀ r, J r → F) :
    evalD (coeffTensor f b) y = f (fun r => ∑ j, y r j • b r j) := by
  rw [MultilinearMap.map_sum]
  unfold evalD coeffTensor
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

variable [Fintype F] [DecidableEq F] [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]

/-- The form-level zero set: points `v = (v s)_{s ≠ r0}` such that `f` vanishes at every full point
extending `v`. -/
noncomputable def formZeroSet (f : MultilinearMap F V F) (r0 : Fin d) :
    Finset (∀ s : {s : Fin d // s ≠ r0}, V s.1) := by
  classical
  exact Finset.univ.filter fun v =>
    ∀ w : ∀ r, V r, (∀ s (hs : s ≠ r0), w s = v ⟨s, hs⟩) → f w = 0

/-- The zero set of the coefficient tensor of `f` is in bijection with the form-level zero set. -/
theorem card_zeroSet_coeffTensor (f : MultilinearMap F V F) (b : ∀ r, Module.Basis (J r) F (V r))
    (r0 : Fin d) : (zeroSet r0 (coeffTensor f b)).card = (formZeroSet f r0).card := by
  classical
  let e : Pt F J r0 → ∀ s : {s : Fin d // s ≠ r0}, V s.1 := fun x s => ∑ j, x s j • b s.1 j
  have he_inj : Function.Injective e := by
    intro x₁ x₂ h
    funext s j
    have hs := congrFun h s
    have := congrArg (fun w => (b s.1).repr w j) hs
    simpa [e, map_sum, LinearEquiv.map_smul, Finsupp.single_apply] using this
  refine Finset.card_nbij e ?_ (fun x₁ _ x₂ _ h => he_inj h) ?_
  · intro x hx
    rw [Finset.mem_coe, mem_zeroSet] at hx
    simp only [formZeroSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    intro w hw
    let y : ∀ r, J r → F := fun r j => (b r).repr (w r) j
    have hyext : Extends x y := by
      intro s hs
      funext j
      simp only [y, hw s hs, e, Module.Basis.repr_sum_self]
    have := hx y hyext
    rw [evalD_coeffTensor] at this
    have hw' : (fun r => ∑ j, y r j • b r j) = w := by
      funext r; exact (b r).sum_repr (w r)
    rwa [hw'] at this
  · intro v hv
    simp only [formZeroSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    let x : Pt F J r0 := fun s j => (b s.1).repr (v s) j
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_zeroSet]
      intro y hy
      rw [evalD_coeffTensor]
      refine hv _ fun s hs => ?_
      show ∑ j, y s j • b s j = v ⟨s, hs⟩
      rw [hy s hs]
      exact (b s).sum_repr (v ⟨s, hs⟩)
    · funext s; exact (b s.1).sum_repr (v s)

end FormBridge

end TensorRanksII
