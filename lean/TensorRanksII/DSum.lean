/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Cor13

/-!
# Direct sums and identity tensors of order `d` (`main.tex` line 397)

Infrastructure for Corollary 1.3(2).

* `matAct`: the action of rectangular matrices `g_r : J'_r × J_r` on order-`d` tensors; it preserves
  slice decompositions with given mode counts (`hasSliceDecompCounts_matAct`).
* `dsum T₁ T₂`: the direct sum on `J₁ r ⊕ J₂ r`; slice counts add (`hasSliceDecompCounts_dsum`),
  zero sets multiply (`card_zeroSet_dsum`), so analytic rank is additive (`analyticRank_dsum`).
* `idD F d N`: the identity tensor `I_N = ∑_{j < N} e_j^{⊗ d}`; it has a slice decomposition with any
  mode counts summing to `N` (`hasSliceDecompCounts_idD`), and, for `d ≥ 2`,
  `AR_E(I_N) ≥ N - N log(d - 1)/log |E|` over every finite field `E` (`analyticRank_idD_ge`).
-/

open scoped BigOperators

namespace TensorRanksII

section Counts

variable {d : ℕ} {J : Fin d → Type*} {E : Type*} [CommRing E]

/-- A slice decomposition indexed by finsets `P r` gives one with counts `|P r|`. -/
lemma hasSliceDecompCounts_of_finset {β : Fin d → Type*} (P : ∀ r, Finset (β r))
    (v : ∀ r, β r → J r → E) (W : ∀ r, β r → TensorD E J)
    (hW : ∀ r l (i j : ∀ s, J s), (∀ s, s ≠ r → i s = j s) → W r l i = W r l j)
    (X : TensorD E J) (hX : ∀ i, X i = ∑ r, ∑ l ∈ P r, v r l (i r) * W r l i) :
    HasSliceDecompCounts X (fun r => (P r).card) := by
  classical
  refine ⟨fun r l => v r ((P r).equivFin.symm l).1, fun r l => W r ((P r).equivFin.symm l).1,
    fun r l i j h => hW r _ i j h, fun i => ?_⟩
  rw [hX i]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_coe_sort (P r)]
  exact Fintype.sum_equiv (P r).equivFin _ _ fun x => by simp only [Equiv.symm_apply_apply]

/-- Base change of a slice decomposition. -/
lemma hasSliceDecompCounts_baseChange {E' : Type*} [CommRing E'] (φ : E →+* E') {X : TensorD E J}
    {s : Fin d → ℕ} (h : HasSliceDecompCounts X s) : HasSliceDecompCounts (baseChange φ X) s := by
  obtain ⟨v, W, hW, hX⟩ := h
  exact ⟨fun r l a => φ (v r l a), fun r l i => φ (W r l i),
    fun r l i j hij => congrArg φ (hW r l i j hij),
    fun i => by simp only [baseChange, hX i, map_sum, map_mul]⟩

/-- Counts add under sums of tensors. -/
lemma hasSliceDecompCounts_add {X Y : TensorD E J} {s t : Fin d → ℕ}
    (hX : HasSliceDecompCounts X s) (hY : HasSliceDecompCounts Y t) :
    HasSliceDecompCounts (X + Y) (fun r => s r + t r) := by
  obtain ⟨v, W, hW, hXe⟩ := hX
  obtain ⟨v', W', hW', hYe⟩ := hY
  refine ⟨fun r l => Fin.addCases (v r) (v' r) l, fun r l => Fin.addCases (W r) (W' r) l, ?_, ?_⟩
  · intro r l i j h
    induction l using Fin.addCases with
    | left l => simp only [Fin.addCases_left]; exact hW r l i j h
    | right l => simp only [Fin.addCases_right]; exact hW' r l i j h
  · intro i
    rw [Pi.add_apply, hXe i, hYe i, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

end Counts

section MatAct

variable {d : ℕ} {J J' : Fin d → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  [∀ r, Fintype (J' r)] [∀ r, DecidableEq (J' r)]
variable {F : Type*} [CommRing F]

/-- The action of rectangular matrices: `(g · T)(i) = ∑_a (∏_r g_r(i_r, a_r)) T(a)`. -/
def matAct (g : ∀ r, Matrix (J' r) (J r) F) (T : TensorD F J) : TensorD F J' :=
  fun i => ∑ a, (∏ r, g r (i r) (a r)) * T a

omit [∀ r, Fintype (J' r)] [∀ r, DecidableEq (J' r)] in
lemma matAct_slice (g : ∀ r, Matrix (J' r) (J r) F) (r : Fin d) (a0 : J r) (v : J r → F)
    (W : TensorD F J) (hW : ∀ i j : ∀ s, J s, (∀ s, s ≠ r → i s = j s) → W i = W j)
    (i : ∀ s, J' s) :
    ∑ a, (∏ s, g s (i s) (a s)) * (v (a r) * W a) =
      (∑ b, g r (i r) b * v b) *
        ∑ a ∈ Finset.univ.filter (fun a : ∀ s, J s => a r = a0),
          (∏ s ∈ Finset.univ.erase r, g s (i s) (a s)) * W a := by
  have h1 : ∀ a : ∀ s, J s, (∏ s, g s (i s) (a s)) * (v (a r) * W a) =
      (g r (i r) (a r) * v (a r)) * ((∏ s ∈ Finset.univ.erase r, g s (i s) (a s)) * W a) := by
    intro a
    have h : ∏ s, g s (i s) (a s) =
        g r (i r) (a r) * ∏ s ∈ Finset.univ.erase r, g s (i s) (a s) :=
      (Finset.mul_prod_erase Finset.univ (fun s => g s (i s) (a s)) (Finset.mem_univ r)).symm
    rw [h]
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  refine sum_mul_indep r a0 (fun b => g r (i r) b * v b)
    (fun a => (∏ s ∈ Finset.univ.erase r, g s (i s) (a s)) * W a) ?_
  intro a a' h
  show (∏ s ∈ Finset.univ.erase r, g s (i s) (a s)) * W a =
    (∏ s ∈ Finset.univ.erase r, g s (i s) (a' s)) * W a'
  rw [hW a a' h]
  congr 1
  exact Finset.prod_congr rfl fun s hs => by rw [h s (Finset.ne_of_mem_erase hs)]

omit [∀ r, Fintype (J' r)] [∀ r, DecidableEq (J' r)] in
/-- The rectangular action preserves slice decompositions with given mode counts. -/
theorem hasSliceDecompCounts_matAct (g : ∀ r, Matrix (J' r) (J r) F) {T : TensorD F J}
    {s : Fin d → ℕ} (hT : HasSliceDecompCounts T s) : HasSliceDecompCounts (matAct g T) s := by
  obtain ⟨v, W, hW, hTe⟩ := hT
  by_cases hne : ∀ r, Nonempty (J r)
  · let a0 : ∀ r, J r := fun r => (hne r).some
    refine ⟨fun r l b => ∑ c, g r b c * v r l c,
      fun r l i => ∑ a ∈ Finset.univ.filter (fun a : ∀ s, J s => a r = a0 r),
        (∏ s ∈ Finset.univ.erase r, g s (i s) (a s)) * W r l a, ?_, ?_⟩
    · intro r l i i' h
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun s hs => by rw [h s (Finset.ne_of_mem_erase hs)]
    · intro i
      calc matAct g T i
          = ∑ a, ∑ r, ∑ l, (∏ s, g s (i s) (a s)) * (v r l (a r) * W r l a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hTe a, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
        _ = ∑ r, ∑ a, ∑ l, (∏ s, g s (i s) (a s)) * (v r l (a r) * W r l a) := Finset.sum_comm
        _ = ∑ r, ∑ l, ∑ a, (∏ s, g s (i s) (a s)) * (v r l (a r) * W r l a) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
            exact matAct_slice g r (a0 r) (v r l) (W r l) (hW r l) i
  · -- some `J r` is empty: `T` lives on an empty domain and `g · T = 0`
    obtain ⟨r, hr⟩ := not_forall.mp hne
    have : IsEmpty (J r) := not_nonempty_iff.mp hr
    have : IsEmpty (∀ s, J s) := ⟨fun a => isEmptyElim (a r)⟩
    refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun i => ?_⟩
    simp only [matAct, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero]

end MatAct

section DSumDef

variable {d : ℕ} {J1 J2 : Fin d → Type*} [∀ r, Fintype (J1 r)] [∀ r, DecidableEq (J1 r)]
  [∀ r, Fintype (J2 r)] [∀ r, DecidableEq (J2 r)]
variable {F : Type*} [CommRing F]

/-- The direct sum `T₁ ⊕ T₂` on the index sets `J₁ r ⊕ J₂ r`. -/
def dsum (T1 : TensorD F J1) (T2 : TensorD F J2) : TensorD F (fun r => J1 r ⊕ J2 r) := fun i =>
  (∑ a, T1 a * (if i = (fun r => Sum.inl (a r)) then 1 else 0)) +
    ∑ b, T2 b * (if i = (fun r => Sum.inr (b r)) then 1 else 0)

/-- The inclusion matrices `J₁ r → J₁ r ⊕ J₂ r` and `J₂ r → J₁ r ⊕ J₂ r`. -/
def inlMat (r : Fin d) : Matrix (J1 r ⊕ J2 r) (J1 r) F := fun c a => if c = Sum.inl a then 1 else 0

/-- See `inlMat`. -/
def inrMat (r : Fin d) : Matrix (J1 r ⊕ J2 r) (J2 r) F := fun c b => if c = Sum.inr b then 1 else 0

lemma prod_indicator_eq {K : Fin d → Type*} [∀ r, DecidableEq (K r)] (i a : ∀ r, K r) :
    (∏ r, (if i r = a r then (1 : F) else 0)) = if i = a then 1 else 0 := by
  classical
  by_cases h : i = a
  · subst h; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    obtain ⟨r, hr⟩ : ∃ r, i r ≠ a r := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right_of_eq_false _ _ (eq_false hr))

/-- `T₁ ⊕ T₂` is the sum of the two inclusions. -/
lemma dsum_eq_matAct (T1 : TensorD F J1) (T2 : TensorD F J2) :
    dsum T1 T2 = matAct (fun r => inlMat (J2 := J2) r) T1 + matAct (fun r => inrMat (J1 := J1) r) T2 := by
  funext i
  simp only [dsum, matAct, inlMat, inrMat, Pi.add_apply]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, prod_indicator_eq (K := fun r => J1 r ⊕ J2 r) i (fun r => Sum.inl (a r))]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm, prod_indicator_eq (K := fun r => J1 r ⊕ J2 r) i (fun r => Sum.inr (b r))]

/-- Slice counts add under direct sums. -/
theorem hasSliceDecompCounts_dsum {T1 : TensorD F J1} {T2 : TensorD F J2} {s t : Fin d → ℕ}
    (h1 : HasSliceDecompCounts T1 s) (h2 : HasSliceDecompCounts T2 t) :
    HasSliceDecompCounts (dsum T1 T2) (fun r => s r + t r) := by
  rw [dsum_eq_matAct]
  exact hasSliceDecompCounts_add (hasSliceDecompCounts_matAct _ h1)
    (hasSliceDecompCounts_matAct _ h2)

/-- Base change commutes with direct sums. -/
lemma baseChange_dsum {E : Type*} [CommRing E] (φ : F →+* E) (T1 : TensorD F J1)
    (T2 : TensorD F J2) : baseChange φ (dsum T1 T2) = dsum (baseChange φ T1) (baseChange φ T2) := by
  funext i
  simp only [baseChange, dsum, map_add, map_sum, map_mul, apply_ite φ, map_one, map_zero]

end DSumDef

section DSumAR

variable {d : ℕ} {J1 J2 : Fin d → Type*} [∀ r, Fintype (J1 r)] [∀ r, DecidableEq (J1 r)]
  [∀ r, Fintype (J2 r)] [∀ r, DecidableEq (J2 r)]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [∀ r, DecidableEq (J1 r)] [∀ r, DecidableEq (J2 r)] [Fintype F] [DecidableEq F] in
lemma evalD_eq_zero_of_mode {J : Fin d → Type*} [∀ r, Fintype (J r)] (T : TensorD F J)
    (y : ∀ r, J r → F) (r0 : Fin d) (hy : ∀ b, y r0 b = 0) : evalD T y = 0 := by
  unfold evalD
  exact Finset.sum_eq_zero fun i _ => by
    rw [Finset.prod_eq_zero (Finset.mem_univ r0) (hy (i r0)), mul_zero]

omit [Fintype F] [DecidableEq F] in
lemma evalD_dsum (T1 : TensorD F J1) (T2 : TensorD F J2) (y : ∀ r, J1 r ⊕ J2 r → F) :
    evalD (dsum T1 T2) y =
      evalD T1 (fun r a => y r (Sum.inl a)) + evalD T2 (fun r b => y r (Sum.inr b)) := by
  unfold evalD dsum
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (fun r => Sum.inl (a r))]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (fun r => Sum.inr (b r))]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The two components of a point of `T₁ ⊕ T₂`. -/
def splitL {r0 : Fin d} (x : Pt F (fun r => J1 r ⊕ J2 r) r0) : Pt F J1 r0 :=
  fun s a => x s (Sum.inl a)

/-- See `splitL`. -/
def splitR {r0 : Fin d} (x : Pt F (fun r => J1 r ⊕ J2 r) r0) : Pt F J2 r0 :=
  fun s b => x s (Sum.inr b)

lemma mem_zeroSet_dsum (r0 : Fin d) (T1 : TensorD F J1) (T2 : TensorD F J2)
    (x : Pt F (fun r => J1 r ⊕ J2 r) r0) :
    x ∈ zeroSet r0 (dsum T1 T2) ↔ splitL x ∈ zeroSet r0 T1 ∧ splitR x ∈ zeroSet r0 T2 := by
  classical
  simp only [mem_zeroSet]
  constructor
  · intro hx
    refine ⟨fun y1 hy1 => ?_, fun y2 hy2 => ?_⟩
    · let y : ∀ r, J1 r ⊕ J2 r → F := fun r =>
        if h : r = r0 then Sum.elim (y1 r) (fun _ => 0) else x ⟨r, h⟩
      have hext : Extends x y := fun s hs => by simp only [y, hs, ↓reduceDIte]
      have h := hx y hext
      rw [evalD_dsum] at h
      have hL : (fun r a => y r (Sum.inl a)) = y1 := by
        funext r a
        by_cases hr : r = r0
        · subst hr; simp [y]
        · simp only [y, hr, ↓reduceDIte]
          exact (congrFun (hy1 r hr) a).symm
      have hR : evalD T2 (fun r b => y r (Sum.inr b)) = 0 :=
        evalD_eq_zero_of_mode T2 _ r0 fun b => by simp [y]
      rw [hL, hR, add_zero] at h
      exact h
    · let y : ∀ r, J1 r ⊕ J2 r → F := fun r =>
        if h : r = r0 then Sum.elim (fun _ => 0) (y2 r) else x ⟨r, h⟩
      have hext : Extends x y := fun s hs => by simp only [y, hs, ↓reduceDIte]
      have h := hx y hext
      rw [evalD_dsum] at h
      have hR : (fun r b => y r (Sum.inr b)) = y2 := by
        funext r b
        by_cases hr : r = r0
        · subst hr; simp [y]
        · simp only [y, hr, ↓reduceDIte]
          exact (congrFun (hy2 r hr) b).symm
      have hL : evalD T1 (fun r a => y r (Sum.inl a)) = 0 :=
        evalD_eq_zero_of_mode T1 _ r0 fun a => by simp [y]
      rw [hL, hR, zero_add] at h
      exact h
  · rintro ⟨h1, h2⟩ y hy
    rw [evalD_dsum, h1 (fun r a => y r (Sum.inl a)) (fun s hs => funext fun a => by
        show y s (Sum.inl a) = x ⟨s, hs⟩ (Sum.inl a); rw [hy s hs]),
      h2 (fun r b => y r (Sum.inr b)) (fun s hs => funext fun b => by
        show y s (Sum.inr b) = x ⟨s, hs⟩ (Sum.inr b); rw [hy s hs]), add_zero]

/-- Zero sets multiply under direct sums. -/
theorem card_zeroSet_dsum (r0 : Fin d) (T1 : TensorD F J1) (T2 : TensorD F J2) :
    (zeroSet r0 (dsum T1 T2)).card = (zeroSet r0 T1).card * (zeroSet r0 T2).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun x _ => (splitL x, splitR x))
    (fun p _ => fun s c => Sum.elim (p.1 s) (p.2 s) c) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_product.mpr ((mem_zeroSet_dsum r0 T1 T2 x).mp hx)
  · intro p hp
    exact (mem_zeroSet_dsum r0 T1 T2 _).mpr (Finset.mem_product.mp hp)
  · intro x _
    funext s c
    cases c <;> rfl
  · intro p _
    rfl

/-- Analytic rank is additive under direct sums (`d ≥ 2`). -/
theorem analyticRank_dsum (hd : 2 ≤ d) (r0 : Fin d) (T1 : TensorD F J1) (T2 : TensorD F J2) :
    analyticRank r0 (dsum T1 T2) = analyticRank r0 T1 + analyticRank r0 T2 := by
  have h1 := zeroSet_card_pos hd r0 T1
  have h2 := zeroSet_card_pos hd r0 T2
  unfold analyticRank
  simp only [Fintype.card_sum, Finset.sum_add_distrib, card_zeroSet_dsum]
  push_cast
  rw [Real.log_mul (by exact_mod_cast h1.ne') (by exact_mod_cast h2.ne')]
  ring

end DSumAR

section Identity

/-- The order-`d` identity tensor `I_N = ∑_{j < N} e_j^{⊗ d}`. -/
def idD (F : Type*) [CommRing F] (d N : ℕ) : TensorD F (fun _ : Fin d => Fin N) :=
  fun i => ∑ j : Fin N, ∏ r, (if i r = j then (1 : F) else 0)

variable {F : Type*} [CommRing F] {d : ℕ}

lemma baseChange_idD {E : Type*} [CommRing E] (φ : F →+* E) (N : ℕ) :
    baseChange φ (idD F d N) = idD E d N := by
  funext i
  simp only [baseChange, idD, map_sum, map_prod, apply_ite φ, map_one, map_zero]

/-- `I_N` has a slice decomposition with any mode counts `c` summing to `N`. -/
theorem hasSliceDecompCounts_idD (N : ℕ) (c : Fin d → ℕ) (hc : ∑ r, c r = N) :
    HasSliceDecompCounts (idD F d N) c := by
  classical
  let e : (Σ r : Fin d, Fin (c r)) ≃ Fin N := finSigmaFinEquiv.trans (finCongr hc)
  refine ⟨fun r l a => if a = e ⟨r, l⟩ then 1 else 0,
    fun r l i => ∏ s ∈ Finset.univ.erase r, (if i s = e ⟨r, l⟩ then (1 : F) else 0), ?_, ?_⟩
  · intro r l i j h
    exact Finset.prod_congr rfl fun s hs => by rw [h s (Finset.ne_of_mem_erase hs)]
  · intro i
    unfold idD
    rw [← Fintype.sum_equiv e (fun x => ∏ r, (if i r = e x then (1 : F) else 0)) _ (fun x => rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    exact (Finset.mul_prod_erase Finset.univ (fun s => if i s = e ⟨r, l⟩ then (1 : F) else 0)
      (Finset.mem_univ r)).symm

end Identity

section IdentityAR

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] {d : ℕ}

omit [Fintype E] [DecidableEq E] in
lemma evalD_idD (N : ℕ) (y : ∀ _ : Fin d, Fin N → E) :
    evalD (idD E d N) y = ∑ j : Fin N, ∏ r, y r j := by
  classical
  unfold evalD idD
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (fun _ => j)]
  · simp
  · intro i _ hi
    obtain ⟨r, hr⟩ : ∃ r, i r ≠ j := by
      by_contra hcon; push Not at hcon; exact hi (funext hcon)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right_of_eq_false _ _ (eq_false hr)),
      zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mem_zeroSet_idD (N : ℕ) (r0 : Fin d) (x : Pt E (fun _ : Fin d => Fin N) r0)
    (hx : x ∈ zeroSet r0 (idD E d N)) (j : Fin N) : ∏ s : {s : Fin d // s ≠ r0}, x s j = 0 := by
  classical
  rw [mem_zeroSet] at hx
  let y : ∀ _ : Fin d, Fin N → E := fun r =>
    if h : r = r0 then (fun j' => if j' = j then 1 else 0) else x ⟨r, h⟩
  have h := hx y (fun s hs => by simp only [y, hs, ↓reduceDIte])
  rw [evalD_idD, Finset.sum_eq_single j] at h
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)] at h
    have hy0 : y r0 j = 1 := by simp [y]
    rw [hy0, one_mul] at h
    calc ∏ s : {s : Fin d // s ≠ r0}, x s j = ∏ s : {s : Fin d // s ≠ r0}, y s.1 j :=
          Finset.prod_congr rfl fun s _ => by simp [y, s.2]
      _ = ∏ r ∈ Finset.univ.erase r0, y r j :=
          (Finset.prod_subtype (Finset.univ.erase r0) (p := fun r => r ≠ r0) (fun r => by simp)
            (fun r => y r j)).symm
      _ = 0 := h
  · intro j' _ hj'
    exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [y, hj'])
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma card_prod_eq_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Finset.univ.filter fun z : ι → E => ∏ t, z t = 0).card ≤
      Fintype.card ι * Fintype.card E ^ (Fintype.card ι - 1) := by
  classical
  have hsub : (Finset.univ.filter fun z : ι → E => ∏ t, z t = 0) ⊆
      Finset.univ.biUnion fun t0 => Fintype.piFinset fun t => if t = t0 then {0} else Finset.univ := by
    intro z hz
    obtain ⟨t0, -, ht0⟩ := Finset.prod_eq_zero_iff.mp (Finset.mem_filter.mp hz).2
    refine Finset.mem_biUnion.mpr ⟨t0, Finset.mem_univ _, Fintype.mem_piFinset.mpr fun t => ?_⟩
    by_cases h : t = t0
    · subst h; simp [ht0]
    · simp [h]
  have hcard : ∀ t0 : ι, (Fintype.piFinset fun t =>
      if t = t0 then ({0} : Finset E) else Finset.univ).card =
        Fintype.card E ^ (Fintype.card ι - 1) := by
    intro t0
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0)]
    have e1 : (if t0 = t0 then ({0} : Finset E) else Finset.univ).card = 1 := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Finset.card_singleton]
    have e2 : ∀ t ∈ Finset.univ.erase t0,
        (if t = t0 then ({0} : Finset E) else Finset.univ).card = Fintype.card E := fun t ht => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase ht)), Finset.card_univ]
    rw [e1, one_mul, Finset.prod_congr rfl e2, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ]
  calc (Finset.univ.filter fun z : ι → E => ∏ t, z t = 0).card
      ≤ (Finset.univ.biUnion fun t0 => Fintype.piFinset fun t =>
          if t = t0 then ({0} : Finset E) else Finset.univ).card := Finset.card_le_card hsub
    _ ≤ ∑ t0, (Fintype.piFinset fun t =>
          if t = t0 then ({0} : Finset E) else Finset.univ).card := Finset.card_biUnion_le
    _ = ∑ _t0 : ι, Fintype.card E ^ (Fintype.card ι - 1) := Finset.sum_congr rfl fun t0 _ => hcard t0
    _ = Fintype.card ι * Fintype.card E ^ (Fintype.card ι - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- `#Z_{I_N}(E) ≤ ((d - 1) |E|^{d-2})^N`. -/
theorem card_zeroSet_idD_le (hd : 2 ≤ d) (N : ℕ) (r0 : Fin d) :
    (zeroSet r0 (idD E d N)).card ≤ ((d - 1) * Fintype.card E ^ (d - 2)) ^ N := by
  classical
  let Z1 := Finset.univ.filter fun z : {s : Fin d // s ≠ r0} → E => ∏ t, z t = 0
  have hZ1 : Z1.card ≤ (d - 1) * Fintype.card E ^ (d - 2) := by
    have h := card_prod_eq_zero_le (E := E) (ι := {s : Fin d // s ≠ r0})
    rw [card_subtype_ne_last r0] at h
    rw [show d - 1 - 1 = d - 2 by omega] at h
    exact h
  let φ : Pt E (fun _ : Fin d => Fin N) r0 → (Fin N → {s : Fin d // s ≠ r0} → E) :=
    fun x j s => x s j
  have hmaps : ∀ x ∈ zeroSet r0 (idD E d N), φ x ∈ Fintype.piFinset fun _ : Fin N => Z1 := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact mem_zeroSet_idD N r0 x hx j
  have hinj : Set.InjOn φ (zeroSet r0 (idD E d N) : Set _) := by
    intro x _ x' _ h
    funext s j
    exact congrFun (congrFun h j) s
  calc (zeroSet r0 (idD E d N)).card ≤ (Fintype.piFinset fun _ : Fin N => Z1).card :=
        Finset.card_le_card_of_injOn φ hmaps hinj
    _ = Z1.card ^ N := by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
    _ ≤ _ := Nat.pow_le_pow_left hZ1 N

/-- `AR_E(I_N) ≥ N - N log(d - 1)/log |E|` for `d ≥ 2` over every finite field `E` (`main.tex` line 397). -/
theorem analyticRank_idD_ge (hd : 2 ≤ d) (N : ℕ) (r0 : Fin d) :
    (N : ℝ) - N * Real.log ((d : ℝ) - 1) / Real.log (Fintype.card E : ℝ) ≤
      analyticRank r0 (idD E d N) := by
  have hZpos := zeroSet_card_pos hd r0 (idD E d N)
  have hZle := card_zeroSet_idD_le (E := E) hd N r0
  have hq2 : (2 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := E)
  have hlogq : 0 < Real.log (Fintype.card E : ℝ) := Real.log_pos (by linarith)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcastd : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hdim : (∑ s : {s : Fin d // s ≠ r0}, Fintype.card ((fun _ : Fin d => Fin N) s.1)) =
      (d - 1) * N := by
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, card_subtype_ne_last r0,
      smul_eq_mul]
  have hZr : ((zeroSet r0 (idD E d N)).card : ℝ) ≤
      (((d : ℝ) - 1) * (Fintype.card E : ℝ) ^ (d - 2)) ^ N := by
    have := hZle
    rw [← hcastd]
    exact_mod_cast this
  have hlogZ : Real.log ((zeroSet r0 (idD E d N)).card : ℝ) ≤
      N * (Real.log ((d : ℝ) - 1) + (d - 2 : ℕ) * Real.log (Fintype.card E : ℝ)) := by
    have h := Real.log_le_log (by exact_mod_cast hZpos) hZr
    rw [Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow] at h
    exact h
  have hcast2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd]; norm_num
  rw [hcast2] at hlogZ
  unfold analyticRank
  rw [hdim, Nat.cast_mul, hcastd]
  have hdiv : Real.log ((zeroSet r0 (idD E d N)).card : ℝ) / Real.log (Fintype.card E : ℝ) ≤
      N * Real.log ((d : ℝ) - 1) / Real.log (Fintype.card E : ℝ) + N * ((d : ℝ) - 2) := by
    rw [div_le_iff₀ hlogq, add_mul, div_mul_cancel₀ _ hlogq.ne']
    nlinarith
  nlinarith

end IdentityAR

end TensorRanksII
