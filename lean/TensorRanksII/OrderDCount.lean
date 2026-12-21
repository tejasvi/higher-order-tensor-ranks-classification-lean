/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.OrderD

/-!
# Proposition 2.2: the point-count upper bound (`main.tex` lines 277–302)

For the cyclic-arc simplex family with caps `M`, degree `L0` and contracted mode `rl`, over any
finite field extension `L / E` and any `τ ∈ Gal(L / E)`, with `Q = |L|`, `θ = L0 - M rl` and
`R_in = ∑_{s ≠ rl} R_s` (the number of auxiliary coordinates of the input modes):

  `#Z(E) ≤ (∏_{s ≠ rl} (M s + 1)) · zmax^tmax · Q^{θ - 1 + R_in}`

whenever `zmax ≥ 1` and `tmax` bound `z(i^*)` and `t(i^*) = S(i^*) - θ + 1` over all support
patterns with `S(i^*) ≥ θ` and `z(i^*) ≥ 1` (`od_card_formZeroSet_le`). For the symmetric family
(`M r = 2n`, `L0 = dn`) one may take `zmax = ⌊d/2⌋` and `tmax = (d - 2)n + 1`, giving the constant
`C_{d,n} = (2n + 1)^{d-1} ⌊d/2⌋^{(d-2)n+1}` of `main.tex` line 280.

The proof follows `main.tex` lines 291–301: partition by the support pattern `i^*`; strata with
`S^* < θ` are counted trivially; strata with `S^* ≥ θ` and `z^* = 0` are empty (equation `(A)` for
the monomial `(A, i^*, 1)` if `S^* ≥ L0`, equation `(k_0)` with the single surviving Family (B) term
otherwise); strata with `z^* ≥ 1` contain `t^*` decoupled product equations in pairwise disjoint
dedicated auxiliary tuples with nonzero coefficients.
-/

open scoped BigOperators

namespace TensorRanksII

section OrderDCount

variable {d : ℕ} (M : Fin d → ℕ) (L0 : ℕ) (rl : Fin d)

/-- Flattened coordinates `(s, c)` of the input modes `s ≠ rl`. -/
abbrev ODFlat := Σ s : {s : Fin d // s ≠ rl}, Coord (fidx M L0 rl) M s.1

/-- Flatten a point of the input modes. -/
def odFlat {L : Type*} (x : ∀ s : {s : Fin d // s ≠ rl}, Coord (fidx M L0 rl) M s.1 → L) :
    ODFlat M L0 rl → L := fun a => x a.1 a.2

/-- Unflatten. -/
def odUnflat {L : Type*} (y : ODFlat M L0 rl → L) :
    ∀ s : {s : Fin d // s ≠ rl}, Coord (fidx M L0 rl) M s.1 → L := fun s c => y ⟨s, c⟩

/-- The support pattern `(i_s^*)_{s ≠ rl}` (`main.tex` line 291). -/
def odPat {L : Type*} [Zero L] [DecidableEq L] (y : ODFlat M L0 rl → L) :
    {s : Fin d // s ≠ rl} → ℕ :=
  fun s => maxSup (fun i : Fin (M s.1) => y ⟨s, Sum.inl i⟩)

/-- The main coordinates of the input mode `s`. -/
def odMainB (s : {s : Fin d // s ≠ rl}) : Finset (ODFlat M L0 rl) :=
  Finset.univ.filter fun a => a.1 = s ∧ a.2.isLeft = true

/-- The auxiliary coordinates of the input modes. -/
def odAux : Finset (ODFlat M L0 rl) := Finset.univ.filter fun a => a.2.isRight = true

/-- The dedicated auxiliary coordinates `x_s^{(0, μ)}` (`s ≠ rl`) of the monomial `μ`. -/
def odDed (μ : FamMon M L0 rl) : Finset (ODFlat M L0 rl) :=
  Finset.univ.filter fun a => ∃ h : fidx M L0 rl μ a.1.1 = 0, a.2 = Sum.inr ⟨μ, h⟩

/-- `z(p) = #{s ≠ rl : p s = 0}`. -/
def odZ (p : {s : Fin d // s ≠ rl} → ℕ) : ℕ := (Finset.univ.filter fun s => p s = 0).card

/-- `R_in = ∑_{s ≠ rl} R_s`. -/
def odRin : ℕ := ∑ s : {s : Fin d // s ≠ rl}, Fintype.card {μ : FamMon M L0 rl // fidx M L0 rl μ s.1 = 0}

section Basic

lemma odFlat_injective {L : Type*} : Function.Injective (odFlat (L := L) M L0 rl) := by
  intro x₁ x₂ h; funext s c; exact congrFun h ⟨s, c⟩

variable {L : Type*} [Zero L] [DecidableEq L]

lemma odPat_le (y : ODFlat M L0 rl → L) (s : {s : Fin d // s ≠ rl}) : odPat M L0 rl y s ≤ M s.1 :=
  maxSup_le _

lemma odPat_congr (y y' : ODFlat M L0 rl → L)
    (h : ∀ s (i : Fin (M s.1)), y ⟨s, Sum.inl i⟩ = y' ⟨s, Sum.inl i⟩) :
    odPat M L0 rl y = odPat M L0 rl y' := by
  funext s; unfold odPat; congr 1; funext i; exact h s i

lemma mem_odDed {μ : FamMon M L0 rl} {a : ODFlat M L0 rl} :
    a ∈ odDed M L0 rl μ ↔ ∃ h : fidx M L0 rl μ a.1.1 = 0, a.2 = Sum.inr ⟨μ, h⟩ := by
  simp [odDed]

lemma not_mem_odDed_inl (μ : FamMon M L0 rl) (s : {s : Fin d // s ≠ rl}) (i : Fin (M s.1)) :
    (⟨s, Sum.inl i⟩ : ODFlat M L0 rl) ∉ odDed M L0 rl μ := by
  rw [mem_odDed]; rintro ⟨_, h⟩; cases h

lemma odDed_disjoint {μ μ' : FamMon M L0 rl} (hne : μ ≠ μ') :
    Disjoint (odDed M L0 rl μ) (odDed M L0 rl μ') := by
  refine Finset.disjoint_left.mpr fun a ha ha' => hne ?_
  obtain ⟨h1, e1⟩ := mem_odDed M L0 rl |>.mp ha
  obtain ⟨h2, e2⟩ := mem_odDed M L0 rl |>.mp ha'
  rw [e1] at e2
  have := Sum.inr.inj e2
  exact congrArg Subtype.val this

lemma odDed_subset_aux (μ : FamMon M L0 rl) : odDed M L0 rl μ ⊆ odAux M L0 rl := by
  intro a ha
  obtain ⟨h, e⟩ := mem_odDed M L0 rl |>.mp ha
  simp [odAux, e]

lemma card_odDed (μ : FamMon M L0 rl) :
    (odDed M L0 rl μ).card =
      (Finset.univ.filter fun s : {s : Fin d // s ≠ rl} => fidx M L0 rl μ s.1 = 0).card := by
  symm
  refine Finset.card_bij (fun s hs => (⟨s, Sum.inr ⟨μ, (Finset.mem_filter.mp hs).2⟩⟩ :
    ODFlat M L0 rl)) ?_ ?_ ?_
  · intro s hs
    exact (mem_odDed M L0 rl).mpr ⟨(Finset.mem_filter.mp hs).2, rfl⟩
  · intro s₁ _ s₂ _ h
    exact congrArg Sigma.fst h
  · intro a ha
    obtain ⟨h, e⟩ := mem_odDed M L0 rl |>.mp ha
    exact ⟨a.1, by simpa using h, Sigma.ext rfl (heq_of_eq e.symm)⟩

lemma card_odAux : (odAux M L0 rl).card = odRin M L0 rl := by
  unfold odAux odRin
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_sum_type]
  simp

lemma compl_mainB_subset_aux :
    (Finset.univ.biUnion (odMainB M L0 rl))ᶜ ⊆ odAux M L0 rl := by
  intro a ha
  rw [Finset.mem_compl, Finset.mem_biUnion] at ha
  simp only [odAux, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases a with ⟨s, c⟩
  rcases c with i | ν
  · exact absurd ⟨s, Finset.mem_univ _, by simp [odMainB]⟩ ha
  · rfl

lemma supported_mono [Fintype L] {α : Type*} [Fintype α] [DecidableEq α] {R R' : Finset α}
    (h : R ⊆ R') :
    supported (L := L) R ⊆ supported R' := by
  intro u hu
  simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact fun a ha => hu a (fun h' => ha (h h'))

end Basic

section Arc

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

lemma facL_congr {K : Type*} [Field K] [Algebra E K] (τ : K ≃ₐ[E] K) (μ : FamMon M L0 rl)
    (r : Fin d) (v v' : Coord (fidx M L0 rl) M r → K)
    (hmain : ∀ i, v (Sum.inl i) = v' (Sum.inl i))
    (haux : ∀ h : fidx M L0 rl μ r = 0, v (Sum.inr ⟨μ, h⟩) = v' (Sum.inr ⟨μ, h⟩)) :
    facL (fidx M L0 rl) M τ μ r v = facL (fidx M L0 rl) M τ μ r v' := by
  by_cases h : fidx M L0 rl μ r = 0
  · rw [facL_aux _ _ τ μ r h, facL_aux _ _ τ μ r h, haux h]
  · by_cases h' : fidx M L0 rl μ r - 1 < M r
    · rw [facL_main _ _ τ μ r h h', facL_main _ _ τ μ r h h', hmain]
    · simp [facL, h, h']

lemma arcP_congr (τ : L ≃ₐ[E] L) (μ : FamMon M L0 rl) (y y' : ODFlat M L0 rl → L)
    (hmain : ∀ s (i : Fin (M s.1)), y ⟨s, Sum.inl i⟩ = y' ⟨s, Sum.inl i⟩)
    (hded : ∀ a ∈ odDed M L0 rl μ, y a = y' a) :
    arcP (fidx M L0 rl) M τ rl μ (odUnflat M L0 rl y) =
      arcP (fidx M L0 rl) M τ rl μ (odUnflat M L0 rl y') := by
  unfold arcP
  refine Finset.prod_congr rfl fun s _ => facL_congr M L0 rl τ μ s.1 _ _ (fun i => hmain s i)
    (fun h => hded _ ((mem_odDed M L0 rl).mpr ⟨h, rfl⟩))

/-- A main factor beyond the support pattern vanishes. -/
lemma arcP_eq_zero_of_lt [DecidableEq L] (τ : L ≃ₐ[E] L) (μ : FamMon M L0 rl) (y : ODFlat M L0 rl → L)
    (s : {s : Fin d // s ≠ rl}) (hs : odPat M L0 rl y s < fidx M L0 rl μ s.1) :
    arcP (fidx M L0 rl) M τ rl μ (odUnflat M L0 rl y) = 0 := by
  unfold arcP
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  have hne : fidx M L0 rl μ s.1 ≠ 0 := by omega
  have hlt : fidx M L0 rl μ s.1 - 1 < M s.1 := by have := fidx_le M L0 rl μ s.1; omega
  rw [facL_main _ _ τ μ s.1 hne hlt]
  have h0 : odUnflat M L0 rl y s (Sum.inl ⟨fidx M L0 rl μ s.1 - 1, hlt⟩) = 0 :=
    eq_zero_of_maxSup_lt (v := fun i : Fin (M s.1) => y ⟨s, Sum.inl i⟩) (by
      show odPat M L0 rl y s < _; simp only; omega)
  rw [h0, map_zero]

/-- A main factor at the support pattern is nonzero. -/
lemma facL_ne_zero_of_pat [DecidableEq L] (τ : L ≃ₐ[E] L) (μ : FamMon M L0 rl) (y : ODFlat M L0 rl → L)
    (s : {s : Fin d // s ≠ rl}) (hμ : fidx M L0 rl μ s.1 = odPat M L0 rl y s)
    (hpos : 1 ≤ odPat M L0 rl y s) :
    facL (fidx M L0 rl) M τ μ s.1 (odUnflat M L0 rl y s) ≠ 0 := by
  have hne : fidx M L0 rl μ s.1 ≠ 0 := by omega
  have hlt : fidx M L0 rl μ s.1 - 1 < M s.1 := by have := fidx_le M L0 rl μ s.1; omega
  rw [facL_main _ _ τ μ s.1 hne hlt]
  intro h0
  have h1 : odUnflat M L0 rl y s (Sum.inl ⟨fidx M L0 rl μ s.1 - 1, hlt⟩) = 0 :=
    (τ ^ (-(pre (fidx M L0 rl) μ s.1 : ℤ))).injective (h0.trans (map_zero _).symm)
  have h2 := apply_maxSup_ne_zero (v := fun i : Fin (M s.1) => y ⟨s, Sum.inl i⟩)
    (show 0 < odPat M L0 rl y s by omega)
  apply h2
  have hidx : (⟨maxSup (fun i : Fin (M s.1) => y ⟨s, Sum.inl i⟩) - 1, by
      have := maxSup_le (fun i : Fin (M s.1) => y ⟨s, Sum.inl i⟩); omega⟩ : Fin (M s.1)) =
      ⟨fidx M L0 rl μ s.1 - 1, hlt⟩ := Fin.ext (by simp only; rw [hμ]; rfl)
  rw [hidx]; exact h1

/-- Factorization of `P_μ` along the dedicated block of `μ`. -/
lemma arcP_merge [Fintype L] [DecidableEq L] (τ : L ≃ₐ[E] L) (μ : FamMon M L0 rl) (y u : ODFlat M L0 rl → L) :
    arcP (fidx M L0 rl) M τ rl μ (odUnflat M L0 rl (merge (odDed M L0 rl μ) u y)) =
      (∏ s ∈ Finset.univ.filter (fun s : {s : Fin d // s ≠ rl} => fidx M L0 rl μ s.1 ≠ 0),
        facL (fidx M L0 rl) M τ μ s.1 (odUnflat M L0 rl y s)) * ∏ a ∈ odDed M L0 rl μ, u a := by
  unfold arcP
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun s : {s : Fin d // s ≠ rl} => fidx M L0 rl μ s.1 ≠ 0)]
  congr 1
  · refine Finset.prod_congr rfl fun s hs => facL_congr M L0 rl τ μ s.1 _ _ (fun i => ?_) ?_
    · simp only [odUnflat, merge, not_mem_odDed_inl M L0 rl μ s i, ↓reduceIte]
    · intro h; exact absurd h (Finset.mem_filter.mp hs).2
  · refine Finset.prod_bij (fun s hs => (⟨s, Sum.inr ⟨μ, by
        simpa using (Finset.mem_filter.mp hs).2⟩⟩ : ODFlat M L0 rl)) ?_ ?_ ?_ ?_
    · intro s hs
      have h0 : fidx M L0 rl μ s.1 = 0 := by simpa using (Finset.mem_filter.mp hs).2
      exact (mem_odDed M L0 rl (μ := μ) (a := ⟨s, Sum.inr ⟨μ, h0⟩⟩)).mpr ⟨h0, rfl⟩
    · intro s₁ _ s₂ _ h
      exact congrArg Sigma.fst h
    · intro a ha
      obtain ⟨h, e⟩ := mem_odDed M L0 rl |>.mp ha
      exact ⟨a.1, by simpa using h, Sigma.ext rfl (heq_of_eq e.symm)⟩
    · intro s hs
      have h0 : fidx M L0 rl μ s.1 = 0 := by simpa using (Finset.mem_filter.mp hs).2
      rw [facL_aux _ _ τ μ s.1 h0]
      simp only [odUnflat, merge]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_odDed M L0 rl (μ := μ)
        (a := ⟨s, Sum.inr ⟨μ, h0⟩⟩)).mpr ⟨h0, rfl⟩))]

end Arc

section Tuples

/-- The tuple with entries `p s` in the input modes `s ≠ rl` and `v` in the mode `rl`. -/
def odTup (p : {s : Fin d // s ≠ rl} → ℕ) (hp : ∀ s, p s ≤ M s.1) (v : ℕ) (hv : v ≤ M rl) :
    ∀ r, Fin (M r + 1) :=
  fun r => if h : r = rl then ⟨v, by rw [h]; omega⟩ else ⟨p ⟨r, h⟩, Nat.lt_succ_of_le (hp ⟨r, h⟩)⟩

lemma famIdx_odTup_rl (p : {s : Fin d // s ≠ rl} → ℕ) (hp : ∀ s, p s ≤ M s.1) (v : ℕ)
    (hv : v ≤ M rl) (tag : Fin 3) (ℓ : Fin (L0 + 2)) :
    famIdx M L0 (tag, odTup M rl p hp v hv, ℓ) rl = v := by
  simp [famIdx, odTup]

lemma famIdx_odTup_ne (p : {s : Fin d // s ≠ rl} → ℕ) (hp : ∀ s, p s ≤ M s.1) (v : ℕ)
    (hv : v ≤ M rl) (tag : Fin 3) (ℓ : Fin (L0 + 2)) (s : {s : Fin d // s ≠ rl}) :
    famIdx M L0 (tag, odTup M rl p hp v hv, ℓ) s.1 = p s := by
  simp [famIdx, odTup, s.2]

lemma famS_eq_sum (m : FamRaw M L0) :
    famS M L0 rl m = ∑ s : {s : Fin d // s ≠ rl}, famIdx M L0 m s.1 := by
  unfold famS
  exact Finset.sum_subtype (Finset.univ.erase rl) (p := fun r => r ≠ rl) (fun r => by simp) _

lemma famS_odTup (p : {s : Fin d // s ≠ rl} → ℕ) (hp : ∀ s, p s ≤ M s.1) (v : ℕ)
    (hv : v ≤ M rl) (tag : Fin 3) (ℓ : Fin (L0 + 2)) :
    famS M L0 rl (tag, odTup M rl p hp v hv, ℓ) = ∑ s, p s := by
  rw [famS_eq_sum]
  exact Finset.sum_congr rfl fun s _ => famIdx_odTup_ne M L0 rl p hp v hv tag ℓ s

lemma famZ_eq_card (m : FamRaw M L0) :
    famZ M L0 rl m =
      (Finset.univ.filter fun s : {s : Fin d // s ≠ rl} => famIdx M L0 m s.1 = 0).card := by
  unfold famZ
  refine Finset.card_bij (fun r hr => (⟨r, (Finset.mem_filter.mp hr).2.1⟩ :
    {s : Fin d // s ≠ rl})) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hr).2.2
  · intro r₁ _ r₂ _ h; exact congrArg Subtype.val h
  · intro s hs
    refine ⟨s.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s.2, (Finset.mem_filter.mp hs).2⟩

lemma famZ_odTup (p : {s : Fin d // s ≠ rl} → ℕ) (hp : ∀ s, p s ≤ M s.1) (v : ℕ)
    (hv : v ≤ M rl) (tag : Fin 3) (ℓ : Fin (L0 + 2)) :
    famZ M L0 rl (tag, odTup M rl p hp v hv, ℓ) = odZ rl p := by
  rw [famZ_eq_card]
  unfold odZ
  congr 1
  ext s
  simp [famIdx_odTup_ne M L0 rl p hp v hv tag ℓ s]

lemma sum_subtype_M : ∑ s : {s : Fin d // s ≠ rl}, M s.1 + M rl = ∑ r, M r := by
  rw [← Finset.sum_subtype (Finset.univ.erase rl) (p := fun r => r ≠ rl) (fun r => by simp) M,
    add_comm]
  exact Finset.add_sum_erase Finset.univ M (Finset.mem_univ rl)

end Tuples

section MainBlocks

variable {L : Type*} [Zero L] [Fintype L] [DecidableEq L]

lemma mem_odMainB {s : {s : Fin d // s ≠ rl}} {a : ODFlat M L0 rl} :
    a ∈ odMainB M L0 rl s ↔ ∃ i : Fin (M s.1), a = ⟨s, Sum.inl i⟩ := by
  constructor
  · intro h
    rcases a with ⟨s', c⟩
    simp only [odMainB, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨rfl, hc⟩ := h
    rcases c with i | ν
    · exact ⟨i, rfl⟩
    · simp at hc
  · rintro ⟨i, rfl⟩
    simp [odMainB]

lemma od_main_blocks (p : {s : Fin d // s ≠ rl} → ℕ) (P : Finset (ODFlat M L0 rl → L))
    (hP : ∀ y ∈ P, odPat M L0 rl y = p) :
    P.card ≤ (∏ s : {s : Fin d // s ≠ rl}, Fintype.card L ^ p s) *
      (P.image (keep (Finset.univ.biUnion (odMainB M L0 rl))ᶜ)).card := by
  classical
  refine card_le_blocks Finset.univ (odMainB M L0 rl) (fun s y => odPat M L0 rl y s = p s) ?_
    (fun s => Fintype.card L ^ p s) ?_ P (fun s _ y hy => by rw [hP y hy])
  · intro s _ s' _ hne y
    have hkeep : odPat M L0 rl (keep (odMainB M L0 rl s')ᶜ y) s = odPat M L0 rl y s := by
      unfold odPat
      congr 1
      funext i
      have hni : (⟨s, Sum.inl i⟩ : ODFlat M L0 rl) ∉ odMainB M L0 rl s' := by
        rw [mem_odMainB]
        rintro ⟨j, hj⟩
        exact hne (congrArg Sigma.fst hj).symm
      simp [keep, hni]
    simp only [hkeep]
  · intro s _ y
    let low : Finset (ODFlat M L0 rl) :=
      (Finset.univ.filter fun i : Fin (M s.1) => i.val < p s).image fun i => ⟨s, Sum.inl i⟩
    have hsub : ((supported (odMainB M L0 rl s)).filter fun u =>
        odPat M L0 rl (merge (odMainB M L0 rl s) u y) s = p s) ⊆ supported low := by
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨hsupp, hpat⟩ := hu
      simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and] at hsupp ⊢
      intro a ha
      by_cases hm : a ∈ odMainB M L0 rl s
      · obtain ⟨i, rfl⟩ := (mem_odMainB M L0 rl).mp hm
        have hi : ¬ i.val < p s := fun hlt =>
          ha (Finset.mem_image.mpr ⟨i, by simp [hlt], rfl⟩)
        have h0 := eq_zero_of_maxSup_lt
          (v := fun j : Fin (M s.1) => merge (odMainB M L0 rl s) u y ⟨s, Sum.inl j⟩) (i := i)
          (by have : odPat M L0 rl (merge (odMainB M L0 rl s) u y) s = p s := hpat
              unfold odPat at this; omega)
        have hmem : (⟨s, Sum.inl i⟩ : ODFlat M L0 rl) ∈ odMainB M L0 rl s :=
          (mem_odMainB M L0 rl).mpr ⟨i, rfl⟩
        simpa [merge, hmem] using h0
      · exact hsupp a hm
    calc _ ≤ (supported (L := L) low).card := Finset.card_le_card hsub
      _ = Fintype.card L ^ low.card := card_supported low
      _ ≤ Fintype.card L ^ p s := by
        refine Nat.pow_le_pow_right Fintype.card_pos ?_
        calc low.card ≤ (Finset.univ.filter fun i : Fin (M s.1) => i.val < p s).card :=
              Finset.card_image_le
          _ ≤ (Finset.range (p s)).card :=
              Finset.card_le_card_of_injOn Fin.val (fun i hi => by simpa using hi)
                Fin.val_injective.injOn
          _ = p s := Finset.card_range _

/-- Strata with `S^* < θ`, and in general: `#stratum ≤ Q^{S^*} · Q^{R_in}`. -/
lemma od_case_small (p : {s : Fin d // s ≠ rl} → ℕ) (P : Finset (ODFlat M L0 rl → L))
    (hP : ∀ y ∈ P, odPat M L0 rl y = p) :
    P.card ≤ Fintype.card L ^ (∑ s, p s) * Fintype.card L ^ odRin M L0 rl := by
  classical
  have h1 := od_main_blocks M L0 rl p P hP
  have h2 : (P.image (keep (Finset.univ.biUnion (odMainB M L0 rl))ᶜ)).card ≤
      Fintype.card L ^ odRin M L0 rl := by
    calc _ ≤ (supported (L := L) (Finset.univ.biUnion (odMainB M L0 rl))ᶜ).card :=
          Finset.card_le_card fun u hu => by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
            exact keep_mem_supported _ x
      _ ≤ (supported (L := L) (odAux M L0 rl)).card :=
          Finset.card_le_card (supported_mono (compl_mainB_subset_aux M L0 rl))
      _ = _ := by rw [card_supported, card_odAux]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact h1.trans (Nat.mul_le_mul_left _ h2)

end MainBlocks

section Cases

variable {E L : Type*} [Field E] [Fintype E] [DecidableEq E] [Field L] [Fintype L] [DecidableEq L]
  [Algebra E L]

/-- Strata with `S^* ≥ θ` and `z^* = 0` are empty (`main.tex` line 294). -/
lemma od_case_empty (τ : L ≃ₐ[E] L) (p : {s : Fin d // s ≠ rl} → ℕ) (hp : ∀ s, p s ≤ M s.1)
    (hMrl : M rl + 1 ≤ L0) (hS : L0 - M rl ≤ ∑ s, p s) (hz : odZ rl p = 0)
    (y : ODFlat M L0 rl → L)
    (hy : odUnflat M L0 rl y ∈ formZeroSet (arcForm (fidx M L0 rl) M τ) rl)
    (hpat : odPat M L0 rl y = p) : False := by
  classical
  have hpos : ∀ s, 1 ≤ p s := fun s => by
    by_contra h
    have hmem : s ∈ Finset.univ.filter (fun s => p s = 0) := by simp; omega
    unfold odZ at hz
    rw [Finset.card_eq_zero] at hz
    rw [hz] at hmem
    simp at hmem
  have hne : ∀ μ : FamMon M L0 rl, (∀ s : {s : Fin d // s ≠ rl}, fidx M L0 rl μ s.1 = p s) →
      arcP (fidx M L0 rl) M τ rl μ (odUnflat M L0 rl y) ≠ 0 := by
    intro μ hμ
    unfold arcP
    rw [Finset.prod_ne_zero_iff]
    intro s _
    exact facL_ne_zero_of_pat M L0 rl τ μ y s (by rw [hμ s, hpat]) (by rw [hpat]; exact hpos s)
  by_cases hL : L0 ≤ ∑ s, p s
  · let μA : FamMon M L0 rl := ⟨(0, odTup M rl p hp 0 (Nat.zero_le _), ⟨0, by omega⟩),
      Or.inl ⟨rfl, famIdx_odTup_rl M L0 rl p hp 0 _ 0 _, by rw [famS_odTup]; exact hL,
        fun _ => rfl, fun h => by rw [famZ_odTup] at h; omega⟩⟩
    have h0 := arc_eqA (fidx M L0 rl) M τ rl _ hy μA (famIdx_odTup_rl M L0 rl p hp 0 _ 0 _)
    exact hne μA (fun s => famIdx_odTup_ne M L0 rl p hp 0 _ 0 _ s) h0
  · push Not at hL
    have hk0M : L0 - ∑ s, p s ≤ M rl := by omega
    let μB : FamMon M L0 rl := ⟨(1, odTup M rl p hp (L0 - ∑ s, p s) hk0M, ⟨0, by omega⟩),
      Or.inr (Or.inl ⟨rfl, fun r => by
        by_cases hr : r = rl
        · rw [hr, famIdx_odTup_rl]; omega
        · have := famIdx_odTup_ne M L0 rl p hp _ hk0M 1 ⟨0, by omega⟩ ⟨r, hr⟩
          simp only at this; rw [this]; exact hpos _,
        by rw [sum_eq_add_famS M L0 rl, famIdx_odTup_rl, famS_odTup]; omega, rfl⟩)⟩
    have hμBrl : fidx M L0 rl μB rl = L0 - ∑ s, p s := famIdx_odTup_rl M L0 rl p hp _ hk0M 1 _
    have hK := arc_eqK (fidx M L0 rl) M τ rl _ hy ⟨L0 - ∑ s, p s - 1, by omega⟩
    have hmemB : μB ∈ Finset.univ.filter
        (fun μ => fidx M L0 rl μ rl = (⟨L0 - ∑ s, p s - 1, by omega⟩ : Fin (M rl)).val + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hμBrl]
      omega
    rw [Finset.sum_eq_single_of_mem μB hmemB] at hK
    · exact hne μB (fun s => famIdx_odTup_ne M L0 rl p hp _ hk0M 1 _ s)
        ((τ ^ _).injective (hK.trans (map_zero _).symm))
    · intro μ hμmem hμne
      have hk : fidx M L0 rl μ rl = L0 - ∑ s, p s := by
        have := (Finset.mem_filter.mp hμmem).2; simp only at this; omega
      suffices hex : ∃ s, p s < fidx M L0 rl μ s.1 by
        obtain ⟨s, hs⟩ := hex
        rw [arcP_eq_zero_of_lt M L0 rl τ μ y s (by rw [hpat]; exact hs), map_zero]
      by_contra hcon
      push Not at hcon
      have hSμ : famS M L0 rl μ.1 = ∑ s : {s : Fin d // s ≠ rl}, fidx M L0 rl μ s.1 := famS_eq_sum M L0 rl μ.1
      rcases μ.2 with ⟨_, h0, _, _, _⟩ | ⟨htag, _, hsum, hcopy⟩ | ⟨_, _, _, hz1, hle, _⟩
      · have : fidx M L0 rl μ rl = 0 := h0
        omega
      · have hsumS : ∑ s : {s : Fin d // s ≠ rl}, fidx M L0 rl μ s.1 = ∑ s, p s := by
          have h1 : famIdx M L0 μ.1 rl + famS M L0 rl μ.1 = L0 := by
            rw [← sum_eq_add_famS M L0 rl]; exact hsum
          have h2 : famIdx M L0 μ.1 rl = L0 - ∑ s, p s := hk
          have h3 : famS M L0 rl μ.1 = ∑ s : {s : Fin d // s ≠ rl}, fidx M L0 rl μ s.1 := hSμ
          omega
        have heq : ∀ s : {s : Fin d // s ≠ rl}, fidx M L0 rl μ s.1 = p s := by
          by_contra hne2
          push Not at hne2
          obtain ⟨s0, hs0⟩ := hne2
          have := Finset.sum_lt_sum (fun s _ => hcon s)
            ⟨s0, Finset.mem_univ _, lt_of_le_of_ne (hcon s0) hs0⟩
          omega
        apply hμne
        apply Subtype.ext
        refine Prod.ext htag (Prod.ext ?_ (Fin.ext hcopy))
        funext r
        apply Fin.ext
        by_cases hr : r = rl
        · rw [hr]
          change famIdx M L0 μ.1 rl = famIdx M L0 μB.1 rl
          exact hk.trans hμBrl.symm
        · have h1 := famIdx_odTup_ne M L0 rl p hp _ hk0M 1 ⟨0, by omega⟩ ⟨r, hr⟩
          simp only at h1
          change famIdx M L0 μ.1 r = famIdx M L0 μB.1 r
          rw [show famIdx M L0 μB.1 r = p ⟨r, hr⟩ from h1]
          exact heq ⟨r, hr⟩
      · rw [famZ_eq_card] at hz1
        obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hz1
        have hs0' : fidx M L0 rl μ s0.1 = 0 := (Finset.mem_filter.mp hs0).2
        have hlt := Finset.sum_lt_sum (fun s _ => hcon s)
          ⟨s0, Finset.mem_univ _, by rw [hs0']; exact hpos s0⟩
        have h2 : famIdx M L0 μ.1 rl = L0 - ∑ s, p s := hk
        omega

/-- Strata with `S^* ≥ θ` and `z^* ≥ 1`, for any family `Jb` of monomials with input tuple `p`
whose `rl`-entries are `0` or pairwise distinct: the dedicated tuples decouple
(`main.tex` line 295). -/
lemma od_case_blocks (τ : L ≃ₐ[E] L) (p : {s : Fin d // s ≠ rl} → ℕ) (hz1 : 1 ≤ odZ rl p)
    (Jb : Finset (FamMon M L0 rl)) (hJ1 : ∀ μ ∈ Jb, ∀ s : {s : Fin d // s ≠ rl}, fidx M L0 rl μ s.1 = p s)
    (hJ3 : ∀ μ ∈ Jb, ∀ μ' ∈ Jb, μ' ≠ μ →
      fidx M L0 rl μ rl = 0 ∨ fidx M L0 rl μ rl ≠ fidx M L0 rl μ' rl)
    (P : Finset (ODFlat M L0 rl → L))
    (hP : ∀ y ∈ P, odPat M L0 rl y = p ∧
      odUnflat M L0 rl y ∈ formZeroSet (arcForm (fidx M L0 rl) M τ) rl) :
    P.card ≤ (odZ rl p * Fintype.card L ^ (odZ rl p - 1)) ^ Jb.card *
      Fintype.card L ^ (∑ s, p s) * Fintype.card L ^ (odRin M L0 rl - Jb.card * odZ rl p) := by
  classical
  let C : FamMon M L0 rl → (ODFlat M L0 rl → L) → Prop := fun μ y =>
    odPat M L0 rl y = p ∧ (if fidx M L0 rl μ rl = 0 then
      arcP (fidx M L0 rl) M τ rl μ (odUnflat M L0 rl y) = 0
    else ∑ ν ∈ Finset.univ.filter (fun ν => fidx M L0 rl ν rl = fidx M L0 rl μ rl - 1 + 1),
      (τ ^ (pre (fidx M L0 rl) ν rl : ℤ)) (arcP (fidx M L0 rl) M τ rl ν (odUnflat M L0 rl y)) = 0)
  have hded_card : ∀ μ ∈ Jb, (odDed M L0 rl μ).card = odZ rl p := fun μ hμ => by
    rw [card_odDed]
    unfold odZ
    congr 1
    ext s
    simp [hJ1 μ hμ s]
  have hC : ∀ μ ∈ Jb, ∀ y ∈ P, C μ y := by
    intro μ _ y hy
    obtain ⟨hpat, hZ⟩ := hP y hy
    refine ⟨hpat, ?_⟩
    split_ifs with h0
    · exact arc_eqA (fidx M L0 rl) M τ rl _ hZ μ h0
    · exact arc_eqK (fidx M L0 rl) M τ rl _ hZ
        ⟨fidx M L0 rl μ rl - 1, by have := fidx_le M L0 rl μ rl; omega⟩
  have harc_keep : ∀ (μ' : FamMon M L0 rl) (y : ODFlat M L0 rl → L) (ν : FamMon M L0 rl),
      ν ≠ μ' → arcP (fidx M L0 rl) M τ rl ν (odUnflat M L0 rl (keep (odDed M L0 rl μ')ᶜ y)) =
        arcP (fidx M L0 rl) M τ rl ν (odUnflat M L0 rl y) := by
    intro μ' y ν hν
    refine arcP_congr M L0 rl τ ν _ _ (fun s i => by simp [keep, not_mem_odDed_inl]) ?_
    intro a ha
    have : a ∉ odDed M L0 rl μ' := Finset.disjoint_left.mp (odDed_disjoint M L0 rl hν) ha
    simp [keep, this]
  have hpat_keep : ∀ (μ' : FamMon M L0 rl) (y : ODFlat M L0 rl → L),
      odPat M L0 rl (keep (odDed M L0 rl μ')ᶜ y) = odPat M L0 rl y := fun μ' y =>
    odPat_congr M L0 rl _ _ (fun s i => by simp [keep, not_mem_odDed_inl])
  have hloc : ∀ μ ∈ Jb, ∀ μ' ∈ Jb, μ' ≠ μ → ∀ y,
      (C μ (keep (odDed M L0 rl μ')ᶜ y) ↔ C μ y) := by
    intro μ hμ μ' hμ' hne y
    simp only [C, hpat_keep]
    split_ifs with h0
    · rw [harc_keep μ' y μ (Ne.symm hne)]
    · have hne2 := (hJ3 μ hμ μ' hμ' hne).resolve_left h0
      rw [Finset.sum_congr rfl fun ν hν => by
        rw [harc_keep μ' y ν (fun h => by
          rw [h] at hν
          have := (Finset.mem_filter.mp hν).2
          omega)]]
  have hg : ∀ μ ∈ Jb, ∀ y : ODFlat M L0 rl → L, ((supported (odDed M L0 rl μ)).filter fun u =>
      C μ (merge (odDed M L0 rl μ) u y)).card ≤ odZ rl p * Fintype.card L ^ (odZ rl p - 1) := by
    intro μ hμ y
    have hpat_merge : ∀ u, odPat M L0 rl (merge (odDed M L0 rl μ) u y) = odPat M L0 rl y :=
      fun u => odPat_congr M L0 rl _ _ (fun s i => by simp [merge, not_mem_odDed_inl])
    have hD : (odDed M L0 rl μ).Nonempty := Finset.card_pos.mp (by rw [hded_card μ hμ]; omega)
    have hbound : ∀ b : L, ((supported (odDed M L0 rl μ)).filter fun u =>
        ∏ a ∈ odDed M L0 rl μ, u a = b).card ≤ odZ rl p * Fintype.card L ^ (odZ rl p - 1) :=
      fun b => (card_prod_eq_le _ hD b).trans (le_of_eq (by rw [hded_card μ hμ]))
    by_cases hpy : odPat M L0 rl y = p
    · let c : L := ∏ s ∈ Finset.univ.filter (fun s : {s : Fin d // s ≠ rl} =>
        fidx M L0 rl μ s.1 ≠ 0), facL (fidx M L0 rl) M τ μ s.1 (odUnflat M L0 rl y s)
      have hcne : c ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro s hs
        have h1 : fidx M L0 rl μ s.1 = odPat M L0 rl y s := by rw [hpy, hJ1 μ hμ s]
        exact facL_ne_zero_of_pat M L0 rl τ μ y s h1
          (by have := (Finset.mem_filter.mp hs).2; omega)
      have hfac : ∀ u, arcP (fidx M L0 rl) M τ rl μ
          (odUnflat M L0 rl (merge (odDed M L0 rl μ) u y)) = c * ∏ a ∈ odDed M L0 rl μ, u a :=
        fun u => arcP_merge M L0 rl τ μ y u
      by_cases h0 : fidx M L0 rl μ rl = 0
      · refine le_trans (Finset.card_le_card fun u hu => ?_) (hbound 0)
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, ?_⟩
        have h2 := hu.2.2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0), hfac] at h2
        exact (mul_eq_zero.mp h2).resolve_left hcne
      · let S0 := Finset.univ.filter (fun ν => fidx M L0 rl ν rl = fidx M L0 rl μ rl - 1 + 1)
        let B : L := ∑ ν ∈ S0.erase μ,
          (τ ^ (pre (fidx M L0 rl) ν rl : ℤ)) (arcP (fidx M L0 rl) M τ rl ν (odUnflat M L0 rl y))
        refine le_trans (Finset.card_le_card fun u hu => ?_)
          (hbound (c⁻¹ * (τ ^ (-(pre (fidx M L0 rl) μ rl : ℤ))) (-B)))
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, ?_⟩
        have h2 := hu.2.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h2
        have hmem : μ ∈ S0 := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [← Finset.add_sum_erase S0 _ hmem] at h2
        have hrest : ∑ ν ∈ S0.erase μ, (τ ^ (pre (fidx M L0 rl) ν rl : ℤ))
            (arcP (fidx M L0 rl) M τ rl ν (odUnflat M L0 rl (merge (odDed M L0 rl μ) u y))) = B := by
          refine Finset.sum_congr rfl fun ν hν => ?_
          rw [arcP_congr M L0 rl τ ν (merge (odDed M L0 rl μ) u y) y
            (fun s i => by simp [merge, not_mem_odDed_inl]) (fun a ha => by
              have : a ∉ odDed M L0 rl μ :=
                Finset.disjoint_left.mp (odDed_disjoint M L0 rl (Finset.ne_of_mem_erase hν)) ha
              simp [merge, this])]
        rw [hrest, hfac] at h2
        have h3 : (τ ^ (pre (fidx M L0 rl) μ rl : ℤ)) (c * ∏ a ∈ odDed M L0 rl μ, u a) = -B :=
          eq_neg_of_add_eq_zero_left h2
        have h4 : c * ∏ a ∈ odDed M L0 rl μ, u a = (τ ^ (-(pre (fidx M L0 rl) μ rl : ℤ))) (-B) := by
          rw [← h3, ← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        rw [← h4, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hC'
      exact hpy (by rw [← hpat_merge u]; exact hC'.1)
  have h1 := card_le_blocks Jb (odDed M L0 rl) C hloc
    (fun _ => odZ rl p * Fintype.card L ^ (odZ rl p - 1)) hg P hC
  rw [Finset.prod_const] at h1
  have hP1 : ∀ y ∈ P.image (keep (Jb.biUnion (odDed M L0 rl))ᶜ), odPat M L0 rl y = p := by
    intro y hy
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    rw [← (hP y0 hy0).1]
    exact odPat_congr M L0 rl _ _ (fun s i => by
      have : (⟨s, Sum.inl i⟩ : ODFlat M L0 rl) ∉ Jb.biUnion (odDed M L0 rl) := by
        rw [Finset.mem_biUnion]; rintro ⟨μ, _, hμ⟩; exact not_mem_odDed_inl M L0 rl μ s i hμ
      simp [keep, this])
  have h2 := od_main_blocks M L0 rl p _ hP1
  have hsubaux : Jb.biUnion (odDed M L0 rl) ⊆ odAux M L0 rl :=
    Finset.biUnion_subset.mpr fun μ _ => odDed_subset_aux M L0 rl μ
  have hcardU : (Jb.biUnion (odDed M L0 rl)).card = Jb.card * odZ rl p := by
    rw [Finset.card_biUnion (fun μ _ μ' _ hne => odDed_disjoint M L0 rl hne),
      Finset.sum_congr rfl hded_card, Finset.sum_const, smul_eq_mul]
  have h3 : ((P.image (keep (Jb.biUnion (odDed M L0 rl))ᶜ)).image
      (keep (Finset.univ.biUnion (odMainB M L0 rl))ᶜ)).card ≤
      Fintype.card L ^ (odRin M L0 rl - Jb.card * odZ rl p) := by
    have hsub : (P.image (keep (Jb.biUnion (odDed M L0 rl))ᶜ)).image
        (keep (Finset.univ.biUnion (odMainB M L0 rl))ᶜ) ⊆
        supported (odAux M L0 rl \ Jb.biUnion (odDed M L0 rl)) := by
      intro u hu
      obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hy1
      rw [keep_compl_keep_compl]
      refine supported_mono (fun a ha => ?_) (keep_mem_supported _ y0)
      rw [Finset.mem_compl, Finset.mem_union, not_or] at ha
      rw [Finset.mem_sdiff]
      exact ⟨compl_mainB_subset_aux M L0 rl (Finset.mem_compl.mpr ha.2), ha.1⟩
    calc _ ≤ (supported (L := L) (odAux M L0 rl \ Jb.biUnion (odDed M L0 rl))).card :=
          Finset.card_le_card hsub
      _ = _ := by rw [card_supported, Finset.card_sdiff_of_subset hsubaux, card_odAux, hcardU]
  calc P.card ≤ (odZ rl p * Fintype.card L ^ (odZ rl p - 1)) ^ Jb.card *
        (P.image (keep (Jb.biUnion (odDed M L0 rl))ᶜ)).card := h1
    _ ≤ (odZ rl p * Fintype.card L ^ (odZ rl p - 1)) ^ Jb.card *
        ((∏ s : {s : Fin d // s ≠ rl}, Fintype.card L ^ p s) *
          Fintype.card L ^ (odRin M L0 rl - Jb.card * odZ rl p)) :=
        Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3))
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; ring

end Cases

end OrderDCount

end TensorRanksII
