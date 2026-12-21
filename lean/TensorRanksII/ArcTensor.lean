/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Defs
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# General cyclic-arc tensors (Section 2, `main.tex` lines 230–275)

Fix a finite type `Mon` of monomials, an index tuple `idx μ : Fin d → ℕ` for each monomial
(the tuple `(i_1(μ), …, i_d(μ))` of `main.tex` line 238), and caps `cap r` with `idx μ r ≤ cap r`.
For a field extension `K / F` with `σ ∈ Aut(K / F)`, mode `r` has `cap r` main coordinates
`x_r^{(i)} ∈ K` (`1 ≤ i ≤ cap r`) and one dedicated auxiliary coordinate `x_r^{(0, μ)} ∈ K` for every
monomial with `idx μ r = 0` (`main.tex` line 245). With prefix sums `s_r(μ) = ∑_{u < r} i_u(μ)` and
factors `f_{r,μ}(x_r) = σ^{-s_r(μ)}(x_r^{(i_r(μ))})` (main) or `x_r^{(0,μ)}` (auxiliary), the
cyclic-arc form is `T(x_1, …, x_d) = ∑_μ Tr_{K/F}(∏_r f_{r,μ}(x_r))` (`main.tex` line 255).

* `arcForm`, `arcTensor`: the form (as an `F`-multilinear map) and its coefficient tensor in the
  basis of each mode induced by an `F`-basis `bK` of `K`.
* `arcTensor_sliceRank_le`: **Lemma 2.1(2)** in general form, `SR_F(T) ≤ L0 · (∑_r cap r + 1 - L0)`
  whenever every monomial has `∑_r i_r(μ) ≥ L0 = [K : F]` (greedy coordinate cover).
* `arcTensor_baseChange_sliceRank_le`: **Lemma 2.1(1)** in general form: for a cyclic Galois
  extension `K / F` of degree `L0` with generator `σ` and any `F`-algebra map `τ₀ : K → E` into a
  field `E`, `SR_E(T_E) ≤ ∑_r ∑_{i < cap r} (i + 1)` (the arc cover `𝒮`).
* `arcTensor_baseChange`: compatibility of `arcTensor` with base change along a ring map
  `ι : K → L` intertwining `σ` and `τ` and the two traces.
-/

open scoped BigOperators

namespace TensorRanksII

section ArcData

variable {d : ℕ} {Mon : Type*}
variable (idx : Mon → Fin d → ℕ) (cap : Fin d → ℕ)

/-- Coordinates of mode `r`: main coordinates `x_r^{(i)}`, `1 ≤ i ≤ cap r` (stored as
`i - 1 : Fin (cap r)`), and one dedicated auxiliary coordinate `x_r^{(0, μ)}` for each monomial `μ`
with `idx μ r = 0`. -/
abbrev Coord (r : Fin d) := Fin (cap r) ⊕ {μ : Mon // idx μ r = 0}

/-- Coefficient index of mode `r`: a coordinate together with an index of an `F`-basis of `K`. -/
abbrev ArcIdx (L0 : ℕ) (r : Fin d) := Σ _ : Coord idx cap r, Fin L0

/-- Prefix sums `s_r(μ) = ∑_{u < r} i_u(μ)`. -/
def pre (μ : Mon) (r : Fin d) : ℕ := ∑ u ∈ Finset.univ.filter (fun u => u < r), idx μ u

lemma pre_add_self (μ : Mon) (r : Fin d) :
    pre idx μ r + idx μ r = ∑ u ∈ Finset.univ.filter (fun u => u ≤ r), idx μ u := by
  unfold pre
  have hset : Finset.univ.filter (fun u : Fin d => u ≤ r) =
      insert r (Finset.univ.filter (fun u => u < r)) := by
    ext u; simp [le_iff_eq_or_lt]
  rw [hset, Finset.sum_insert (by simp), add_comm]

lemma pre_succ (μ : Mon) (r : Fin d) (h : r.val + 1 < d) :
    pre idx μ ⟨r.val + 1, h⟩ = pre idx μ r + idx μ r := by
  rw [pre_add_self]
  unfold pre
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

lemma pre_eq_zero (μ : Mon) (r : Fin d) (h : r.val = 0) : pre idx μ r = 0 := by
  unfold pre
  refine Finset.sum_eq_zero fun u hu => ?_
  have hu' : u < r := (Finset.mem_filter.mp hu).2
  exact absurd (Fin.lt_def.mp hu') (by omega)

/-- If `m < ∑_r i_r(μ)`, some mode `r` has `m < s_r(μ) + i_r(μ)`. -/
lemma exists_cover_mode [NeZero d] (μ : Mon) {m : ℕ} (hm : m < ∑ r, idx μ r) :
    ∃ r, m < pre idx μ r + idx μ r := by
  refine ⟨⟨d - 1, by have := NeZero.pos d; omega⟩, ?_⟩
  rw [pre_add_self]
  have : Finset.univ.filter (fun u : Fin d => u ≤ ⟨d - 1, by have := NeZero.pos d; omega⟩) =
      Finset.univ := by
    ext u; simp [Fin.le_def]; omega
  rwa [this]

/-- The first mode `r` (in the order of `Fin d`) with `m < s_r(μ) + i_r(μ)`. -/
noncomputable def firstMode [NeZero d] (μ : Mon) (m : ℕ) : Fin d := by
  classical
  exact if h : (Finset.univ.filter (fun r => m < pre idx μ r + idx μ r)).Nonempty then
    (Finset.univ.filter (fun r => m < pre idx μ r + idx μ r)).min' h else 0

lemma firstMode_spec [NeZero d] (μ : Mon) {m : ℕ} (hm : m < ∑ r, idx μ r) :
    pre idx μ (firstMode idx μ m) ≤ m ∧
      m < pre idx μ (firstMode idx μ m) + idx μ (firstMode idx μ m) := by
  classical
  obtain ⟨r1, hr1⟩ := exists_cover_mode idx μ hm
  have hne : (Finset.univ.filter (fun r => m < pre idx μ r + idx μ r)).Nonempty :=
    ⟨r1, by simp [hr1]⟩
  have hfm : firstMode idx μ m = (Finset.univ.filter (fun r => m < pre idx μ r + idx μ r)).min' hne := by
    unfold firstMode; simp [hne]
  set r0 := firstMode idx μ m with hr0
  have hmem : m < pre idx μ r0 + idx μ r0 := by
    have := Finset.min'_mem _ hne
    rw [← hfm] at this
    simpa using this
  have hmin : ∀ r, r < r0 → pre idx μ r + idx μ r ≤ m := by
    intro r hr
    by_contra hcon
    have : r0 ≤ r := by
      rw [hfm]; exact Finset.min'_le _ r (by simp; omega)
    exact absurd hr (not_lt.mpr this)
  refine ⟨?_, hmem⟩
  by_cases h0 : r0.val = 0
  · rw [pre_eq_zero idx μ r0 h0]; exact Nat.zero_le m
  · have hlt : r0.val - 1 + 1 < d := by have := r0.isLt; omega
    have hsucc := pre_succ idx μ ⟨r0.val - 1, by omega⟩ hlt
    have hr0eq : (⟨r0.val - 1 + 1, hlt⟩ : Fin d) = r0 := Fin.ext (by simp; omega)
    rw [hr0eq] at hsucc
    rw [hsucc]
    exact hmin ⟨r0.val - 1, by omega⟩ (Fin.lt_def.mpr (show r0.val - 1 < r0.val by omega))

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The mode-`r` factor `f_{r,μ}` of the monomial `μ` (`main.tex` lines 246–252), as an `F`-linear map
on the mode-`r` coordinates. -/
noncomputable def facL (σ : K ≃ₐ[F] K) (μ : Mon) (r : Fin d) : (Coord idx cap r → K) →ₗ[F] K :=
  if h : idx μ r = 0 then
    LinearMap.proj (R := F) (φ := fun _ : Coord idx cap r => K) (Sum.inr ⟨μ, h⟩)
  else if h' : idx μ r - 1 < cap r then
    (σ ^ (-(pre idx μ r : ℤ))).toLinearMap ∘ₗ
      LinearMap.proj (R := F) (φ := fun _ : Coord idx cap r => K) (Sum.inl ⟨idx μ r - 1, h'⟩)
  else 0

lemma facL_aux (σ : K ≃ₐ[F] K) (μ : Mon) (r : Fin d) (h : idx μ r = 0) (v : Coord idx cap r → K) :
    facL idx cap σ μ r v = v (Sum.inr ⟨μ, h⟩) := by
  simp [facL, h]

lemma facL_main (σ : K ≃ₐ[F] K) (μ : Mon) (r : Fin d) (h : idx μ r ≠ 0) (h' : idx μ r - 1 < cap r)
    (v : Coord idx cap r → K) :
    facL idx cap σ μ r v = (σ ^ (-(pre idx μ r : ℤ))) (v (Sum.inl ⟨idx μ r - 1, h'⟩)) := by
  simp [facL, h, h']

variable [Fintype Mon] [DecidableEq Mon]

/-- The cyclic-arc form `T(x_1, …, x_d) = ∑_μ Tr_{K/F}(∏_r f_{r,μ}(x_r))` (`main.tex` line 255). -/
noncomputable def arcForm (σ : K ≃ₐ[F] K) : MultilinearMap F (fun r => Coord idx cap r → K) F :=
  ∑ μ, (Algebra.trace F K).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra F (Fin d) K).compLinearMap (fun r => facL idx cap σ μ r))

omit [DecidableEq Mon] in
lemma arcForm_apply (σ : K ≃ₐ[F] K) (x : ∀ r, Coord idx cap r → K) :
    arcForm idx cap σ x = ∑ μ, Algebra.trace F K (∏ r, facL idx cap σ μ r (x r)) := by
  simp [arcForm, MultilinearMap.mkPiAlgebra_apply]

/-- The `F`-basis of the mode-`r` space `Coord r → K` induced by an `F`-basis `bK` of `K`. -/
noncomputable def arcBasis {L0 : ℕ} (bK : Module.Basis (Fin L0) F K) (r : Fin d) :
    Module.Basis (ArcIdx idx cap L0 r) F (Coord idx cap r → K) :=
  Pi.basis (fun _ => bK)

/-- The coefficient tensor of the cyclic-arc form in the bases `arcBasis bK`. -/
noncomputable def arcTensor (σ : K ≃ₐ[F] K) {L0 : ℕ} (bK : Module.Basis (Fin L0) F K) :
    TensorD F (fun r => ArcIdx idx cap L0 r) :=
  coeffTensor (arcForm idx cap σ) (fun r => arcBasis idx cap bK r)

lemma arcTensor_apply (σ : K ≃ₐ[F] K) {L0 : ℕ} (bK : Module.Basis (Fin L0) F K)
    (ii : ∀ r, ArcIdx idx cap L0 r) :
    arcTensor idx cap σ bK ii =
      ∑ μ, Algebra.trace F K (∏ r, facL idx cap σ μ r (Pi.single (ii r).1 (bK (ii r).2))) := by
  unfold arcTensor coeffTensor arcBasis
  rw [arcForm_apply]
  simp only [Pi.basis_apply]

/-- Greedy choice of thresholds: below any `N ≤ ∑ c`, there are `b ≤ c` with `∑ b = N`. -/
lemma exists_le_sum_eq {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℕ) :
    ∀ N, N ≤ ∑ a ∈ s, c a → ∃ b : α → ℕ, (∀ a, b a ≤ c a) ∧ ∑ a ∈ s, b a = N := by
  induction s using Finset.induction_on with
  | empty =>
    intro N hN
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    simp at hN ⊢; omega
  | insert a s ha ih =>
    intro N hN
    rw [Finset.sum_insert ha] at hN
    obtain ⟨b', hb'le, hb'sum⟩ := ih (N - min N (c a)) (by omega)
    refine ⟨fun x => if x = a then min N (c a) else b' x, fun x => ?_, ?_⟩
    · by_cases hx : x = a
      · subst hx; simp
      · simp [hx, hb'le x]
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hs : ∑ x ∈ s, (if x = a then min N (c a) else b' x) = ∑ x ∈ s, b' x :=
        Finset.sum_congr rfl fun x hx => by
          have : x ≠ a := fun h => ha (h ▸ hx)
          simp [this]
      rw [hs, hb'sum]; omega

/-- **Lemma 2.1(2)**, general form: if every monomial has `∑_r i_r(μ) > ∑_r b r` for thresholds
`b ≤ cap`, the main coordinates `x_r^{(i)}` with `i > b r` cover `T`, so
`SR_F(T) ≤ ∑_r (cap r - b r) · L0`. -/
theorem arcTensor_sliceRank_le_cover (σ : K ≃ₐ[F] K) {L0 : ℕ} (bK : Module.Basis (Fin L0) F K)
    (hcap : ∀ μ r, idx μ r ≤ cap r) (b : Fin d → ℕ) (hb : ∀ μ, ∑ r, b r < ∑ r, idx μ r) :
    sliceRank (arcTensor idx cap σ bK) ≤ ∑ r, (cap r - b r) * L0 := by
  classical
  let C : ∀ r, Finset (ArcIdx idx cap L0 r) := fun r =>
    Finset.univ.filter fun a => ∃ i : Fin (cap r), a.1 = Sum.inl i ∧ b r ≤ i.val
  have hcard : ∀ r, (C r).card ≤ (cap r - b r) * L0 := by
    intro r
    let D : Finset (Fin (cap r)) := Finset.univ.filter fun i => b r ≤ i.val
    have hsub : C r ⊆ (D ×ˢ (Finset.univ : Finset (Fin L0))).image
        (fun p => (⟨Sum.inl p.1, p.2⟩ : ArcIdx idx cap L0 r)) := by
      intro a ha
      obtain ⟨i, hi, hbi⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_image.mpr ⟨(i, a.2), by simp [D, hbi], ?_⟩
      rcases a with ⟨c, t⟩
      simp only at hi; subst hi; rfl
    have hD : D.card = cap r - b r := by
      have hmap : D.map Fin.valEmbedding = Finset.Ico (b r) (cap r) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, D,
          Fin.valEmbedding_apply, Finset.mem_Ico]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
      rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
    calc (C r).card ≤ ((D ×ˢ (Finset.univ : Finset (Fin L0))).image _).card :=
          Finset.card_le_card hsub
      _ ≤ (D ×ˢ (Finset.univ : Finset (Fin L0))).card := Finset.card_image_le
      _ = (cap r - b r) * L0 := by rw [Finset.card_product, hD, Finset.card_univ, Fintype.card_fin]
  refine (sliceRank_le_of_cover C _ ?_).trans (Finset.sum_le_sum fun r _ => hcard r)
  intro ii hii
  rw [arcTensor_apply]
  refine Finset.sum_eq_zero fun μ _ => ?_
  obtain ⟨r, _, hr⟩ := Finset.exists_lt_of_sum_lt (hb μ)
  have hne : idx μ r ≠ 0 := by omega
  have hlt : idx μ r - 1 < cap r := by have := hcap μ r; omega
  have hfac : facL idx cap σ μ r (Pi.single (ii r).1 (bK (ii r).2)) = 0 := by
    rw [facL_main idx cap σ μ r hne hlt]
    have hneq : (ii r).1 ≠ Sum.inl ⟨idx μ r - 1, hlt⟩ := by
      intro heq
      apply hii r
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨idx μ r - 1, hlt⟩, heq, by simp; omega⟩
    simp only [Pi.single_apply, Ne.symm hneq, ↓reduceIte, map_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ r) hfac, map_zero]

/-- **Lemma 2.1(2)**, general form with greedy thresholds: if `∑_r i_r(μ) ≥ L0` for every monomial
and `L0 ≤ ∑_r cap r + 1`, then `SR_F(T) ≤ L0 · (∑_r cap r + 1 - L0)`. -/
theorem arcTensor_sliceRank_le (σ : K ≃ₐ[F] K) {L0 : ℕ} (bK : Module.Basis (Fin L0) F K)
    (hcap : ∀ μ r, idx μ r ≤ cap r) (hsum : ∀ μ, L0 ≤ ∑ r, idx μ r) (hL0 : 1 ≤ L0)
    (hcapsum : L0 ≤ ∑ r, cap r + 1) :
    sliceRank (arcTensor idx cap σ bK) ≤ L0 * (∑ r, cap r + 1 - L0) := by
  obtain ⟨b, hble, hbsum⟩ := exists_le_sum_eq (Finset.univ : Finset (Fin d)) cap (L0 - 1) (by omega)
  have hb : ∀ μ, ∑ r, b r < ∑ r, idx μ r := fun μ => by have := hsum μ; omega
  refine (arcTensor_sliceRank_le_cover idx cap σ bK hcap b hb).trans (le_of_eq ?_)
  have hsub : ∑ r, (cap r - b r) = ∑ r, cap r - ∑ r, b r := by
    have h1 : ∑ r, (cap r - b r) + ∑ r, b r = ∑ r, cap r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hble r)
    omega
  rw [← Finset.sum_mul, hsub, hbsum, mul_comm]
  congr 1; omega

/-- The arc cover index set of mode `r`: pairs `(i, j)` with `0 ≤ j ≤ i < cap r`, standing for the
`F̄`-linear form `(x_r^{(i+1)})_j` (`main.tex` line 270). -/
def arcCoverIdx (r : Fin d) : Finset (ℕ × ℕ) :=
  (Finset.range (cap r)).biUnion fun i => (Finset.range (i + 1)).image (Prod.mk i)

lemma card_arcCoverIdx (r : Fin d) :
    (arcCoverIdx cap r).card = ∑ i ∈ Finset.range (cap r), (i + 1) := by
  unfold arcCoverIdx
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.ext_iff.mp h).2), Finset.card_range]
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp hx₂
    exact (Prod.ext_iff.mp h).1.symm

lemma mem_arcCoverIdx (r : Fin d) {i j : ℕ} (hi : i < cap r) (hj : j ≤ i) :
    (i, j) ∈ arcCoverIdx cap r := by
  unfold arcCoverIdx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩⟩

/-- **Lemma 2.1(1)**, general form: for a cyclic Galois extension `K / F` of degree `L0` with
generator `σ`, and any `F`-algebra map `τ₀ : K → E` into a field `E`, if every monomial has
`∑_r i_r(μ) ≥ L0`, then `SR_E(T_E) ≤ ∑_r ∑_{i < cap r} (i + 1)`: each of the `L0` conjugate terms of
`μ` contains a coordinate `(x_r^{(i)})_j` with `0 ≤ j < i` (the cover `𝒮` of `main.tex` line 270). -/
theorem arcTensor_baseChange_sliceRank_le [NeZero d] [FiniteDimensional F K] [IsGalois F K]
    {L0 : ℕ} (hdim : Module.finrank F K = L0) (σ : K ≃ₐ[F] K)
    (hσ : ∀ g : K ≃ₐ[F] K, ∃ m : Fin L0, g = σ ^ m.val)
    {E : Type*} [Field E] [Algebra F E] (τ₀ : K →ₐ[F] E) (bK : Module.Basis (Fin L0) F K)
    (hsum : ∀ μ, L0 ≤ ∑ r, idx μ r) (hcap : ∀ μ r, idx μ r ≤ cap r) :
    sliceRank (baseChange (algebraMap F E) (arcTensor idx cap σ bK)) ≤
      ∑ r, ∑ i ∈ Finset.range (cap r), (i + 1) := by
  classical
  -- the trace as a sum over the cyclic Galois group
  have hcard_gal : Fintype.card (K ≃ₐ[F] K) = L0 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F K, hdim]
  have hbij : Function.Bijective (fun m : Fin L0 => σ ^ m.val) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun g => ?_, by
      rw [Fintype.card_fin, hcard_gal]⟩
    obtain ⟨m, rfl⟩ := hσ g; exact ⟨m, rfl⟩
  have htrace : ∀ a : K, algebraMap F E (Algebra.trace F K a) =
      ∑ m : Fin L0, τ₀ ((σ ^ m.val) a) := fun a => by
    have h1 : algebraMap F E (Algebra.trace F K a) = τ₀ (algebraMap F K (Algebra.trace F K a)) :=
      (τ₀.commutes _).symm
    rw [h1, _root_.trace_eq_sum_automorphisms (K := F) (L := K) a, map_sum]
    exact (Fintype.sum_bijective (fun m : Fin L0 => σ ^ m.val) hbij
      (fun m => τ₀ ((σ ^ m.val) a)) (fun g => τ₀ (g a)) (fun _ => rfl)).symm
  -- notation
  let ev : ∀ r, ArcIdx idx cap L0 r → Coord idx cap r → K := fun r a => Pi.single a.1 (bK a.2)
  let term : (∀ r, ArcIdx idx cap L0 r) → Mon × Fin L0 → Fin d → E := fun ii μm r =>
    τ₀ ((σ ^ μm.2.val) (facL idx cap σ μm.1 r (ev r (ii r))))
  let A : Mon × Fin L0 → Σ _ : Fin d, ℕ × ℕ := fun μm =>
    ⟨firstMode idx μm.1 μm.2.val, (idx μm.1 (firstMode idx μm.1 μm.2.val) - 1,
      μm.2.val - pre idx μm.1 (firstMode idx μm.1 μm.2.val))⟩
  let ℓ : ∀ r : Fin d, ℕ × ℕ → (Coord idx cap r → K) → E := fun r p v =>
    if h : p.1 < cap r then τ₀ ((σ ^ p.2) (v (Sum.inl ⟨p.1, h⟩))) else 0
  let G : ∀ _ : Fin d, ℕ × ℕ → (∀ r, ArcIdx idx cap L0 r) → E := fun r p ii =>
    ∑ μm ∈ Finset.univ.filter (fun μm => A μm = ⟨r, p⟩),
      ∏ r' ∈ Finset.univ.erase r, term ii μm r'
  -- every conjugate term is assigned to an arc-cover coordinate
  have hvalid : ∀ (ii : ∀ r, ArcIdx idx cap L0 r) (μm : Mon × Fin L0) (r : Fin d) (p : ℕ × ℕ),
      A μm = ⟨r, p⟩ → p ∈ arcCoverIdx cap r ∧ term ii μm r = ℓ r p (ev r (ii r)) := by
    intro ii μm r p hA
    have hm : μm.2.val < ∑ r, idx μm.1 r := lt_of_lt_of_le μm.2.isLt (hsum μm.1)
    obtain ⟨hpre, hlt⟩ := firstMode_spec idx μm.1 hm
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hA
    have h2' := eq_of_heq h2
    subst h1
    subst h2'
    set r0 := firstMode idx μm.1 μm.2.val
    have hne : idx μm.1 r0 ≠ 0 := by omega
    have hcl : idx μm.1 r0 - 1 < cap r0 := by have := hcap μm.1 r0; omega
    refine ⟨mem_arcCoverIdx cap r0 hcl (by omega), ?_⟩
    simp only [term, ℓ, hcl, ↓reduceDIte]
    rw [facL_main idx cap σ μm.1 r0 hne hcl]
    have hpow : σ ^ μm.2.val * σ ^ (-(pre idx μm.1 r0 : ℤ)) =
        σ ^ (μm.2.val - pre idx μm.1 r0) := by
      rw [← zpow_natCast σ μm.2.val, ← zpow_add, ← zpow_natCast σ (μm.2.val - pre idx μm.1 r0),
        Nat.cast_sub hpre, sub_eq_add_neg]
    rw [← AlgEquiv.mul_apply, hpow]
  -- coefficient formula
  have hcoef : ∀ ii, baseChange (algebraMap F E) (arcTensor idx cap σ bK) ii =
      ∑ μm : Mon × Fin L0, ∏ r, term ii μm r := by
    intro ii
    unfold baseChange
    rw [arcTensor_apply, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [htrace]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_prod, map_prod]
  -- decomposition into slices
  have hdecomp : ∀ ii, baseChange (algebraMap F E) (arcTensor idx cap σ bK) ii =
      ∑ r, ∑ p ∈ arcCoverIdx cap r, ℓ r p (ev r (ii r)) * G r p ii := by
    intro ii
    have hmaps : ∀ μm ∈ (Finset.univ : Finset (Mon × Fin L0)),
        A μm ∈ Finset.univ.sigma (fun r => arcCoverIdx cap r) := fun μm _ => by
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, (hvalid ii μm (A μm).1 (A μm).2 rfl).1⟩
    rw [hcoef ii, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μm hμm => ?_
    have hA : A μm = ⟨r, p⟩ := (Finset.mem_filter.mp hμm).2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), (hvalid ii μm r p hA).2]
  have hdec := hasSliceDecomp_of_sum (β := fun _ => ℕ × ℕ) (fun r => arcCoverIdx cap r)
    (fun r p a => ℓ r p (ev r a)) (fun r p ii => G r p ii) ?_ _ hdecomp
  · refine (sliceRank_le_of_decomp hdec).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r _ => card_arcCoverIdx cap r
  · intro r p ii jj hij
    simp only [G]
    refine Finset.sum_congr rfl fun μm _ => Finset.prod_congr rfl fun r' hr' => ?_
    simp only [term]
    rw [hij r' (Finset.ne_of_mem_erase hr')]

/-- Compatibility of `arcTensor` with base change along a ring map `ι : K → L` (over fields
`F → E`) that intertwines `σ` with `τ` and `Tr_{K/F}` with `Tr_{L/E}`, and sends the basis `bK`
to the basis `bL`. -/
theorem arcTensor_baseChange {E L : Type*} [Field E] [Field L] [Algebra E L] [Algebra F E]
    (σ : K ≃ₐ[F] K) (τ : L ≃ₐ[E] L) (ι : K →+* L)
    (hτι : ∀ (k : ℤ) (a : K), (τ ^ k) (ι a) = ι ((σ ^ k) a))
    (htr : ∀ a : K, Algebra.trace E L (ι a) = algebraMap F E (Algebra.trace F K a))
    {L0 : ℕ} (bK : Module.Basis (Fin L0) F K) (bL : Module.Basis (Fin L0) E L)
    (hb : ∀ t, bL t = ι (bK t)) :
    baseChange (algebraMap F E) (arcTensor idx cap σ bK) = arcTensor idx cap τ bL := by
  classical
  funext ii
  unfold baseChange
  rw [arcTensor_apply, arcTensor_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← htr, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have hsingle : ∀ c' : Coord idx cap r,
      ι ((Pi.single (ii r).1 (bK (ii r).2) : Coord idx cap r → K) c') =
        (Pi.single (ii r).1 (bL (ii r).2) : Coord idx cap r → L) c' := by
    intro c'
    by_cases hc : c' = (ii r).1
    · subst hc; simp [hb]
    · simp [hc]
  by_cases h0 : idx μ r = 0
  · rw [facL_aux idx cap σ μ r h0, facL_aux idx cap τ μ r h0, hsingle]
  · by_cases h1 : idx μ r - 1 < cap r
    · rw [facL_main idx cap σ μ r h0 h1, facL_main idx cap τ μ r h0 h1, ← hτι, hsingle]
    · simp [facL, h0, h1]

end ArcData

end TensorRanksII
