/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Weighted
import TensorRanksII.ArcTensor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Block

/-!
# The `F̄`-cover as a change of basis: `rk^α_G(T) ≤ ∑_r α_r s_r` (`main.tex` lines 268–272, 371)

The proof of Lemma 2.1(1) writes `T_{F̄}` as a sum of slices `ℓ_{r,(i,j)}(x_r) G_{r,(i,j)}(x)` over the
arc cover `𝒮` (`(i, j)` with `0 ≤ j ≤ i < cap r`), where `ℓ_{r,(i,j)}` reads the `i`-th main
coordinate of mode `r` through the embedding `τ₀ ∘ σ^j`. Here these slices become coordinate slices
after an explicit change of basis `g ∈ ∏_r GL(F̄)`: on each main block, `g_r` is the inverse of the
embedding matrix `(τ₀(σ^j(b_t)))_{t,j}`, which is invertible by Dedekind's independence of
characters. Hence `supp(g · T_{F̄})` is covered by `s_r = ∑_{i < cap r} (i + 1)` coordinates in mode
`r`, and Derksen's linear-programming characterization over `F̄` together with his base-change
invariance give `rk^α_{G,F}(T) ≤ ∑_r α_r s_r` (`main.tex` line 371, [Der22, Theorem 2.5, §3.1,
Proposition 3.6]).

* `glActD_eq_zero_of_cover`: if each transformed slice vector `g_r v_{r,l}` vanishes off `C_r`, then
  `g · T` vanishes off `⋃_r {i : i_r ∈ C_r}`.
* `arcTensor_baseChange_decomp`: the slice decomposition of `T_E` with explicit functionals `arcEll`.
* `embMat_det_ne_zero`: the embedding matrix is invertible.
* `rkG_arcTensor_le`: `rk^α_{G,F}(T) ≤ ∑_r α_r ∑_{i < cap r} (i + 1)`, assuming the named premise
  `H_Derksen_BaseChangeD` (Derksen's base-change invariance `rk^α_{G,F}(T) = rk^α_{G,F̄}(T_{F̄})`).
-/

open scoped BigOperators

namespace TensorRanksII

section CoverZero

variable {d : ℕ} {J : Fin d → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
variable {F : Type*} [CommRing F]

/-- If `T(i) = ∑_r ∑_{l ∈ P_r} v_{r,l}(i_r) W_{r,l}(i)` (with `W_{r,l}` independent of `i_r`) and every
transformed vector `g_r v_{r,l}` vanishes off `C_r`, then `(g · T)(i) = 0` whenever `i_r ∉ C_r` for all
`r`. -/
lemma glActD_eq_zero_of_cover {β : Fin d → Type*} (P : ∀ r, Finset (β r))
    (v : ∀ r, β r → J r → F) (W : ∀ r, β r → TensorD F J)
    (hW : ∀ r l (i j : ∀ s, J s), (∀ s, s ≠ r → i s = j s) → W r l i = W r l j)
    (T : TensorD F J) (hT : ∀ i, T i = ∑ r, ∑ l ∈ P r, v r l (i r) * W r l i)
    (g : ∀ r, Matrix (J r) (J r) F) (C : ∀ r, Finset (J r))
    (hg : ∀ r, ∀ l ∈ P r, ∀ a, a ∉ C r → ∑ b, g r a b * v r l b = 0)
    (i : ∀ r, J r) (hi : ∀ r, i r ∉ C r) : glActD g T i = 0 := by
  calc glActD g T i
      = ∑ j, ∑ r, ∑ l ∈ P r, (∏ s, g s (i s) (j s)) * (v r l (j r) * W r l j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    _ = ∑ r, ∑ j, ∑ l ∈ P r, (∏ s, g s (i s) (j s)) * (v r l (j r) * W r l j) := Finset.sum_comm
    _ = ∑ r, ∑ l ∈ P r, ∑ j, (∏ s, g s (i s) (j s)) * (v r l (j r) * W r l j) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = 0 := by
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l hl => ?_
        rw [glActD_slice g r (i r) (v r l) (W r l) (hW r l) i, hg r l hl (i r) (hi r), zero_mul]

end CoverZero

section ArcDecomp

variable {d : ℕ} {Mon : Type*} (idx : Mon → Fin d → ℕ) (cap : Fin d → ℕ)
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable [Fintype Mon] [DecidableEq Mon]

/-- The arc slice functional `ℓ_{r,(i,j)}`: on the coordinate `(inl i', t)` of mode `r` it is
`τ₀(σ^j(b_t))` if `i' = i`, and it vanishes on all other coordinates. -/
noncomputable def arcEll {E : Type*} [Field E] [Algebra F E] (τ₀ : K →ₐ[F] E) (σ : K ≃ₐ[F] K)
    {L0 : ℕ} (bK : Module.Basis (Fin L0) F K) (r : Fin d) (p : ℕ × ℕ)
    (a : ArcIdx idx cap L0 r) : E :=
  Sum.elim (fun i' : Fin (cap r) => if i'.val = p.1 then τ₀ ((σ ^ p.2) (bK a.2)) else 0)
    (fun _ => 0) a.1

lemma mem_arcCoverIdx_iff {r : Fin d} {p : ℕ × ℕ} (hp : p ∈ arcCoverIdx cap r) :
    p.1 < cap r ∧ p.2 ≤ p.1 := by
  unfold arcCoverIdx at hp
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpi
  exact ⟨Finset.mem_range.mp hi, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩

/-- **Slice decomposition of `T_E`** (from the proof of Lemma 2.1(1), `main.tex` lines 268–272):
`T_E(ii) = ∑_r ∑_{p ∈ 𝒮_r} ℓ_{r,p}(ii_r) G_{r,p}(ii)` with `G_{r,p}` independent of `ii_r`. -/
theorem arcTensor_baseChange_decomp [NeZero d]
    [FiniteDimensional F K] [IsGalois F K]
    {L0 : ℕ} (hdim : Module.finrank F K = L0) (σ : K ≃ₐ[F] K)
    (hσ : ∀ g : K ≃ₐ[F] K, ∃ m : Fin L0, g = σ ^ m.val)
    {E : Type*} [Field E] [Algebra F E] (τ₀ : K →ₐ[F] E) (bK : Module.Basis (Fin L0) F K)
    (hsum : ∀ μ, L0 ≤ ∑ r, idx μ r) (hcap : ∀ μ r, idx μ r ≤ cap r) :
    ∃ G : ∀ _ : Fin d, ℕ × ℕ → (∀ r, ArcIdx idx cap L0 r) → E,
      (∀ r p (ii jj : ∀ s, ArcIdx idx cap L0 s), (∀ s, s ≠ r → ii s = jj s) →
        G r p ii = G r p jj) ∧
      ∀ ii, baseChange (algebraMap F E) (arcTensor idx cap σ bK) ii =
        ∑ r, ∑ p ∈ arcCoverIdx cap r, arcEll idx cap τ₀ σ bK r p (ii r) * G r p ii := by
  classical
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
  have hcoef : ∀ ii, baseChange (algebraMap F E) (arcTensor idx cap σ bK) ii =
      ∑ μm : Mon × Fin L0, ∏ r, term ii μm r := by
    intro ii
    unfold baseChange
    rw [arcTensor_apply, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [htrace]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_prod, map_prod]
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
  -- the functionals `ℓ_{r,p} ∘ ev_r` are the explicit `arcEll`
  have hell : ∀ r p (a : ArcIdx idx cap L0 r), ℓ r p (ev r a) = arcEll idx cap τ₀ σ bK r p a := by
    intro r p a
    obtain ⟨c, t⟩ := a
    by_cases h : p.1 < cap r
    · simp only [ℓ, ev, h, ↓reduceDIte]
      cases c with
      | inl i' =>
        by_cases hi : i'.val = p.1
        · have hc : (Sum.inl ⟨p.1, h⟩ : Coord idx cap r) = Sum.inl i' := by
            rw [Sum.inl.injEq]; exact Fin.ext hi.symm
          rw [hc, Pi.single_eq_same]
          exact (ite_eq_left_of_eq_true _ _ (eq_true hi)).symm
        · have hc : (Sum.inl ⟨p.1, h⟩ : Coord idx cap r) ≠ Sum.inl i' := by
            intro hc; rw [Sum.inl.injEq] at hc; exact hi (congrArg Fin.val hc).symm
          rw [Pi.single_eq_of_ne hc, map_zero, map_zero]
          exact (ite_eq_right_of_eq_false _ _ (eq_false hi)).symm
      | inr μ =>
        rw [Pi.single_eq_of_ne Sum.inl_ne_inr, map_zero, map_zero]
        rfl
    · simp only [ℓ, h, ↓reduceDIte]
      cases c with
      | inl i' =>
        have hi : ¬ i'.val = p.1 := fun hi => h (hi ▸ i'.isLt)
        exact (ite_eq_right_of_eq_false _ _ (eq_false hi)).symm
      | inr μ => rfl
  refine ⟨G, ?_, fun ii => ?_⟩
  · intro r p ii jj hij
    simp only [G]
    refine Finset.sum_congr rfl fun μm _ => Finset.prod_congr rfl fun r' hr' => ?_
    simp only [term]
    rw [hij r' (Finset.ne_of_mem_erase hr')]
  · rw [hdecomp ii]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by rw [hell]

/-- The embedding matrix `M_{t,j} = τ₀(σ^j(b_t))`. -/
noncomputable def embMat {E : Type*} [Field E] [Algebra F E] (τ₀ : K →ₐ[F] E) (σ : K ≃ₐ[F] K)
    {L0 : ℕ} (bK : Module.Basis (Fin L0) F K) : Matrix (Fin L0) (Fin L0) E :=
  Matrix.of fun t j => τ₀ ((σ ^ j.val) (bK t))

/-- The embedding matrix is invertible (Dedekind's independence of the characters `τ₀ ∘ σ^j`). -/
theorem embMat_det_ne_zero [FiniteDimensional F K] [IsGalois F K]
    {L0 : ℕ} (hdim : Module.finrank F K = L0) (σ : K ≃ₐ[F] K)
    (hσ : ∀ g : K ≃ₐ[F] K, ∃ m : Fin L0, g = σ ^ m.val)
    {E : Type*} [Field E] [Algebra F E] (τ₀ : K →ₐ[F] E) (bK : Module.Basis (Fin L0) F K) :
    (embMat τ₀ σ bK).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hcard_gal : Fintype.card (K ≃ₐ[F] K) = L0 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F K, hdim]
  have hbij : Function.Bijective (fun m : Fin L0 => σ ^ m.val) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun g => ?_, by
      rw [Fintype.card_fin, hcard_gal]⟩
    obtain ⟨m, rfl⟩ := hσ g; exact ⟨m, rfl⟩
  let χ : Fin L0 → (K →* E) := fun j =>
    ((τ₀ : K →+* E).comp ((σ ^ j.val : K ≃ₐ[F] K) : K →+* K)).toMonoidHom
  have hχ : ∀ j x, χ j x = τ₀ ((σ ^ j.val) x) := fun j x => rfl
  have hχinj : Function.Injective χ := by
    intro j j' h
    apply hbij.1
    show σ ^ j.val = σ ^ j'.val
    ext x
    have h1 : χ j x = χ j' x := by rw [h]
    rw [hχ, hχ] at h1
    exact τ₀.toRingHom.injective h1
  have hli := (linearIndependent_monoidHom K E).comp χ hχinj
  rw [Fintype.linearIndependent_iff] at hli
  have key : ∀ j x, χ j x = ∑ t, algebraMap F E (bK.repr x t) * embMat τ₀ σ bK t j := by
    intro j x
    rw [hχ]
    conv_lhs => rw [← bK.sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_smul, Algebra.smul_def]
    rfl
  have hsum : ∑ j, c j • ((χ j : K →* E) : K → E) = 0 := by
    funext x
    have h1 : ∑ j, c j * χ j x =
        ∑ t, algebraMap F E (bK.repr x t) * Matrix.mulVec (embMat τ₀ σ bK) c t := by
      simp only [key, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [h1, hc]
    simp
  exact hc0 (funext fun j => hli c hsum j)

/-- The block-diagonal change of basis in mode `r`: `Minv` on every main block, `1` on every
auxiliary block. -/
noncomputable def arcBlock {E : Type*} [Field E] {L0 : ℕ} (Minv : Matrix (Fin L0) (Fin L0) E)
    (r : Fin d) : Matrix (ArcIdx idx cap L0 r) (ArcIdx idx cap L0 r) E :=
  Matrix.blockDiagonal' fun c : Coord idx cap r => Sum.elim (fun _ => Minv) (fun _ => 1) c

/-- `arcBlock` is invertible when `Minv` is. -/
lemma arcBlock_isUnit {E : Type*} [Field E] {L0 : ℕ} (Minv Mt : Matrix (Fin L0) (Fin L0) E)
    (h1 : Minv * Mt = 1) (h2 : Mt * Minv = 1) (r : Fin d) :
    IsUnit (arcBlock idx cap Minv r) := by
  refine ⟨⟨arcBlock idx cap Minv r, arcBlock idx cap Mt r, ?_, ?_⟩, rfl⟩
  · show arcBlock idx cap Minv r * arcBlock idx cap Mt r = 1
    unfold arcBlock
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
    congr 1
    funext c
    cases c with
    | inl _ => exact h1
    | inr _ => exact mul_one 1
  · show arcBlock idx cap Mt r * arcBlock idx cap Minv r = 1
    unfold arcBlock
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
    congr 1
    funext c
    cases c with
    | inl _ => exact h2
    | inr _ => exact mul_one 1

/-- After the change of basis, the arc functional `ℓ_{r,(i,j)}` is the coordinate functional at
`(inl i, j)`: `∑_b g_r(a, b) ℓ_{r,(i,j)}(b) ≠ 0` forces `a = (inl i, j)`. -/
lemma arcBlock_mul_arcEll {E : Type*} [Field E] [Algebra F E] (τ₀ : K →ₐ[F] E) (σ : K ≃ₐ[F] K)
    {L0 : ℕ} (bK : Module.Basis (Fin L0) F K) (Minv : Matrix (Fin L0) (Fin L0) E)
    (hMinv : Minv * embMat τ₀ σ bK = 1) (r : Fin d) {i j : ℕ} (hi : i < cap r) (hj : j < L0)
    (a : ArcIdx idx cap L0 r)
    (ha : ∑ b, arcBlock idx cap Minv r a b * arcEll idx cap τ₀ σ bK r (i, j) b ≠ 0) :
    a = ⟨Sum.inl ⟨i, hi⟩, ⟨j, hj⟩⟩ := by
  obtain ⟨c, s⟩ := a
  rw [Fintype.sum_sigma, Finset.sum_eq_single c] at ha
  · cases c with
    | inl i' =>
      have hB : ∀ t, arcBlock idx cap Minv r ⟨Sum.inl i', s⟩ ⟨Sum.inl i', t⟩ = Minv s t :=
        fun t => Matrix.blockDiagonal'_apply_eq _ _ _ _
      have hE : ∀ t, arcEll idx cap τ₀ σ bK r (i, j) ⟨Sum.inl i', t⟩ =
          if i'.val = i then τ₀ ((σ ^ j) (bK t)) else 0 := fun t => rfl
      simp only [hB, hE] at ha
      by_cases hii : i'.val = i
      · have hE' : ∀ t, (if i'.val = i then τ₀ ((σ ^ j) (bK t)) else 0) =
            embMat τ₀ σ bK t ⟨j, hj⟩ := fun t => by
          rw [ite_eq_left_of_eq_true _ _ (eq_true hii)]
          rfl
        simp only [hE'] at ha
        have hm : ∑ t, Minv s t * embMat τ₀ σ bK t ⟨j, hj⟩ =
            (Minv * embMat τ₀ σ bK) s ⟨j, hj⟩ := (Matrix.mul_apply).symm
        rw [hm, hMinv, Matrix.one_apply] at ha
        have hs : s = ⟨j, hj⟩ := by
          by_contra h
          exact ha (ite_eq_right_of_eq_false _ _ (eq_false h))
        have hi' : i' = ⟨i, hi⟩ := Fin.ext hii
        rw [hs, hi']
      · have hE' : ∀ t, (if i'.val = i then τ₀ ((σ ^ j) (bK t)) else 0) = 0 :=
          fun t => ite_eq_right_of_eq_false _ _ (eq_false hii)
        simp only [hE', mul_zero, Finset.sum_const_zero] at ha
        exact absurd rfl ha
    | inr μ =>
      have hE : ∀ t, arcEll idx cap τ₀ σ bK r (i, j) ⟨Sum.inr μ, t⟩ = 0 := fun t => rfl
      simp only [hE, mul_zero, Finset.sum_const_zero] at ha
      exact absurd rfl ha
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun t _ => ?_
    unfold arcBlock
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hc'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ c) h

end ArcDecomp

section RankBound

/-- **Named premise** (Derksen's base-field invariance; [Der22, Theorems 2.4, 2.5, 4.4 and
Corollary 4.2] as cited at `main.tex` line 332, used at line 371): over a perfect field `F`,
`rk^α_{G,F}(T) = rk^α_{G,F̄}(T_{F̄})` for every `α ∈ ℝ_{>0}^d` and every order-`d` tensor `T`. Since
`DerksenGStableRankD` determines `rk^α_G` (`DerksenGStableRankD.rkG_eq_sInf`), this is a statement
about the LP infimum over `G(F)` versus over `G(F̄)`; only the direction `≤` is used (the direction
`≥` holds trivially, as `G(F) ⊆ G(F̄)`). -/
def H_Derksen_BaseChangeD {F : Type*} [Field F] [PerfectField F] {d : ℕ}
    (DF : DerksenGStableRankD F d) (Dbar : DerksenGStableRankD (AlgebraicClosure F) d) : Prop :=
  ∀ (α : Fin d → ℝ) {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
    (T : TensorD F J), (∀ r, 0 < α r) →
    DF.rkG α T = Dbar.rkG α (baseChange (algebraMap F (AlgebraicClosure F)) T)

/-- **`rk^α_{G,F}(T) ≤ ∑_r α_r s_r`** for the cyclic-arc tensor `T` built from a cyclic Galois
extension `K / F` of degree `L0` with generator `σ`, where `s_r = ∑_{i < cap r} (i + 1)` is the size of
the arc cover in mode `r` (`main.tex` line 371), assuming Derksen's linear-programming
characterization over `F` and `F̄` (`DerksenGStableRankD`) and his base-change invariance
(`H_Derksen_BaseChangeD`). -/
theorem rkG_arcTensor_le {d : ℕ} [NeZero d] {Mon : Type} [Fintype Mon] [DecidableEq Mon]
    (idx : Mon → Fin d → ℕ) (cap : Fin d → ℕ)
    {F K : Type*} [Field F] [PerfectField F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [IsGalois F K] (DF : DerksenGStableRankD F d)
    (Dbar : DerksenGStableRankD (AlgebraicClosure F) d) (hBC : H_Derksen_BaseChangeD DF Dbar)
    {L0 : ℕ} (hdim : Module.finrank F K = L0) (σ : K ≃ₐ[F] K)
    (hσ : ∀ g : K ≃ₐ[F] K, ∃ m : Fin L0, g = σ ^ m.val) (bK : Module.Basis (Fin L0) F K)
    (hsum : ∀ μ, L0 ≤ ∑ r, idx μ r) (hcap : ∀ μ r, idx μ r ≤ cap r) (hcapL : ∀ r, cap r ≤ L0)
    {α : Fin d → ℝ} (hα : ∀ r, 0 < α r) :
    DF.rkG α (arcTensor idx cap σ bK) ≤
      ∑ r, α r * ((∑ i ∈ Finset.range (cap r), (i + 1) : ℕ) : ℝ) := by
  classical
  rw [hBC α (arcTensor idx cap σ bK) hα]
  let τ₀ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  obtain ⟨G, hG, hdec⟩ := arcTensor_baseChange_decomp idx cap hdim σ hσ τ₀ bK hsum hcap
  have hdet := embMat_det_ne_zero hdim σ hσ τ₀ bK
  have hdetU : IsUnit (embMat τ₀ σ bK).det := isUnit_iff_ne_zero.mpr hdet
  let Mt := embMat τ₀ σ bK
  have h1 : Mt⁻¹ * Mt = 1 := Matrix.nonsing_inv_mul Mt hdetU
  have h2 : Mt * Mt⁻¹ = 1 := Matrix.mul_nonsing_inv Mt hdetU
  let g : ∀ r, Matrix (ArcIdx idx cap L0 r) (ArcIdx idx cap L0 r) (AlgebraicClosure F) :=
    fun r => arcBlock idx cap Mt⁻¹ r
  have hg : ∀ r, IsUnit (g r) := fun r => arcBlock_isUnit idx cap Mt⁻¹ Mt h1 h2 r
  let C : ∀ r, Finset (ArcIdx idx cap L0 r) := fun r =>
    Finset.univ.filter fun a => ∃ i' : Fin (cap r), a.1 = Sum.inl i' ∧
      (i'.val, a.2.val) ∈ arcCoverIdx cap r
  have hgC : ∀ r, ∀ p ∈ arcCoverIdx cap r, ∀ a, a ∉ C r →
      ∑ b, g r a b * arcEll idx cap τ₀ σ bK r p b = 0 := by
    intro r p hp a ha
    by_contra hne
    obtain ⟨hp1, hp2⟩ := mem_arcCoverIdx_iff cap hp
    have hj : p.2 < L0 := lt_of_le_of_lt hp2 (lt_of_lt_of_le hp1 (hcapL r))
    have heq := arcBlock_mul_arcEll idx cap τ₀ σ bK Mt⁻¹ h1 r hp1 hj a hne
    apply ha
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p.1, hp1⟩, rfl, hp⟩⟩
  have hzero := glActD_eq_zero_of_cover (β := fun _ => ℕ × ℕ) (fun r => arcCoverIdx cap r)
    (fun r p a => arcEll idx cap τ₀ σ bK r p a) G hG _ hdec g C hgC
  let w : ∀ r, ArcIdx idx cap L0 r → ℝ := fun r a => if a ∈ C r then 1 else 0
  have hw : IsFracCoverD (suppD (glActD g
      (baseChange (algebraMap F (AlgebraicClosure F)) (arcTensor idx cap σ bK)))) w := by
    refine ⟨fun r a => by simp only [w]; split_ifs <;> norm_num, fun i hi => ?_⟩
    have hex : ∃ r, i r ∈ C r := by
      by_contra hcon
      push Not at hcon
      exact hi (hzero i hcon)
    obtain ⟨r0, hr0⟩ := hex
    have hle := Finset.single_le_sum (f := fun r => w r (i r))
      (fun r _ => by simp only [w]; split_ifs <;> norm_num) (Finset.mem_univ r0)
    have hw1 : w r0 (i r0) = 1 := by simp only [w, hr0, ↓reduceIte]
    exact le_trans (le_of_eq hw1.symm) hle
  have hcardC : ∀ r, (C r).card ≤ (arcCoverIdx cap r).card := by
    intro r
    refine Finset.card_le_card_of_injOn
      (fun a => (Sum.elim (fun i' : Fin (cap r) => i'.val) (fun _ => 0) a.1, a.2.val)) ?_ ?_
    · intro a ha
      obtain ⟨i', h1', h2'⟩ := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_coe, h1', Sum.elim_inl]
      exact h2'
    · intro a ha a' ha' hf
      obtain ⟨i1, e1, -⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨i2, e2, -⟩ := (Finset.mem_filter.mp ha').2
      obtain ⟨c, s⟩ := a
      obtain ⟨c', s'⟩ := a'
      simp only at e1 e2
      subst e1
      subst e2
      simp only [Sum.elim_inl, Prod.mk.injEq] at hf
      obtain ⟨hv, hs⟩ := hf
      have e3 : i1 = i2 := Fin.ext hv
      have e4 : s = s' := Fin.ext hs
      subst e3
      subst e4
      rfl
  calc Dbar.rkG α (baseChange (algebraMap F (AlgebraicClosure F)) (arcTensor idx cap σ bK))
      ≤ lpObjD α w := Dbar.rkG_le_lp α _ g w hα hg hw
    _ ≤ ∑ r, α r * ((∑ i ∈ Finset.range (cap r), (i + 1) : ℕ) : ℝ) := by
        unfold lpObjD
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hα r).le
        have hs : ∑ j, w r j = ((C r).card : ℝ) := by
          simp only [w]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hs, ← card_arcCoverIdx cap r]
        exact_mod_cast hcardC r

end RankBound

end TensorRanksII
