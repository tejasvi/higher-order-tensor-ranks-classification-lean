/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkDescent

/-!
# Lemma 4.2: `F`-rational optimal compressions over a perfect field (`main.tex` lines 452–458)

`lem_ncrk_descent`: for a perfect field `F` and `L ⊆ Mat_{m × n}(F)`, there is an `F`-defined
compression `(U, Y)` of `L` with `dim Y + codim U = ncrk(L ⊗_F F̄)`.

Following the paper: for `U ≤ F̄^n` put `L(U) = span {A u : A ∈ L_{F̄}, u ∈ U}` and
`sz(U) = dim L(U) + codim U` (the size of the best compression with first space `U`; this is
`b + c − f(U)` in the paper's notation, with `W_U = L(U)^⊥`). `sz` is submodular, so the optimal `U`
form a `⊔`-closed family with a greatest element `U*` (`exists_greatest_minimizer`). Every
`σ ∈ Gal(F̄/F)` preserves `sz` (`L_{F̄}` is spanned by `F`-matrices), hence fixes `U*` and `L(U*)`;
Galois descent (`finrank_Fpts`) gives the `F`-compression `(U* ∩ F^n, L(U*) ∩ F^m)` of the same size.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section ImgSp

variable {E : Type*} [Field E] {m n : Type*} [Fintype m] [Fintype n]

/-- `L(U) = span {A u : A ∈ L, u ∈ U}`, the least `Y` with `(U, Y)` a compression of `L`. -/
def imgSp (L : Submodule E (Matrix m n E)) (U : Submodule E (n → E)) : Submodule E (m → E) :=
  Submodule.span E {y | ∃ A ∈ L, ∃ u ∈ U, A *ᵥ u = y}

omit [Fintype m] in
lemma isCompression_imgSp (L : Submodule E (Matrix m n E)) (U : Submodule E (n → E)) :
    IsCompression L U (imgSp L U) :=
  fun A hA u hu => Submodule.subset_span ⟨A, hA, u, hu, rfl⟩

omit [Fintype m] in
lemma imgSp_le {L : Submodule E (Matrix m n E)} {U : Submodule E (n → E)} {Y : Submodule E (m → E)}
    (h : IsCompression L U Y) : imgSp L U ≤ Y := by
  rw [imgSp, Submodule.span_le]
  rintro _ ⟨A, hA, u, hu, rfl⟩
  exact h A hA u hu

omit [Fintype m] in
lemma imgSp_mono (L : Submodule E (Matrix m n E)) {U U' : Submodule E (n → E)} (h : U ≤ U') :
    imgSp L U ≤ imgSp L U' :=
  imgSp_le fun A hA u hu => isCompression_imgSp L U' A hA u (h hu)

omit [Fintype m] in
lemma imgSp_sup_le (L : Submodule E (Matrix m n E)) (U U' : Submodule E (n → E)) :
    imgSp L (U ⊔ U') ≤ imgSp L U ⊔ imgSp L U' := by
  apply imgSp_le
  intro A hA u hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (isCompression_imgSp L U A hA u₁ hu₁)
    (isCompression_imgSp L U' A hA u₂ hu₂)

/-- The size `dim L(U) + codim U` of the best compression with first space `U`. -/
noncomputable def sz (L : Submodule E (Matrix m n E)) (U : Submodule E (n → E)) : ℕ :=
  finrank E (imgSp L U) + (Fintype.card n - finrank E U)

omit [Fintype m] in
lemma ncrk_le_sz (L : Submodule E (Matrix m n E)) (U : Submodule E (n → E)) : ncrk L ≤ sz L U :=
  ncrk_le_of_compression (isCompression_imgSp L U)

lemma exists_sz_eq (L : Submodule E (Matrix m n E)) : ∃ U, sz L U = ncrk L := by
  obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk L
  refine ⟨U, le_antisymm ?_ (ncrk_le_sz L U)⟩
  have := Submodule.finrank_mono (imgSp_le hc)
  rw [sz]
  omega

lemma finrank_le_card (U : Submodule E (n → E)) : finrank E U ≤ Fintype.card n := by
  have := Submodule.finrank_le U
  rwa [Module.finrank_fintype_fun_eq_card] at this

/-- **Submodularity** (`main.tex` line 457). -/
lemma sz_sup_add_sz_inf_le (L : Submodule E (Matrix m n E)) (U U' : Submodule E (n → E)) :
    sz L (U ⊔ U') + sz L (U ⊓ U') ≤ sz L U + sz L U' := by
  have h1 := Submodule.finrank_mono (imgSp_sup_le L U U')
  have h2 := Submodule.finrank_mono (le_inf (imgSp_mono L (inf_le_left : U ⊓ U' ≤ U))
    (imgSp_mono L (inf_le_right : U ⊓ U' ≤ U')))
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (imgSp L U) (imgSp L U')
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have h5 := finrank_le_card (U ⊔ U')
  have h6 := finrank_le_card U
  have h7 := finrank_le_card U'
  have h8 := finrank_le_card (U ⊓ U')
  simp only [sz]
  omega

/-- **The greatest optimal first space** `U*` (`main.tex` line 457). -/
lemma exists_greatest_minimizer (L : Submodule E (Matrix m n E)) :
    ∃ Us : Submodule E (n → E), sz L Us = ncrk L ∧ ∀ U, sz L U = ncrk L → U ≤ Us := by
  classical
  set S : Set ℕ := {k | ∃ U : Submodule E (n → E), sz L U = ncrk L ∧ finrank E U = k} with hS
  have hne : S.Nonempty := by
    obtain ⟨U, hU⟩ := exists_sz_eq L
    exact ⟨_, U, hU, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card n, by
    rintro _ ⟨U, -, rfl⟩
    exact finrank_le_card U⟩
  obtain ⟨Us, hUs, hfr⟩ := Nat.sSup_mem hne hbdd
  refine ⟨Us, hUs, fun U hU => ?_⟩
  have hsub := sz_sup_add_sz_inf_le L Us U
  have hl1 := ncrk_le_sz L (Us ⊔ U)
  have hl2 := ncrk_le_sz L (Us ⊓ U)
  have hsup : sz L (Us ⊔ U) = ncrk L := by omega
  have hle : finrank E ↥(Us ⊔ U) ≤ finrank E Us := by
    rw [hfr]
    exact le_csSup hbdd ⟨_, hsup, rfl⟩
  have heq : Us = Us ⊔ U := Submodule.eq_of_le_of_finrank_le le_sup_left hle
  rw [heq]
  exact le_sup_right

end ImgSp

section Galois

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- `σ(V) = {w | σ⁻¹ ∘ w ∈ V}` for `σ ∈ Gal(F̄/F)`. -/
def conjSub (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {ι : Type*}
    (V : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F)) :
    Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F) where
  carrier := {w | (fun j => σ.symm (w j)) ∈ V}
  add_mem' {a b} ha hb := by
    show (fun j => σ.symm (a j + b j)) ∈ V
    simp only [map_add]
    exact V.add_mem ha hb
  zero_mem' := by
    show (fun j => σ.symm ((0 : ι → AlgebraicClosure F) j)) ∈ V
    simp only [Pi.zero_apply, map_zero]
    exact V.zero_mem
  smul_mem' c w hw := by
    show (fun j => σ.symm ((c • w) j)) ∈ V
    have : (fun j => σ.symm ((c • w) j)) = σ.symm c • fun j => σ.symm (w j) := by
      funext j; simp [map_mul]
    rw [this]
    exact V.smul_mem _ hw

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma mem_conjSub {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {ι : Type*}
    {V : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F)} {w : ι → AlgebraicClosure F} :
    w ∈ conjSub σ V ↔ (fun j => σ.symm (w j)) ∈ V := Iff.rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma conjSub_mono (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {ι : Type*}
    {V V' : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F)} (h : V ≤ V') :
    conjSub σ V ≤ conjSub σ V' := fun _ hw => h hw

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma conjSub_symm_conjSub (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {ι : Type*}
    (V : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F)) :
    conjSub σ.symm (conjSub σ V) = V := by
  ext w
  rw [mem_conjSub, mem_conjSub]
  simp

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma conjSub_conjSub_symm (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {ι : Type*}
    (V : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F)) :
    conjSub σ (conjSub σ.symm V) = V := by
  ext w
  rw [mem_conjSub, mem_conjSub]
  simp

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma finrank_conjSub_le (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F)) :
    finrank (AlgebraicClosure F) (conjSub σ V) ≤ finrank (AlgebraicClosure F) V := by
  obtain ⟨p, R, hRV, -, hRe⟩ := exists_pivots _ V rfl
  have hle : conjSub σ V ≤ Submodule.span (AlgebraicClosure F)
      (Set.range fun s => fun j => σ (R s j)) := by
    intro w hw
    rw [mem_conjSub] at hw
    have h1 := hRe _ hw
    have h2 : w = ∑ s, w (p s) • fun j => σ (R s j) := by
      funext j
      have := congrFun h1 j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      have h3 := congrArg σ this
      simp only [AlgEquiv.apply_symm_apply, map_sum, map_mul] at h3
      exact h3
    rw [h2]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans (by simp))

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma finrank_conjSub (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F)) :
    finrank (AlgebraicClosure F) (conjSub σ V) = finrank (AlgebraicClosure F) V := by
  refine le_antisymm (finrank_conjSub_le σ V) ?_
  have := finrank_conjSub_le σ.symm (conjSub σ V)
  rwa [conjSub_symm_conjSub] at this

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- `L_{F̄}` is `Gal(F̄/F)`-stable. -/
lemma map_mem_scalarExt (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    {L : Submodule F (Matrix m n F)} {A : Matrix m n (AlgebraicClosure F)}
    (hA : A ∈ scalarExt (AlgebraicClosure F) L) : A.map σ ∈ scalarExt (AlgebraicClosure F) L := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    refine Submodule.subset_span ⟨B, hB, ?_⟩
    ext i j
    simp
  | zero =>
    have : (0 : Matrix m n (AlgebraicClosure F)).map σ = 0 := by ext; simp
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (x + y).map σ = x.map σ + y.map σ := by ext; simp
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : (a • x).map σ = σ a • x.map σ := by ext; simp
    rw [this]
    exact Submodule.smul_mem _ _ hx

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma conj_mulVec (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (A : Matrix m n (AlgebraicClosure F)) (v : n → AlgebraicClosure F) :
    (fun i => σ ((A *ᵥ v) i)) = A.map σ *ᵥ fun j => σ (v j) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma imgSp_conjSub_le (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (L : Submodule F (Matrix m n F)) (U : Submodule (AlgebraicClosure F) (n → AlgebraicClosure F)) :
    imgSp (scalarExt (AlgebraicClosure F) L) (conjSub σ U) ≤
      conjSub σ (imgSp (scalarExt (AlgebraicClosure F) L) U) := by
  apply imgSp_le
  intro A hA w hw
  rw [mem_conjSub] at hw ⊢
  rw [conj_mulVec σ.symm]
  exact isCompression_imgSp _ U _ (map_mem_scalarExt σ.symm hA) _ hw

/-- `σ ∈ Gal(F̄/F)` preserves `sz`. -/
lemma sz_conjSub (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (L : Submodule F (Matrix m n F))
    (U : Submodule (AlgebraicClosure F) (n → AlgebraicClosure F)) :
    sz (scalarExt (AlgebraicClosure F) L) (conjSub σ U) = sz (scalarExt (AlgebraicClosure F) L) U := by
  have h1 := Submodule.finrank_mono (imgSp_conjSub_le σ L U)
  have h2 := Submodule.finrank_mono (imgSp_conjSub_le σ.symm L (conjSub σ U))
  rw [finrank_conjSub] at h1
  rw [finrank_conjSub, conjSub_symm_conjSub] at h2
  simp only [sz]
  rw [finrank_conjSub]
  omega

/-- **Lemma 4.2** (`main.tex` lines 452–458): over a perfect field `F`, `L ⊆ Mat_{m × n}(F)` has an
`F`-defined compression `(U, Y)` with `dim Y + codim U = ncrk(L ⊗_F F̄)`; in the paper's notation this is
the `(p*, q*)`-compression with `p* = dim Y` (the codimension of `W = Y^⊥`) and `q* = codim U`. -/
theorem lem_ncrk_descent [PerfectField F] (L : Submodule F (Matrix m n F)) :
    ∃ (U : Submodule F (n → F)) (Y : Submodule F (m → F)), IsCompression L U Y ∧
      finrank F Y + (Fintype.card n - finrank F U) = ncrk (scalarExt (AlgebraicClosure F) L) := by
  set Lb := scalarExt (AlgebraicClosure F) L with hLb
  obtain ⟨Us, hUs, hgr⟩ := exists_greatest_minimizer Lb
  -- `U*` and `L(U*)` are `Gal`-stable
  have hconj : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, conjSub σ Us ≤ Us :=
    fun σ => hgr _ ((sz_conjSub σ L Us).trans hUs)
  have hstabU : GalStable Us := by
    intro σ v hv
    apply hconj σ
    rw [mem_conjSub]
    simpa using hv
  have hstabY : GalStable (imgSp Lb Us) := by
    intro σ v hv
    have h1 : conjSub σ (imgSp Lb Us) ≤ imgSp Lb Us := by
      have h2 := imgSp_conjSub_le σ.symm L (conjSub σ Us)
      rw [conjSub_symm_conjSub] at h2
      calc conjSub σ (imgSp Lb Us) ≤ conjSub σ (conjSub σ.symm (imgSp Lb (conjSub σ Us))) :=
            conjSub_mono σ h2
        _ = imgSp Lb (conjSub σ Us) := conjSub_conjSub_symm σ _
        _ ≤ imgSp Lb Us := imgSp_mono Lb (hconj σ)
    apply h1
    rw [mem_conjSub]
    simpa using hv
  refine ⟨Fpts Us, Fpts (imgSp Lb Us), ?_, ?_⟩
  · intro B hB w hw
    rw [mem_Fpts] at hw ⊢
    have h1 : inclF (B *ᵥ w) = B.map (algebraMap F (AlgebraicClosure F)) *ᵥ inclF w := by
      funext i
      simp [inclF_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [h1]
    exact isCompression_imgSp Lb Us _ (Submodule.subset_span ⟨B, hB, rfl⟩) _ hw
  · rw [finrank_Fpts _ hstabU, finrank_Fpts _ hstabY]
    exact hUs

end Galois

end TensorRanksII
