import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter05

open Module Polynomial
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem p193_l04 (a b : ℝ) (h : a • ((1, 1) : ℝ × ℝ) + b • ((-3, 2) : ℝ × ℝ) = 0) :
    a = 0 ∧ b = 0 := by
  have h₁ : a * 1 + b * (-3) = 0 := congrArg Prod.fst h
  have h₂ : a * 1 + b * 2 = 0 := congrArg Prod.snd h
  constructor <;> linarith
abbrev IndependentRealPair := @p193_l04

theorem p193_l17 (a b : ℝ) : a • ((1, 1) : ℝ × ℝ) + b • ((-1, 2) : ℝ × ℝ) = (1, 0) ↔
    a = 2 / 3 ∧ b = -1 / 3 := by
  rw [Prod.ext_iff]
  change (a * 1 + b * (-1) = 1 ∧ a * 1 + b * 2 = 0) ↔ _
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
abbrev CoordinatesInRealPair := @p193_l17

theorem theorem_1_2 {ι : Type*} (b : Basis ι K V) (w : ι → W) :
    ∃! f : V →ₗ[K] W, ∀ i, f (b i) = w i := by
  refine ⟨b.constr K w, b.constr_basis K w, ?_⟩
  intro g hg
  exact b.ext (fun i => (hg i).trans (b.constr_basis K w i).symm)
abbrev PrescribedBasisImages := @theorem_1_2

theorem theorem_2_1 [FiniteDimensional K V] {ι : Type*} [Fintype ι] (w : ι → V)
    (h : finrank K V < Fintype.card ι) : ¬ LinearIndependent K w :=
  fun hw => not_le_of_gt h hw.fintype_card_le_finrank
abbrev TooManyVectors := @theorem_2_1

theorem theorem_2_2 {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K V) :
    Fintype.card ι = Fintype.card κ :=
  (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)
abbrev BasisSizes := @theorem_2_2

abbrev p198_l19 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] := finrank K V
abbrev Dimension := @p198_l19

theorem corollary_2_3 [FiniteDimensional K V] (U : Submodule K V) {ι : Type*} [Fintype ι] {b : ι → V}
    (hb : LinearIndependent K b) (hc : Fintype.card ι = finrank K V) (hu : ∀ i, b i ∈ U) : U = ⊤ := by
  apply top_unique
  rw [← hb.span_eq_top_of_card_eq_finrank' hc]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)
abbrev FullIndependentFamily := @corollary_2_3

theorem theorem_2_4 [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W)
    (he : finrank K V = finrank K W) (h : LinearMap.ker f = ⊥ ∨ LinearMap.range f = ⊤) :
    Function.Bijective f := by
  have e := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) he
  rw [LinearMap.ker_eq_bot, LinearMap.range_eq_top] at h
  exact h.elim (fun hi => ⟨hi, e.mp hi⟩) (fun hs => ⟨e.mpr hs, hs⟩)
abbrev EqualDimensionIsomorphism := @theorem_2_4

theorem exercise_2_2 [FiniteDimensional K V] (f : V →ₗ[K] W) :
    finrank K V = finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) :=
  f.finrank_range_add_finrank_ker.symm
abbrev RankNullity := @exercise_2_2

theorem exercise_2_3_a (U T : Submodule K V) (x : V) :
    x ∈ U ⊔ T ↔ ∃ u ∈ U, ∃ t ∈ T, u + t = x := Submodule.mem_sup
abbrev SubspaceSum := @exercise_2_3_a

theorem exercise_2_3_b (U T : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K T] :
    finrank K (U × T) = finrank K U + finrank K T := by simp
abbrev ProductDimension := @exercise_2_3_b

theorem exercise_2_3_c (U T : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K T] :
    finrank K U + finrank K T = finrank K ↥(U ⊔ T) + finrank K ↥(U ⊓ T) :=
  (Submodule.finrank_sup_add_finrank_inf_eq U T).symm
abbrev DimensionFormula := @exercise_2_3_c

theorem theorem_3_1 (K : Type*) [Field K] (m n : ℕ) :
    Nonempty (Matrix (Fin m) (Fin n) K ≃ₗ[K] ((Fin n → K) →ₗ[K] (Fin m → K))) :=
  ⟨Matrix.toLin'⟩
abbrev StandardMatrixEquivalence := @theorem_3_1

theorem theorem_3_2 {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K W) :
    Nonempty ((V →ₗ[K] W) ≃ₗ[K] Matrix κ ι K) := by
  classical
  exact ⟨LinearMap.toMatrix b c⟩
abbrev BasisMatrixEquivalence := @theorem_3_2

theorem exercise_3_2 (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] :
    finrank K (V →ₗ[K] W) = finrank K V * finrank K W := Module.finrank_linearMap K K V W
abbrev DimensionOfHom := @exercise_3_2

theorem p227_l28 {f : End K V} {a c : K} {v : V} (hv : f.HasEigenvector a v) (hc : c ≠ 0) :
    f.HasEigenvector a (c • v) := ⟨(f.eigenspace a).smul_mem c hv.1, smul_ne_zero hc hv.2⟩
abbrev ScaleEigenvector := @p227_l28

theorem theorem_8_1 (f : End K V) (a : K) {v : V} (hv : v ∈ Submodule.span K {x | f.HasEigenvector a x})
    (hne : v ≠ 0) : f.HasEigenvector a v := by
  have h : Submodule.span K {x | f.HasEigenvector a x} ≤ f.eigenspace a :=
    Submodule.span_le.mpr (fun _ hx => hx.1)
  exact ⟨h hv, hne⟩
abbrev SpanOfEigenvectors := @theorem_8_1

theorem theorem_8_2 {ι : Type*} (f : End K V) (a : ι → K) (ha : Function.Injective a)
    (v : ι → V) (hv : ∀ i, f.HasEigenvector (a i) (v i)) : LinearIndependent K v :=
  f.eigenvectors_linearIndependent' a ha v hv
abbrev IndependentEigenvectors := @theorem_8_2

theorem theorem_8_3 [FiniteDimensional K V] (f : End K V) (a : K) :
    f.HasEigenvalue a ↔ a ∈ spectrum K f := End.hasEigenvalue_iff_mem_spectrum
abbrev EigenvalueSpectrum := @theorem_8_3

theorem p230_l38_root [FiniteDimensional K V] (f : End K V) (a : K) :
    f.HasEigenvalue a ↔ f.charpoly.IsRoot a := End.hasEigenvalue_iff_isRoot_charpoly f a
abbrev EigenvalueRoot := @p230_l38_root

theorem theorem_8_5 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) (B : (Matrix n n K)ˣ) :
    A.charpoly = (B.val⁻¹ * A * B.val).charpoly := (Matrix.charpoly_units_conj' B A).symm
abbrev ConjugateCharacteristicPolynomial := @theorem_8_5

theorem theorem_9_1 [FiniteDimensional K V] (f : End K V) : ∃ p : K[X], p ≠ 0 ∧ aeval f p = 0 :=
  ⟨f.charpoly, f.charpoly_monic.ne_zero, f.aeval_self_charpoly⟩
abbrev AnnihilatingPolynomial := @theorem_9_1

theorem theorem_9_7 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
abbrev CayleyHamilton := @theorem_9_7

theorem p194_l38 {U : Type*} [AddCommGroup U] [Module K U] (f : V →ₗ[K] W) (g : W →ₗ[K] U) :
    ∃ h : V →ₗ[K] U, ∀ x, h x = g (f x) := ⟨g.comp f, fun _ => rfl⟩
abbrev LinearComposite := @p194_l38

theorem p195_l17_ker (f : V →ₗ[K] W) : ∃ U : Submodule K V, ∀ x, x ∈ U ↔ f x = 0 :=
  ⟨LinearMap.ker f, fun _ => LinearMap.mem_ker⟩
abbrev KernelSubspace := @p195_l17_ker

theorem p195_l17_range (f : V →ₗ[K] W) : ∃ U : Submodule K W, ∀ y, y ∈ U ↔ ∃ x, f x = y :=
  ⟨LinearMap.range f, fun _ => LinearMap.mem_range⟩
abbrev ImageSubspace := @p195_l17_range

theorem p195_l21 (f : V →ₗ[K] W) : Function.Injective f ↔ LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.symm
abbrev InjectiveExactlyZeroKernel := @p195_l21

theorem p195_l29 (f : V →ₗ[K] W) (h : Function.Bijective f) :
    ∃ g : W →ₗ[K] V, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  let e := LinearEquiv.ofBijective f h
  exact ⟨e.symm.toLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩
abbrev InverseIsLinear := @p195_l29

theorem p196_l18 (f g : V →ₗ[K] W) (c : K) (v : V) :
    (f + g) v = f v + g v ∧ (c • f) v = c • f v := ⟨rfl, rfl⟩
abbrev LinearMapSpaceOperations := @p196_l18

theorem p206_l25 {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : (∃ e : M ≃ₗ[R] N, e.toLinearMap = f) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.bijective
  · intro h
    exact ⟨LinearEquiv.ofBijective f h, rfl⟩
abbrev ModuleIsomorphismCriterion := @p206_l25

end Lang.UndergraduateAlgebra.Chapter05
