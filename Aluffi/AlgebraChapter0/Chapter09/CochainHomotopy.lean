import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

noncomputable section
open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
variable {C : Type*} [Category C] [Abelian C]
namespace Aluffi.AlgebraChapter0.Chapter09

theorem lemma_9_1_3 {D : Type*} [Category D] [Preadditive D] {X Y : D} (f : X ⟶ Y) :
    (Mono f ↔ ∀ (Z : D) (g : Z ⟶ X), g ≫ f = 0 → g = 0) ∧
    (Epi f ↔ ∀ (Z : D) (g : Y ⟶ Z), f ≫ g = 0 → g = 0) :=
  ⟨Preadditive.mono_iff_cancel_zero f, Preadditive.epi_iff_cancel_zero f⟩
abbrev ZeroCancellation := @lemma_9_1_3

theorem lemma_9_1_4 {D : Type*} [Category D] [Preadditive D] {X Y : D} (f : X ⟶ Y)
    [HasKernel f] [HasCokernel f] : Mono (kernel.ι f) ∧ Epi (cokernel.π f) :=
  ⟨inferInstance, inferInstance⟩
abbrev KernelAndCokernelArrows := @lemma_9_1_4

theorem lemma_9_1_9 {X Y : C} (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f := isIso_of_mono_of_epi f
abbrev BalancedAbelian := @lemma_9_1_9

theorem proposition_9_1_12 (D : Type*) [Category D] [Abelian D] : HasFiniteBiproducts D :=
  Abelian.hasFiniteBiproducts
abbrev FiniteBiproducts := @proposition_9_1_12

theorem theorem_9_1_13 {X Y : C} (f : X ⟶ Y) : ∃! u : Abelian.coimage f ⟶ Abelian.image f,
    IsIso u ∧ Abelian.coimage.π f ≫ u ≫ Abelian.image.ι f = f := by
  refine ⟨Abelian.coimageImageComparison f, ⟨inferInstance, Abelian.coimage_image_factorisation f⟩, ?_⟩
  intro u hu
  apply (cancel_mono (Abelian.image.ι f)).mp
  apply (cancel_epi (Abelian.coimage.π f)).mp
  exact hu.2.trans (Abelian.coimage_image_factorisation f).symm
abbrev CoimageImageFactorization := @theorem_9_1_13

theorem lemma_9_3_3 (D : Type*) [Category D] [Abelian D] : Nonempty (Abelian (CochainComplex D ℤ)) :=
  ⟨inferInstance⟩
abbrev AbelianCochains := @lemma_9_3_3

theorem lemma_9_3_4 (D : Type*) [Category D] [Abelian D] (i : ℤ) :
    (homologyFunctor D (ComplexShape.up ℤ) i).Additive := inferInstance
abbrev AdditiveCohomology := @lemma_9_3_4

theorem exercise_9_3_3 (D : Type*) [Category D] [Abelian D] :
    Nonempty (Abelian (HomologicalComplex D (ComplexShape.up ℤ))) := lemma_9_3_3 D
abbrev CochainCategoryStructure := @exercise_9_3_3

abbrev definition_9_4_3 {L M : CochainComplex C ℤ} (f : L ⟶ M) := QuasiIso f
abbrev QuasiIsomorphism := @definition_9_4_3

abbrev definition_9_4_9 (L M : CochainComplex C ℤ) := HomotopyEquiv L M
abbrev HomotopyEquivalence := @definition_9_4_9

theorem proposition_9_4_10 {L M : CochainComplex C ℤ} {f g : L ⟶ M} (h : Homotopy f g) (i : ℤ) :
    homologyMap f i = homologyMap g i := h.homologyMap_eq i
abbrev HomotopyInvariance := @proposition_9_4_10

theorem corollary_9_4_11 {L M : CochainComplex C ℤ} (e : HomotopyEquiv L M) :
    Nonempty (∀ i : ℤ, L.homology i ≅ M.homology i) := ⟨fun i => e.toHomologyIso i⟩
abbrev HomotopyEquivalentCohomology := @corollary_9_4_11

theorem lemma_9_4_13 {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {L M : CochainComplex C ℤ} (f g : L ⟶ M) :
    let T := F.mapHomologicalComplex (ComplexShape.up ℤ)
    (Homotopy f g → Nonempty (Homotopy (T.map f) (T.map g))) ∧
    (HomotopyEquiv L M → Nonempty (HomotopyEquiv (T.obj L) (T.obj M))) :=
  ⟨fun h => ⟨F.mapHomotopy h⟩, fun e => ⟨F.mapHomotopyEquiv e⟩⟩
abbrev FunctorsPreserveHomotopies := @lemma_9_4_13

theorem theorem_9_4_14 {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {L M : CochainComplex C ℤ} (e : HomotopyEquiv L M) :
    let T := F.mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (∀ i : ℤ, (T.obj L).homology i ≅ (T.obj M).homology i) :=
  corollary_9_4_11 (F.mapHomotopyEquiv e)
abbrev AdditiveCohomologyInvariance := @theorem_9_4_14

theorem exercise_9_4_4 (L M : CochainComplex C ℤ) :
    Equivalence (fun f g : L ⟶ M => Nonempty (Homotopy f g)) ∧
    Equivalence (fun X Y : CochainComplex C ℤ => Nonempty (HomotopyEquiv X Y)) := by
  constructor
  · constructor
    · exact fun f => ⟨Homotopy.refl f⟩
    · rintro _ _ ⟨h⟩
      exact ⟨h.symm⟩
    · rintro _ _ _ ⟨h⟩ ⟨k⟩
      exact ⟨h.trans k⟩
  · constructor
    · exact fun X => ⟨HomotopyEquiv.refl X⟩
    · rintro _ _ ⟨h⟩
      exact ⟨h.symm⟩
    · rintro _ _ _ ⟨h⟩ ⟨k⟩
      exact ⟨h.trans k⟩
abbrev HomotopyRelations := @exercise_9_4_4

theorem exercise_9_4_16 {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {L M : CochainComplex C ℤ} (e : HomotopyEquiv L M) (i : ℤ) :
    let T := F.mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty ((T.obj L).homology i ≅ (T.obj M).homology i) :=
  ⟨(F.mapHomotopyEquiv e).toHomologyIso i⟩
abbrev CohomologyAfterAdditiveFunctor := @exercise_9_4_16

abbrev definition_9_5_2 (D : Type*) [Category D] [Abelian D] := HomotopyCategory D (ComplexShape.up ℤ)
abbrev CochainHomotopyCategory := @definition_9_5_2

theorem p649_l07 : ∃ i : Empty → Unit, Function.Injective i ∧ ¬ ∃ g : Unit → Empty, g ∘ i = id := by
  refine ⟨Empty.elim, ?_, ?_⟩
  · intro x
    exact Empty.elim x
  · rintro ⟨g, _⟩
    exact Empty.elim (g ())
abbrev EmptyTargetObstruction := @p649_l07

theorem p654_l03 {X : C} (P Q : ProjectiveResolution X) :
    Nonempty (HomotopyEquiv P.complex Q.complex) := ⟨ProjectiveResolution.homotopyEquiv P Q⟩
abbrev ProjectiveResolutionComparison := @p654_l03

theorem p654_l04 {X : C} (I J : InjectiveResolution X) :
    Nonempty (HomotopyEquiv I.cocomplex J.cocomplex) := ⟨InjectiveResolution.homotopyEquiv I J⟩
abbrev InjectiveResolutionComparison := @p654_l04

end Aluffi.AlgebraChapter0.Chapter09
