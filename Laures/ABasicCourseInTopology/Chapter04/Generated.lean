import Laures.ABasicCourseInTopology.Chapter04.Mapping
import Laures.ABasicCourseInTopology.Chapter04.OnePoint
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Convenient.HomSpace

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology TopologicalSpace Filter
universe u

theorem p086_l37 (X : Type u) [TopologicalSpace X] :
    CompactlyGeneratedSpace X ↔ ∀ U : Set X,
      (∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
        (s : K → X), Continuous s → IsClosed (s ⁻¹' U)) → IsClosed U := by
  refine ⟨fun _ U h => ?_, compactlyGeneratedSpace_of_isClosed⟩
  exact CompactlyGeneratedSpace.isClosed' h
abbrev ClassicalCompactProbes := p086_l37

structure LocalProbe where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [locality : LocallyCompactSpace carrier]

attribute [instance] LocalProbe.topology LocalProbe.locality

abbrev definition_4_5_1 (X : Type u) [TopologicalSpace X] :=
  IsGeneratedBy LocalProbe.carrier.{u} X
abbrev LocalGeneration := definition_4_5_1

abbrev definition_4_5_3 (X : Type u) [TopologicalSpace X] :=
  WithGeneratedByTopology LocalProbe.carrier.{u} X
abbrev KSpace := definition_4_5_3

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def forgetK : KSpace X ≃ X := WithGeneratedByTopology.equiv
def intoK : X → KSpace X := forgetK.symm

theorem continuousForget : Continuous (forgetK (X := X)) :=
  WithGeneratedByTopology.continuous_equiv

theorem liftK [LocalGeneration X] {f : X → Y} (hf : Continuous f) :
    Continuous (fun x => intoK (f x)) :=
  (IsGeneratedBy.equiv_symm_comp_continuous_iff LocalProbe.carrier.{u} f).mpr hf

theorem p087_l09 [LocalGeneration X] (f : X → Y) :
    Continuous f ↔ ∀ (K : Type u) [TopologicalSpace K] [LocallyCompactSpace K]
      (s : C(K,X)), Continuous (f ∘ s) := by
  refine ⟨fun h _ _ _ s => h.comp s.continuous, fun h => ?_⟩
  rw [IsGeneratedBy.continuous_iff LocalProbe.carrier.{u}]
  exact fun {_} s => h _ s
abbrev ProbeContinuity := @p087_l09

theorem examples_4_5_2_local [LocallyCompactSpace X] : LocalGeneration X := by
  let P : LocalProbe.{u} := { carrier := X }
  exact inferInstanceAs (IsGeneratedBy LocalProbe.carrier.{u} P.carrier)
abbrev LocalSpacesGenerated := @examples_4_5_2_local

-- The value at `1/n` is `a n` because of Errata Laures-010.
theorem p087_l17 (a : ℕ → X) (x : X) (h : Tendsto a atTop (𝓝 x)) :
    ∃ f : C(↥reciprocalSet,X),
      f (exercise_4_1_71_nat OnePoint.infty) = x ∧ ∀ n : ℕ, f (exercise_4_1_71_nat n) = a n := by
  let g := OnePoint.continuousMapMkNat a x h
  let e := exercise_4_1_71_nat
  refine ⟨⟨g ∘ e.symm, g.continuous.comp e.symm.continuous⟩, ?_, fun n => ?_⟩
  · change g (e.symm (e OnePoint.infty)) = x
    rw [e.symm_apply_apply] <;> rfl
  · change g (e.symm (e n)) = a n
    rw [e.symm_apply_apply] <;> rfl
abbrev ReciprocalProbe := @p087_l17

theorem p087_l19_counterexample : (2 : ℝ) ∉ reciprocalSet := by
  rintro (h | ⟨n,h⟩)
  · norm_num at h
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [div_eq_iff (by positivity)] at h
    linarith
abbrev OrdinaryIndexOutsideProbe := p087_l19_counterexample

theorem examples_4_5_2_countable [FirstCountableTopology X] : LocalGeneration X := by
  constructor
  apply continuous_iff_isClosed.mpr
  intro U hU
  apply SequentialSpace.isClosed_of_seq
  intro a x ha hx
  let P : LocalProbe.{u} := { carrier := ULift.{u} (OnePoint ℕ) }
  let s : C(P.carrier,X) := ⟨OnePoint.continuousMapMkNat a x hx ∘ ULift.down,
    (OnePoint.continuousMapMkNat a x hx).continuous.comp continuous_uliftDown⟩
  have ht : Tendsto (@OnePoint.some ℕ) atTop (𝓝 OnePoint.infty) := by
    rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact (WithGeneratedByTopology.isClosed_iff.mp hU s).mem_of_tendsto
    ((continuous_uliftUp.tendsto _).comp ht) (Eventually.of_forall ha)
abbrev FirstCountableGenerated := @examples_4_5_2_countable

theorem p087_l13 (M : Type u) [MetricSpace M] : LocalGeneration M :=
  examples_4_5_2_countable
abbrev MetricGenerated := p087_l13

theorem p087_l25 (X : Type u) [TopologicalSpace X] : LocalGeneration (KSpace X) :=
  inferInstance
abbrev RetopologizedGenerated := p087_l25

theorem remark_4_5_4 {f : X → Y} (hf : Continuous f) :
    Continuous (fun x : KSpace X => intoK (f (forgetK x))) :=
  liftK (hf.comp continuousForget)
abbrev GeneratedMap := @remark_4_5_4

theorem p087_l29 [LocalGeneration Z] :
    TopologicalSpace.generatedBy LocalProbe.carrier.{u} (Y := Z) =
      (inferInstance : TopologicalSpace Z) :=
  IsGeneratedBy.generatedBy_eq
abbrev FixedTopology := @p087_l29

theorem theorem_4_5_5_a [LocalGeneration X] {p : X → Y} (hp : IsQuotientMap p) :
    LocalGeneration Y := hp.isGeneratedBy
abbrev GeneratedQuotients := @theorem_4_5_5_a

variable {J : Type u} {F : J → Type u} [∀ j, TopologicalSpace (F j)]

theorem theorem_4_5_5_b [∀ j, LocalGeneration (F j)] : LocalGeneration (Σ j, F j) :=
  inferInstance
abbrev GeneratedSums := @theorem_4_5_5_b

theorem theorem_4_5_5_c [LocalGeneration X] [LocalGeneration Y] (M : Set X) (f : Y → KSpace M) :
    Continuous f ↔ Continuous (fun y => (forgetK (f y)).val) :=
  ⟨fun h => continuous_subtype_val.comp (continuousForget.comp h), fun h =>
    liftK (Y := ↥M) (f := fun y => forgetK (f y))
      (h.subtype_mk (fun y => (forgetK (f y)).property))⟩
abbrev GeneratedSubspaceProperty := @theorem_4_5_5_c

theorem theorem_4_5_5_d [LocalGeneration Y] [∀ j, LocalGeneration (F j)]
    (f : Y → KSpace (∀ j, F j)) :
    Continuous f ↔ ∀ j, Continuous (fun y => forgetK (f y) j) :=
  ⟨fun h j => (continuous_apply j).comp (continuousForget.comp h),
    fun h => liftK (Y := ∀ j, F j) (f := fun y => forgetK (f y)) (continuous_pi h)⟩
abbrev GeneratedProductProperty := @theorem_4_5_5_d

abbrev definition_4_5_6_product (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :=
  KSpace (X × Y)
abbrev KProd := definition_4_5_6_product

abbrev definition_4_5_6_subspace (M : Set X) := KSpace M
abbrev KSubspace := @definition_4_5_6_subspace

def pairK (x : X) (y : Y) : KProd X Y := intoK (x,y)
def firstK (z : KProd X Y) : X := (forgetK z).1
def secondK (z : KProd X Y) : Y := (forgetK z).2
theorem firstContinuous : Continuous (firstK (X := X) (Y := Y)) :=
  continuous_fst.comp continuousForget
theorem secondContinuous : Continuous (secondK (X := X) (Y := Y)) :=
  continuous_snd.comp continuousForget
theorem pairContinuous [LocalGeneration Z] {f : Z → X} {g : Z → Y}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => pairK (f z) (g z)) :=
  liftK (hf.prodMk hg)

-- `X` is only compactly generated, and `Y` is locally compact, because of Errata Laures-011.
theorem example_4_5_7 [LocalGeneration X] [LocallyCompactSpace Y] : LocalGeneration (X × Y) := by
  letI : LocalGeneration Y := examples_4_5_2_local
  let g : X → C(Y,KProd X Y) := fun x => ⟨pairK x, pairContinuous continuous_const continuous_id⟩
  have hg : Continuous g := by
    apply (p087_l09 g).mpr
    intro K _ _ s
    letI : LocalGeneration (K × Y) := examples_4_5_2_local
    exact ContinuousMap.continuous_of_continuous_uncurry _
      (pairContinuous (s.continuous.comp continuous_fst) continuous_snd)
  exact ⟨ContinuousMap.continuous_uncurry_of_continuous ⟨g,hg⟩⟩
abbrev GeneratedTimesLocal := @example_4_5_7

theorem p089_l09 [LocalGeneration X] [LocallyCompactSpace Y] :
    TopologicalSpace.generatedBy LocalProbe.carrier.{u} (Y := X × Y) =
      (inferInstance : TopologicalSpace (X × Y)) := by
  letI : LocalGeneration (X × Y) := example_4_5_7
  exact p087_l29
abbrev LocalFactorProductTopology := @p089_l09

end Laures.ABasicCourseInTopology.Chapter04
