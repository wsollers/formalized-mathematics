import Laures.ABasicCourseInTopology.Chapter03.Separation
import Laures.ABasicCourseInTopology.Chapter02.Pullback
import Mathlib.Topology.SeparatedMap
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Chapter02
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exercise_3_2_54_subspace [T2Space X] (A : Set X) : T2Space A := inferInstance
abbrev HausdorffSubspace := @exercise_3_2_54_subspace

theorem exercise_3_2_54_product {ι : Type*} (F : ι → Type*) [∀ i, TopologicalSpace (F i)]
    [∀ i, T2Space (F i)] : T2Space (∀ i, F i) := inferInstance
abbrev HausdorffProduct := @exercise_3_2_54_product

theorem exercise_3_2_54_regular_subspace [T3Space X] (A : Set X) : T3Space A := inferInstance
abbrev RegularSubspace := @exercise_3_2_54_regular_subspace

theorem exercise_3_2_54_regular_product {ι : Type*} (F : ι → Type*) [∀ i, TopologicalSpace (F i)]
    [∀ i, T3Space (F i)] : T3Space (∀ i, F i) := inferInstance
abbrev RegularProduct := @exercise_3_2_54_regular_product

theorem exercise_3_2_55 [Finite X] : T2Space X ↔ DiscreteTopology X :=
  ⟨fun _ => inferInstance,fun _ => inferInstance⟩
abbrev FiniteHausdorffCriterion := @exercise_3_2_55

theorem exercise_3_2_56_intersection : T2Space X ↔
    ∀ x : X, ⋂₀ {C : Set X | IsClosed C ∧ C ∈ 𝓝 x} = {x} := by
  constructor
  · intro h x
    ext y
    constructor
    · intro hy
      by_contra hne
      obtain ⟨U,V,hu,hv,hx,hy',hd⟩ := t2_separation (Ne.symm (show y ≠ x from hne))
      exact (mem_sInter.mp hy Vᶜ ⟨hv.isClosed_compl,
        Filter.mem_of_superset (hu.mem_nhds hx) (fun _ h => Set.disjoint_left.mp hd h)⟩) hy'
    · rintro rfl
      exact mem_sInter.mpr fun _ hC => mem_of_mem_nhds hC.2
  · intro h
    apply definition_3_2_1_t2.mpr
    intro x y e
    have hnot : y ∉ ⋂₀ {C : Set X | IsClosed C ∧ C ∈ 𝓝 x} := by
      rw [h]; exact Ne.symm e
    simp only [mem_sInter,mem_setOf_eq,not_forall] at hnot
    obtain ⟨C,⟨hc,hx⟩,hy⟩ := hnot
    exact ⟨_,hx,_,hc.isOpen_compl.mem_nhds hy,disjoint_compl_right⟩
abbrev ClosedNeighborhoodTest := @exercise_3_2_56_intersection

theorem exercise_3_2_56_points [T2Space X] (x : X) : IsClosed ({x} : Set X) :=
  isClosed_singleton
abbrev HausdorffPointsClosed := @exercise_3_2_56_points

theorem exercise_3_2_56_converse :
    (∀ x : CofiniteTopology ℕ, IsClosed {x}) ∧ ¬ T2Space (CofiniteTopology ℕ) :=
  ⟨fun _ => isClosed_singleton,examples_3_2_2_cofinite.2.1⟩
abbrev ClosedPointsDoNotSuffice := exercise_3_2_56_converse

theorem exercise_3_2_57 : ¬ T2Space (PrimeSpectrum ℤ) := by
  intro h
  exact Int.not_isField (PrimeSpectrum.t1Space_iff_isField.mp inferInstance)
abbrev IntegerSpectrumNotHausdorff := exercise_3_2_57

abbrev p062_l24 (f : C(X,Y)) := IsSeparatedMap f
abbrev Separated := @p062_l24

theorem exercise_3_2_58_diagonal (f : C(X,Y)) :
    IsClosed (range (fun x : X => (⟨(x,x),rfl⟩ : FiberProduct f f))) ↔ Separated f := by
  change IsClosed (range (toPullbackDiag (⇑f))) ↔ IsSeparatedMap f
  rw [range_toPullbackDiag,isSeparatedMap_iff_isClosed_diagonal]
abbrev RelativeDiagonalCriterion := @exercise_3_2_58_diagonal

theorem exercise_3_2_58_fiber (f : C(X,Y)) (hs : Separated f) (y : Y) :
    T2Space ↥(f ⁻¹' {y}) := by
  refine ⟨fun a b h => ?_⟩
  obtain ⟨U,V,hu,hv,ha,hb,d⟩ := hs a b
    ((show f a = y from a.property).trans (show f b = y from b.property).symm)
    (fun e => h (Subtype.ext e))
  exact ⟨_,_,hu.preimage continuous_subtype_val,hv.preimage continuous_subtype_val,ha,hb,
    Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp d h₁ h₂⟩
abbrev SeparatedFibers := @exercise_3_2_58_fiber

theorem p062_l25 : T2Space X ↔ IsSeparatedMap (fun _ : X => ()) :=
  t2space_iff_isSeparatedMap ()
abbrev OverOnePoint := @p062_l25

theorem exercise_3_2_59 (f : C(X,Y)) (hf : Separated f) (s : C(Y,X))
    (h : Function.LeftInverse f s) : IsClosedEmbedding s := by
  have he : IsEmbedding s :=
    IsEmbedding.of_comp s.continuous f.continuous (by rw [h.comp_eq_id]; exact .id)
  refine ⟨he,?_⟩
  have e : range s = {x | s (f x) = id x} := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      exact congrArg s (h b)
    · exact fun hx => ⟨f x,hx⟩
  rw [e]
  exact IsSeparatedMap.isClosed_eqLocus (s.continuous.comp f.continuous) continuous_id hf
    (funext fun x => h (f x))
abbrev SectionClosedEmbedding := @exercise_3_2_59

theorem exercise_3_2_61 :
    ∃ f : ℕ → CofiniteTopology ℕ, Continuous f ∧ Function.Surjective f ∧
      T4Space ℕ ∧ ¬ T4Space (CofiniteTopology ℕ) :=
  ⟨CofiniteTopology.of,continuous_of_discreteTopology,CofiniteTopology.of.surjective,
    inferInstance,fun _ => examples_3_2_2_cofinite.2.2.2 inferInstance⟩
abbrev NormalSurjectionCounterexample := exercise_3_2_61

theorem exercise_3_2_63 [T3Space X] {x y : X} (h : x ≠ y) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ∃ V : Set X, y ∈ V ∧ IsOpen V ∧
      Disjoint (closure U) (closure V) := exists_open_nhds_disjoint_closure h
abbrev RegularPointSeparation := @exercise_3_2_63

end Laures.ABasicCourseInTopology.Chapter03
