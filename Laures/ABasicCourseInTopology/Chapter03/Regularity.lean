import Laures.ABasicCourseInTopology.Chapter03.Separation
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Filter unitInterval
universe u
variable {X : Type u} [TopologicalSpace X]

theorem p061_l28 : T3Space X ↔ T1Space X ∧ RegularSpace X := by
  constructor
  · exact fun _ => ⟨inferInstance,inferInstance⟩
  · rintro ⟨h₁,h₃⟩
    infer_instance
abbrev RegularityCriterion := @p061_l28

def p061_l29 (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (A : Set X), IsClosed A → ∃ f : X → I, Continuous f ∧ f x = 0 ∧ EqOn f 1 A
abbrev UnrestrictedPointSeparation := @p061_l29

theorem p061_l29_counterexample : UnrestrictedPointSeparation X ↔ IsEmpty X := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨f,_,hx,ha⟩ := h x univ isClosed_univ
    exact zero_ne_one (hx.symm.trans (ha (mem_univ x)))
  · exact fun _ x => isEmptyElim x
abbrev UnrestrictedSeparationOnlyEmpty := @p061_l29_counterexample

theorem p061_l29_corrected : T35Space X ↔ T1Space X ∧
    ∀ (x : X) (A : Set X), IsClosed A → x ∉ A →
      ∃ f : X → I, Continuous f ∧ f x = 0 ∧ EqOn f 1 A := by
  constructor
  · exact fun _ => ⟨inferInstance,CompletelyRegularSpace.completely_regular⟩
  · rintro ⟨h₁,h⟩
    haveI : CompletelyRegularSpace X := ⟨h⟩
    exact ⟨⟩
abbrev CompleteRegularityCriterion := @p061_l29_corrected

private theorem emptyNormal [IsEmpty X] : T4Space X := by
  haveI : NormalSpace X := ⟨fun A B _ _ d =>
    ⟨A,B,isOpen_discrete _,isOpen_discrete _,Subset.rfl,Subset.rfl,d⟩⟩
  exact ⟨⟩

theorem p061_l31 : (UnrestrictedPointSeparation X → T3Space X) ∧ (T35Space X → T3Space X) := by
  constructor
  · intro h
    haveI := p061_l29_counterexample.mp h
    haveI : T4Space X := emptyNormal
    infer_instance
  · exact fun _ => inferInstance
abbrev CompletelyRegularIsRegular := @p061_l31

theorem p062_l04_nonnormal_counterexample (h : UnrestrictedPointSeparation X) : T4Space X := by
  haveI := p061_l29_counterexample.mp h
  exact emptyNormal
abbrev UnrestrictedForcesNormal := @p062_l04_nonnormal_counterexample

-- The separation axiom only concerns points outside the closed set because of Errata Laures-006.
theorem p062_l04_cube_corrected : T35Space X ↔
    ∃ (J : Type u) (f : X → J → I), IsEmbedding f := by
  constructor
  · intro h
    let e : X → C(X,I) → I := fun x g => g x
    have he : Continuous e := continuous_pi fun g => g.continuous
    refine ⟨C(X,I),e,⟨isInducing_iff_nhds.mpr ?_,?_⟩⟩
    · intro x
      refine le_antisymm (map_le_iff_le_comap.mp he.continuousAt) ?_
      intro U hu
      obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp hu
      obtain ⟨f,hf,h₀,h₁⟩ := CompletelyRegularSpace.completely_regular_isOpen x V ho hx
      let g : C(X,I) := ⟨f,hf⟩
      refine mem_comap.mpr ⟨(fun z : C(X,I) → I => z g) ⁻¹' {1}ᶜ,
        (isOpen_compl_singleton.preimage (continuous_apply g)).mem_nhds
          (show f x ≠ 1 from h₀.trans_ne zero_ne_one),?_⟩
      intro y hy
      apply hv
      by_contra h
      exact hy (h₁ h)
    · intro x y heq
      by_contra hne
      obtain ⟨f,hf,h₀,h₁⟩ := CompletelyRegularSpace.completely_regular x {y}
        isClosed_singleton hne
      exact zero_ne_one (h₀.symm.trans ((congrFun heq ⟨f,hf⟩).trans (h₁ rfl)))
  · rintro ⟨J,f,hf⟩
    exact hf.t35Space
abbrev CubeEmbeddingCriterion := @p062_l04_cube_corrected

theorem p062_l04_cube_counterexample :
    ¬ UnrestrictedPointSeparation Unit ∧ ∃ (J : Type) (f : Unit → J → I), IsEmbedding f :=
  ⟨fun h => (p061_l29_counterexample.mp h).false (),p062_l04_cube_corrected.mp inferInstance⟩
abbrev SingletonCubeObstruction := p062_l04_cube_counterexample

end Laures.ABasicCourseInTopology.Chapter03
