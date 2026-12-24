import Wilansky.TopologyForAnalysis.Chapter06.WeakTopologies
import Mathlib.Analysis.Complex.Basic
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology TopologicalSpace Chapter04
variable (X : Type*) [original : TopologicalSpace X]

abbrev realTests := WeakFamily (Z := fun _ : C(X,ℝ) => ℝ) (fun f => (f : X → ℝ))
abbrev boundedTests := WeakFamily (Z := fun _ : BoundedContinuousFunctions X => ℝ)
  (fun f => (f.val : X → ℝ))

theorem problem_6_3_202_a : @CompletelyRegularSpace X (realTests X) :=
  completelyRegularSpace_iInf fun f =>
    completelyRegularSpace_induced (inferInstance : CompletelyRegularSpace ℝ) (f : X → ℝ)
abbrev RealTestsCompletelyRegular := problem_6_3_202_a

theorem problem_6_3_202_b : @CompletelyRegularSpace X (boundedTests X) :=
  completelyRegularSpace_iInf fun f =>
    completelyRegularSpace_induced (inferInstance : CompletelyRegularSpace ℝ) (f.val : X → ℝ)
abbrev BoundedTestsCompletelyRegular := problem_6_3_202_b

theorem problem_6_3_202_c : realTests X = boundedTests X := by
  apply le_antisymm
  · exact le_iInf fun f => iInf_le (fun g : C(X,ℝ) => WeakBy (g : X → ℝ)) f.val
  apply le_iInf
  intro f
  apply continuous_iff_le_induced.mp
  apply continuous_def.mpr
  intro U opened
  apply (@isOpen_iff_forall_mem_open X (boundedTests X) _).mpr
  intro x member
  obtain ⟨a,b,⟨left,right⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (opened.mem_nhds (show f x ∈ U from member))
  let clipped : C(X,ℝ) := ⟨fun y => max a (min b (f y)),
    continuous_const.max (continuous_const.min f.continuous)⟩
  have bounds : clipped ∈ BoundedContinuousFunctions X := by
    refine ⟨⟨b,?_⟩,⟨a,?_⟩⟩
    · rintro _ ⟨y,rfl⟩; exact max_le (left.trans right).le (min_le_left _ _)
    rintro _ ⟨y,rfl⟩; exact le_max_left _ _
  have test : Continuous[boundedTests X,inferInstance] (clipped : X → ℝ) :=
    continuous_iff_le_induced.mpr (iInf_le
      (fun g : BoundedContinuousFunctions X => WeakBy (g.val : X → ℝ)) ⟨clipped,bounds⟩)
  refine ⟨clipped ⁻¹' Ioo a b,?_,continuous_def.mp test _ isOpen_Ioo,?_⟩
  · intro y hy
    apply inside
    change a < max a (min b (f y)) ∧ max a (min b (f y)) < b at hy
    simp only [lt_max_iff,lt_min_iff,max_lt_iff,min_lt_iff,lt_self_iff_false,
      false_or,or_false] at hy
    exact ⟨hy.1.2,hy.2.2⟩
  change max a (min b (f x)) ∈ Ioo a b
  rw [min_eq_right right.le,max_eq_right left.le]
  exact ⟨left,right⟩
abbrev TruncationPreservesWeakTopology := problem_6_3_202_c

theorem problem_6_3_6_a [CompletelyRegularSpace X] : original = realTests X := by
  apply le_antisymm
  · exact le_iInf fun f => continuous_iff_le_induced.mp f.continuous
  apply le_of_nhds_le_nhds
  intro x
  haveI : Filter.NeBot (@nhds X (realTests X) x) := @nhds_neBot X (realTests X) x
  exact (theorem_4_3_2 _ x).mpr ((theorem_6_3_1_filter
    (Z := fun _ : C(X,ℝ) => ℝ) (fun f => (f : X → ℝ)) _ x).mp le_rfl)
abbrev CompletelyRegularRecoveredByRealTests := problem_6_3_6_a

theorem problem_6_3_6_b [CompletelyRegularSpace X] : original = boundedTests X :=
  (problem_6_3_6_a X).trans (problem_6_3_202_c X)
abbrev CompletelyRegularRecoveredByBoundedTests := problem_6_3_6_b

theorem theorem_6_7_4 : CompletelyRegularSpace X ↔ original = realTests X :=
  ⟨fun _ => problem_6_3_6_a X,fun same => same.symm ▸ problem_6_3_202_a X⟩
abbrev CompletelyRegularIffRealWeakTopology := theorem_6_7_4

abbrev complexTests := WeakFamily (Z := fun _ : C(X,ℂ) => ℂ) (fun f => (f : X → ℂ))
abbrev boundedComplex := {f : C(X,ℂ) // ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B}
abbrev boundedComplexTests := WeakFamily (Z := fun _ : boundedComplex X => ℂ)
  (fun f => (f.val : X → ℂ))

theorem problem_6_7_101_a : complexTests X = boundedComplexTests X ∧
    complexTests X = realTests X := by
  have realToComplex : realTests X ≤ complexTests X := by
    apply le_iInf
    intro f
    have test (g : C(X,ℝ)) : Continuous[realTests X,inferInstance] (g : X → ℝ) :=
      continuous_iff_le_induced.mpr (iInf_le (fun h : C(X,ℝ) => WeakBy (h : X → ℝ)) g)
    have re := test ⟨_,Complex.continuous_re.comp f.continuous⟩
    have im := test ⟨_,Complex.continuous_im.comp f.continuous⟩
    apply continuous_iff_le_induced.mp
    change Continuous[realTests X,inferInstance] (fun x => (f x).re) at re
    change Continuous[realTests X,inferInstance] (fun x => (f x).im) at im
    letI := realTests X
    have recombined : Continuous (fun x => ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp re).add
        ((Complex.continuous_ofReal.comp im).mul (continuous_const (y := Complex.I)))
    simpa only [Complex.re_add_im] using recombined
  have complexToBounded : complexTests X ≤ boundedComplexTests X :=
    le_iInf fun f => iInf_le (fun g : C(X,ℂ) => WeakBy (g : X → ℂ)) f.val
  have boundedToReal : boundedComplexTests X ≤ realTests X := by
    rw [problem_6_3_202_c]
    apply le_iInf
    intro f
    obtain ⟨⟨upper,above⟩,⟨lower,below⟩⟩ := f.property
    let g : C(X,ℂ) := ⟨_,Complex.continuous_ofReal.comp f.val.continuous⟩
    have bound : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B := by
      refine ⟨max upper (-lower),fun x => ?_⟩
      change ‖(f.val x : ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      exact ⟨(neg_le.mp (le_max_right upper (-lower))).trans (below (Set.mem_range_self x)),
        (above (Set.mem_range_self x)).trans (le_max_left _ _)⟩
    have regular : Continuous[boundedComplexTests X,inferInstance] (g : X → ℂ) :=
      continuous_iff_le_induced.mpr (iInf_le
        (fun h : boundedComplex X => WeakBy (h.val : X → ℂ)) ⟨g,bound⟩)
    letI := boundedComplexTests X
    exact continuous_iff_le_induced.mp (Complex.continuous_re.comp regular)
  exact ⟨le_antisymm complexToBounded (boundedToReal.trans realToComplex),
    le_antisymm (complexToBounded.trans boundedToReal) realToComplex⟩
abbrev ComplexAndBoundedTestsAgree := problem_6_7_101_a
theorem problem_6_7_101_b : @CompletelyRegularSpace X (complexTests X) := by
  rw [(problem_6_7_101_a X).2]
  exact problem_6_3_202_a X
abbrev ComplexTestsCompletelyRegular := problem_6_7_101_b
theorem problem_6_7_101_c : CompletelyRegularSpace X ↔ original = complexTests X := by
  rw [(problem_6_7_101_a X).2]
  exact theorem_6_7_4 X
abbrev CompletelyRegularIffComplexTests := problem_6_7_101_c

end Wilansky.TopologyForAnalysis.Chapter06
