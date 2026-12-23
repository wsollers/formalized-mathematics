import Zorich.MathematicalAnalysis2.Chapter09.Density
import Zorich.MathematicalAnalysis2.Chapter09.Germs
import Mathlib.Analysis.Real.Cardinality

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace Cardinal

-- PDF 31:22–23. The detailed argument is the branching construction
-- in Example 4. Its two points violate the separation axiom directly.
theorem exercise_9_2_4_a : ¬ T2Space p028_l30 := by
  intro hausdorff
  obtain ⟨U,V,first,second,separate⟩ :=
    (definition_9_2_6 _).mp hausdorff _ _ example_9_2_4.1
  obtain ⟨z,left,right⟩ := example_9_2_4.2 U V first second
  exact disjoint_left.mp separate left right

-- PDF 31:24. For a candidate distance, express Hausdorff separation
-- using its open family. This keeps the germ topology fixed.
private lemma separatedByDistance {X : Type*} {d : X → X → ℝ}
    (metric : definition_9_1_1 d) {x y : X} (different : x ≠ y) :
    ∃ U V, U ∈ metricOpens d ∧ V ∈ metricOpens d ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  letI := metric.toMetricSpace
  obtain ⟨U,V,first,second,inside,inside',separate⟩ := (example_9_2_5 X).t2 different
  exact ⟨U,V,(definition_9_1_3 U).mp first,(definition_9_1_3 V).mp second,inside,inside',separate⟩

theorem exercise_9_2_4_b :
    ¬ ∃ d, definition_9_1_1 d ∧ metricOpens d = {G : Set p028_l30 | IsOpen G} := by
  rintro ⟨d,metric,same⟩
  apply exercise_9_2_4_a
  constructor
  intro x y different
  have separation := separatedByDistance metric different
  rw [same] at separation
  exact separation

-- PDF 31:25. At zero, the germ of each constant function has a
-- neighborhood consisting only of germs of that constant. Different
-- constants must therefore use different members of any open base.
private def constantGraph (r : ℝ) : C(ℝ, ℝ) := ⟨fun _ => r, continuous_const⟩

theorem p031_l25_lower {B : Set (Set p028_l30)} (basis : IsTopologicalBasis B) :
    𝔠 ≤ #B := by
  have find (r : ℝ) :
      ∃ U : B, p028_l33 0 (constantGraph r) ∈ U.val ∧
        U.val ⊆ p028_l36 univ (constantGraph r) := by
    obtain ⟨basic, member⟩ := globalSection
      (show definition_9_2_5 0 univ from ⟨isOpen_univ, mem_univ _⟩) (constantGraph r)
    obtain ⟨U, belongs, contains, inside⟩ :=
      basis.isOpen_iff.mp (p028_l38.isOpen basic) _ member
    exact ⟨⟨U,belongs⟩, contains, inside⟩
  choose pick contains inside using find
  have injective : Function.Injective pick := by
    intro r s equal
    have member := contains r
    rw [equal] at member
    obtain ⟨U,around,agreement⟩ := (inSection.mp (inside s member)).2
    exact agreement around.2
  rw [← mk_real]
  exact mk_le_of_injective injective

-- Global representatives over open balls already form a base.
-- The redundant negative and zero radii only add the empty set.
private def ballSections : Set (Set p028_l30) :=
  range fun data : C(ℝ, ℝ) × ℝ × ℝ => p028_l36 (ball data.2.1 data.2.2) data.1

private lemma ballSectionBasis : IsTopologicalBasis ballSections := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨⟨f,a,r⟩,rfl⟩
    by_cases positive : 0 < r
    · exact p028_l38.isOpen (globalSection
        (show definition_9_2_5 a (ball a r) from ⟨p022_l29 _ _,mem_ball_self positive⟩) f).1
    · have empty : ball a r = ∅ := ball_eq_empty.mpr (le_of_not_gt positive)
      simp [empty,p028_l36]
  · intro z G member opened
    obtain ⟨a, f, rfl⟩ := representsGerm z
    obtain ⟨U, around, sectionInside⟩ := representativeNeighborhood
      (show definition_9_2_5 (p028_l33 a f) G from ⟨opened,member⟩)
    obtain ⟨r,positive,sub⟩ := (definition_9_1_3 _).mp around.1 a around.2
    refine ⟨p028_l36 (ball a r) f, ⟨(f,a,r),rfl⟩,
      inSection.mpr ⟨mem_ball_self positive,p028_l26.refl _ _⟩, ?_⟩
    rintro _ ⟨x,near,g,rfl,agree⟩
    rw [(p028_l31 x x g f).mpr ⟨rfl,agree⟩]
    exact sectionInside x (sub near)

-- Restriction to the rationals determines a continuous real function,
-- so a function and the center and radius cost at most continuum.
theorem p031_l25_upper :
    ∃ B : Set (Set p028_l30), IsTopologicalBasis B ∧ #B ≤ 𝔠 := by
  have injective : Function.Injective (fun f : C(ℝ, ℝ) => fun q : ℚ => f (q : ℝ)) := by
    intro f g same
    have dense : DenseRange (fun q : ℚ => (q : ℝ)) := example_9_2_6
    exact ContinuousMap.ext fun x => congrFun (dense.equalizer f.continuous g.continuous same) x
  have functions : #C(ℝ, ℝ) ≤ 𝔠 := by
    calc
      _ ≤ #(ℚ → ℝ) := mk_le_of_injective injective
      _ = 𝔠 := by rw [← power_def, mk_real, mk_eq_aleph0 ℚ, continuum_power_aleph0]
  refine ⟨ballSections, ballSectionBasis, ?_⟩
  calc
    _ ≤ #(C(ℝ, ℝ) × ℝ × ℝ) := mk_range_le
    _ = #C(ℝ, ℝ) * 𝔠 := by rw [← mul_def, ← mul_def, mk_real, continuum_mul_self]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul_left functions _
    _ = 𝔠 := continuum_mul_self

theorem exercise_9_2_4_c : definition_9_2_4 p028_l30 = 𝔠 := by
  obtain ⟨⟨B,basis,size⟩,minimum⟩ := p028_l03 p028_l30
  obtain ⟨A,other,upper⟩ := p031_l25_upper
  exact le_antisymm ((minimum ⟨A,other,rfl⟩).trans upper)
    ((p031_l25_lower basis).trans_eq size)

abbrev GermSeparationFails := @exercise_9_2_4_a
abbrev GermSpaceNotMetrizable := @exercise_9_2_4_b
abbrev ConstantGermLowerBound := @p031_l25_lower
abbrev BallSectionUpperBound := @p031_l25_upper
abbrev GermSpaceWeight := @exercise_9_2_4_c

end
end Zorich.MathematicalAnalysis2.Chapter09
