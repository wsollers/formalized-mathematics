import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.AreaIdentity
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Boundary

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set MeasureTheory Chapter02 Chapter03
open scoped Real
variable {U V : Set ℂ} {A : List (ℤ × Track U)} {z : ℂ} {f : ℂ → ℂ}

-- The auxiliary circle in the excision proof need not lie in the set
-- originally used to type the tracks. Enlarge that ambient set only.
private def planeChain (A : List (ℤ × Track U)) : List (ℤ × Track univ) :=
  A.map fun w => (w.1,⟨w.2.start,w.2.stop,w.2.curve,w.2.path,mapsTo_univ _ _⟩)

private lemma sameIntegrals (A : List (ℤ × Track U)) (f : ℂ → ℂ) :
    Along (planeChain A) f = Along A f := by
  induction A with
  | nil => rfl
  | cons head tail ih =>
    change (head.1:ℂ) * head.2.run f + Along (planeChain tail) f =
      (head.1:ℂ) * head.2.run f + Along tail f
    rw [ih]

private lemma sameTrace (A : List (ℤ × Track U)) : trace (planeChain A) = trace A := by
  ext w
  simp [trace,planeChain,Track.trace]

/-- Excise a small disc about the pole, apply scalar Green on the
remaining filling, then pass to the shrinking-circle and area limits. -/
theorem theorem_4_6_3 (cycle : UnitCycle A) (opened : IsOpen V)
    (inside : Filled A ∪ trace A ⊆ V) (smooth : ContDiffOn ℝ 1 f V) (pole : z ∈ Filled A) :
    f z = τ⁻¹ * CauchySum A f z - (π:ℂ)⁻¹ * ∫ w in Filled A, areaKernel f z w := by
  have index (w : ℂ) : Winding (planeChain A) w = Winding A w := by
    rw [Winding,definition_4_1_1,sameIntegrals]; rfl
  have unit : UnitCycle (planeChain A) := by
    refine ⟨?_,fun w hw => ?_⟩
    · obtain ⟨B,same,closed⟩ := cycle.1
      refine ⟨planeChain B,?_,?_⟩
      · intro g hg
        rw [sameIntegrals,sameIntegrals]
        exact same g (hg.mono (subset_univ _))
      intro track member
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
      exact closed t ht
    rw [sameTrace] at hw
    rw [index]
    exact cycle.2 w hw
  have filling : Filled (planeChain A) = Filled A := by
    ext w
    simp only [Filled,p114_l50,mem_setOf_eq,sameTrace,index]
  have result := theorem_4_6_3_reduction unit (fun _ h => scalarGreen h) opened
    (by rwa [filling,sameTrace]) smooth (z := z) (by rwa [filling])
  rwa [CauchySum,sameIntegrals,filling] at result

abbrev CauchyPompeiu := @theorem_4_6_3

/-- With an exterior pole the quotient is regular near the whole filling
and trace, so there is no shrinking-circle term. -/
theorem exercise_4_6_5 (cycle : UnitCycle A) (opened : IsOpen V)
    (inside : Filled A ∪ trace A ⊆ V) (smooth : ContDiffOn ℝ 1 f V)
    (outside : z ∉ Filled A ∪ trace A) :
    τ⁻¹ * CauchySum A f z - (π:ℂ)⁻¹ * (∫ w in Filled A, areaKernel f z w) = 0 :=
  exercise_4_6_5_reduction cycle.1 (scalarGreen cycle) opened inside smooth outside

abbrev ExteriorCauchyPompeiu := @exercise_4_6_5

/-- The boundary orientation identifies the index-one filling with U. -/
theorem theorem_4_7_5 {B : List (ℤ × Track univ)} (opened : IsOpen U)
    (boundary : OrientedBoundary U B) (neighborhood : IsOpen V) (inside : closure U ⊆ V)
    (smooth : ContDiffOn ℝ 1 f V) : Along B f = 2 * I * ∫ z in U, Dbar f z :=
  theorem_4_7_5_reduction opened boundary (scalarGreen (filledOfBoundary opened boundary).1)
    neighborhood inside smooth

abbrev OrientedBoundaryGreen := @theorem_4_7_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
