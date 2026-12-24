import Tao.Analysis2.Chapter05.PeriodicAlgebra
import Tao.Analysis2.Chapter04.ComplexMetric

/-! PDF 109–110. The difference norm takes the same set of values
on a fundamental interval as on the entire line. Apply the uniform
metric of §3.4 to the closed subspace of continuous periodic functions. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter01 Chapter02 Chapter03 Chapter04

abbrev BoundedComplexMaps := ↥(BoundedFunctions ℝ (dist : ℂ → ℂ → ℝ))

def periodicSubspace : Set BoundedComplexMaps := {f | ContinuousPeriodic f.val}

theorem boundedPeriodic {f : ℝ → ℂ} (hf : ContinuousPeriodic f) :
    BoundedRangeIn dist f := by
  obtain ⟨M,hM,h⟩ := lemma_5_1_5_a hf
  intro z
  refine ⟨M + ‖z‖ + 1,by positivity,?_⟩
  rintro _ ⟨t,rfl⟩
  change dist (f t) z < _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt (by linarith [h t])

def asPeriodic {f : ℝ → ℂ} (hf : ContinuousPeriodic f) : ↥periodicSubspace :=
  ⟨⟨f,boundedPeriodic hf⟩,hf⟩

def p109_l33 (f g : ↥periodicSubspace) := UniformDistance dist f.val g.val

abbrev PeriodicDistance := p109_l33

theorem p109_l35 (f g : ↥periodicSubspace) :
    PeriodicDistance f g = sSup (range (fun t => ‖f.val.val t - g.val.val t‖)) := by
  unfold PeriodicDistance p109_l33 UniformDistance definition_3_4_2 distances
  simp only [if_pos (inferInstance : Nonempty ℝ),dist_eq_norm]

abbrev UniformDistanceByNorm := p109_l35

theorem p109_l40 (f g : ↥periodicSubspace) :
    PeriodicDistance f g =
      sSup (range (fun t : ↥(Ico (0:ℝ) 1) => ‖f.val.val t - g.val.val t‖)) := by
  rw [p109_l35]
  congr 1
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    have hd := (lemma_5_1_5_b f.property g.property 0).2.1.1
    obtain ⟨y,hy,he⟩ := p109_l09 0 hd x
    rw [zero_add] at hy
    exact ⟨⟨y,hy⟩,congrArg (fun z : ℂ => ‖z‖) he.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩

abbrev SupremumOverUnitPeriod := p109_l40

theorem periodicSubspaceClosed : ClosedIn (UniformDistance dist) periodicSubspace := by
  have hb := exercise_3_4_1 ℝ (distLaws ℂ)
  apply (proposition_1_2_15_b hb _).1.mpr
  intro f hf
  obtain ⟨u,hu,hl⟩ := (proposition_1_2_10 hb _ f).2.mp hf
  exact lemma_5_1_5_c (fun n hn => hu n hn) ((proposition_3_4_4 (distLaws ℂ) u f).mp hl)

theorem exercise_5_1_3 : MetricLaws PeriodicDistance ∧ CompleteIn PeriodicDistance := by
  have hb := exercise_3_4_1 ℝ (distLaws ℂ)
  have hc := boundedFunctionsComplete ℝ (distLaws ℂ) (completeBridge.mpr p099_l44.1)
  exact ⟨example_1_1_5 hb periodicSubspace,
    proposition_1_4_12_b hb hc periodicSubspace periodicSubspaceClosed⟩

abbrev CompletePeriodicUniformMetric := exercise_5_1_3

end

end Tao.Analysis2.Chapter05
