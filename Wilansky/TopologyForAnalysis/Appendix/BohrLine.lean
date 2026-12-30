import Wilansky.TopologyForAnalysis.Chapter08.Bohr
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology Chapter04 Chapter07 Chapter08 Chapter08.Bohr

abbrev BohrLine := (Bohr.evaluate ℝ).range

private def twoFrequencies (x : BohrLine) : UnitAddCircle × UnitAddCircle :=
  (x.val (frequency 1),x.val (frequency (Real.sqrt 2)))

private theorem frequencyPair (x : ℝ) :
    twoFrequencies ((Bohr.evaluate ℝ).rangeRestrict x) =
      ((x : UnitAddCircle),((x * Real.sqrt 2 : ℝ) : UnitAddCircle)) := by
  change ((↑(x * 1) : UnitAddCircle),_) = _
  rw [mul_one]
  rfl

-- In the fiber over zero, the second projection is a dense cyclic subgroup,
-- not the entire circle. Thus even the two-coordinate image is not closed.
private theorem nonclosedPair : ¬ IsClosed (range twoFrequencies) := by
  intro closed
  let orbit (n : ℤ) : UnitAddCircle := n • (↑(Real.sqrt 2) : UnitAddCircle)
  have dense : DenseRange orbit :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  have fiber : (fun y : UnitAddCircle => (0,y)) ⁻¹' range twoFrequencies = range orbit := by
    ext y
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨t,rfl⟩ := (Bohr.evaluate ℝ).rangeRestrict_surjective x
      rw [frequencyPair] at h
      obtain ⟨zero,second⟩ := Prod.mk.inj h
      obtain ⟨n,rfl⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp zero
      refine ⟨n,?_⟩
      change (↑(n • Real.sqrt 2) : UnitAddCircle) = y
      simpa only [zsmul_eq_mul,mul_one] using second
    · rintro ⟨n,rfl⟩
      refine ⟨(Bohr.evaluate ℝ).rangeRestrict (n • (1 : ℝ)),?_⟩
      rw [frequencyPair]
      exact Prod.ext ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n,rfl⟩)
        (by change (↑((n • (1 : ℝ)) * Real.sqrt 2) : UnitAddCircle) =
                (↑(n • Real.sqrt 2) : UnitAddCircle)
            rw [zsmul_eq_mul,zsmul_eq_mul,mul_one])
  have closedOrbit : IsClosed (range orbit) := by
    rw [← fiber]
    exact closed.preimage (continuous_const.prodMk continuous_id)
  have onto : Function.Surjective orbit := fun y => closedOrbit.closure_subset (dense y)
  have small : (Ico (0 : ℝ) (0 + 1)).Countable :=
    ((AddCircle.equivIco (1 : ℝ) 0).surjective.comp onto).countable
  exact (by norm_num : ¬ (0 + 1 : ℝ) ≤ 0) (Cardinal.Real.Ico_countable_iff.mp small)

theorem p372_l79 : IsTopologicalAddGroup BohrLine ∧ T2Space BohrLine ∧
    TotallyBounded (univ : Set BohrLine) ∧ ¬ Pseudocompact BohrLine := by
  refine ⟨inferInstance,inferInstance,?_,fun bounded => nonclosedPair ?_⟩
  · apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
    exact isCompact_univ.totallyBounded.subset (subset_univ _)
  have cont : Continuous twoFrequencies :=
    ((continuous_apply _).comp continuous_subtype_val).prodMk
      ((continuous_apply _).comp continuous_subtype_val)
  have imageBound : Pseudocompact (range twoFrequencies) :=
    problem_4_2_104 bounded (cont.subtype_mk (fun x => mem_range_self x))
      rangeFactorization_surjective
  have compact : CompactSpace (range twoFrequencies) :=
    theorem_7_2_1.1.mpr (problem_8_5_103_corrected.mp imageBound)
  exact (isCompact_iff_compactSpace.mpr compact).isClosed
abbrev TotallyBoundedBohrLineNotPseudocompact := p372_l79

theorem p359_l94 : IsTopologicalAddGroup BohrLine ∧ T2Space BohrLine ∧
    TotallyBounded (univ : Set BohrLine) ∧ ¬ CountablyCompactSpace BohrLine :=
  ⟨p372_l79.1,p372_l79.2.1,p372_l79.2.2.1,fun compact => p372_l79.2.2.2 problem_7_1_114⟩
abbrev TotallyBoundedBohrLineNotCountablyCompact := p359_l94

end Wilansky.TopologyForAnalysis.Appendix
