import Wilansky.TopologyForAnalysis.Chapter13.WeakCompactness
import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Wilansky.TopologyForAnalysis.Chapter12.VectorExamples
import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Mathlib.Analysis.Normed.Module.DoubleDual

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology Filter Chapter12
open scoped BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def underlying (x : WeakSpace ℝ E) := (toWeakSpace ℝ E).symm x
lemma weakCoordinate (g : StrongDual ℝ E) :
    Continuous (fun x : WeakSpace ℝ E => g (underlying x)) :=
  (WeakDual.eval_continuous g).comp (NormedSpace.inclusionInDoubleDualWeak ℝ E).continuous

theorem example_13_4_2_bounded {S : Set (WeakSpace ℝ E)} (compact : IsCountablyCompact S) :
    ∃ r, ∀ x ∈ S, ‖underlying x‖ ≤ r := by
  let evaluations := fun x : S => NormedSpace.inclusionInDoubleDualLi ℝ (underlying x.val)
  have bounds (g : StrongDual ℝ E) : ∃ M, ∀ x : S, ‖evaluations x g‖ ≤ M := by
    obtain ⟨M,bound⟩ := (compact.image (weakCoordinate g).norm).isCompact.bddAbove
    exact ⟨M,fun x => bound (mem_image_of_mem _ x.property)⟩
  obtain ⟨M,bound⟩ := banach_steinhaus bounds
  exact ⟨M,fun x hit => ((NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).norm_map
    (underlying x)).symm.trans_le (bound ⟨x,hit⟩)⟩
abbrev WeakCountableCompactnessBoundsNorm := @example_13_4_2_bounded -- 317:16-18 | Point evaluations on the Banach dual are pointwise bounded; uniform boundedness therefore bounds the original norms. | banach_steinhaus,NormedSpace.inclusionInDoubleDualLi
abbrev example_13_4_2_disc := @Chapter12.theorem_12_4_2
abbrev WeakStarBallCompactHausdorff := @example_13_4_2_disc -- 317:18-20 | The weak-star dual unit ball is compact Hausdorff. | =WeakStarCompactUnitDisc

def probe (x : WeakSpace ℝ E) (g : DualUnitDisc E) := g.val (underlying x)
theorem example_13_4_2_continuous (x : WeakSpace ℝ E) : Continuous (probe x) :=
  (WeakDual.eval_continuous _).comp continuous_subtype_val
abbrev WeakBallProbeContinuous := @example_13_4_2_continuous -- 317:20-23 | Each vector gives a continuous function on the weak-star dual disc.

lemma probeEmbedding : IsEmbedding (probe (E := E)) := by
  let all := fun x : WeakSpace ℝ E => fun g : StrongDual ℝ E => g (underlying x)
  have inducing : IsInducing all := ⟨rfl⟩
  have scales (g : StrongDual ℝ E) : ∃ h : DualUnitDisc E, ∃ r : ℝ,
      ∀ x : WeakSpace ℝ E, all x g = r * probe x h := by
    let r := ‖g‖ + 1
    have positive : 0 < r := by unfold r; positivity
    let h := r⁻¹ • g
    have unit : ‖h‖ ≤ 1 := by
      rw [show h = r⁻¹ • g from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),
        inv_mul_le_iff₀ positive,mul_one]
      exact le_add_of_nonneg_right zero_le_one
    have member : h.toWeakDual ∈ DualUnitDisc E := by
      simpa [DualUnitDisc,p291_l16,Metric.mem_closedBall] using unit
    refine ⟨⟨h.toWeakDual,member⟩,r,fun x => ?_⟩
    change g (underlying x) = r * (r⁻¹ * g (underlying x))
    rw [mul_inv_cancel_left₀ positive.ne']
  have regular : Continuous (probe (E := E)) := continuous_pi fun g =>
    weakCoordinate g.val.toStrongDual
  refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm
    (map_le_iff_le_comap.mp (regular.tendsto x)) ?_),?_⟩
  · change Tendsto id (comap probe (𝓝 (probe x))) (𝓝 x)
    rw [inducing.tendsto_nhds_iff]
    apply tendsto_pi_nhds.mpr
    intro g
    obtain ⟨h,r,equal⟩ := scales g
    simp only [Function.comp_apply,id_eq,equal]
    have tests : Tendsto probe (comap probe (𝓝 (probe x))) (𝓝 (probe x)) := tendsto_comap
    exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp tests h)
  · intro x y equal
    apply (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).injective
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro g
    obtain ⟨h,r,formula⟩ := scales g
    exact (formula x).trans ((congrArg (r * ·) (congrFun equal h)).trans (formula y).symm)

abbrev WeakUnitDisc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {x : WeakSpace ℝ E // ‖underlying x‖ ≤ 1}
abbrev SignedUnit := ↥(Icc (-1 : ℝ) 1)
theorem example_13_4_2_bound (x : WeakUnitDisc E) (g : DualUnitDisc E) :
    probe x.val g ∈ Icc (-1 : ℝ) 1 := by
  have unit : ‖g.val.toStrongDual‖ ≤ 1 := by
    simpa [Metric.mem_closedBall] using
      (show g.val.toStrongDual ∈ Metric.closedBall 0 1 from g.property)
  exact abs_le.mp (show |probe x.val g| ≤ 1 by
    rw [← Real.norm_eq_abs]
    exact (g.val.toStrongDual.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) unit).trans x.property))
abbrev WeakUnitProbeBound := @example_13_4_2_bound -- 317:22-23 | Dual unit functionals map the primal unit disc into the signed unit interval.

def unitProbe (x : WeakUnitDisc E) (g : DualUnitDisc E) : SignedUnit :=
  ⟨probe x.val g,example_13_4_2_bound x g⟩
theorem example_13_4_2_embedding :
    IsEmbedding (unitProbe (E := E)) ∧
      range (unitProbe (E := E)) ⊆ PointwiseMaps (DualUnitDisc E) SignedUnit := by
  have regular : Continuous (unitProbe (E := E)) :=
    continuous_pi fun g => ((weakCoordinate g.val.toStrongDual).comp
      continuous_subtype_val).subtype_mk _
  have forget : Continuous (fun f : DualUnitDisc E → SignedUnit => fun g => (f g).val) :=
    continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)
  have original := (probeEmbedding (E := E)).comp
    (IsEmbedding.subtypeVal (p := fun x => ‖underlying x‖ ≤ 1))
  refine ⟨⟨isInducing_iff_nhds.mpr (fun x => le_antisymm
    (map_le_iff_le_comap.mp (regular.tendsto x)) ?_),fun x y equal =>
      original.injective (congrArg (fun f g => (f g : SignedUnit).val) equal)⟩,?_⟩
  · change Tendsto id (comap unitProbe (𝓝 (unitProbe x))) (𝓝 x)
    exact original.tendsto_nhds_iff.mpr (forget.continuousAt.tendsto.comp tendsto_comap)
  · rintro _ ⟨x,rfl⟩
    exact (example_13_4_2_continuous x.val).subtype_mk _
abbrev WeakUnitDiscAsPointFamily := @example_13_4_2_embedding -- 317:20-30 | Scaled dual evaluations recover the weak topology on the unit disc from the pointwise topology of the interval-valued probes.

private lemma boundedWeakEquivalence {S : Set (WeakSpace ℝ E)}
    (bounded : ∃ r, ∀ x ∈ S, ‖underlying x‖ ≤ r) :
    (IsCompact S ↔ IsCountablyCompact S) ∧ (IsCompact S ↔ IsSeqCompact S) := by
  obtain ⟨r,bound⟩ := bounded
  let a := max r 1
  have positive : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let scale : S → WeakUnitDisc E := fun x => ⟨a⁻¹ • x.val,by
    change ‖a⁻¹ • underlying x.val‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),
      inv_mul_le_iff₀ positive,mul_one]
    exact (bound _ x.property).trans (le_max_left _ _)⟩
  have dilation (b : ℝ) : Continuous (fun x : WeakSpace ℝ E => b • x) :=
    (WeakSpace.map (b • ContinuousLinearMap.id ℝ E)).continuous
  have embedding : IsEmbedding (fun x : WeakSpace ℝ E => a⁻¹ • x) :=
    IsEmbedding.of_leftInverse (f := fun x : WeakSpace ℝ E => a • x)
      (fun x => smul_inv_smul₀ positive.ne' x) (dilation a) (dilation a⁻¹)
  have original : IsEmbedding (fun x : S => a⁻¹ • x.val) :=
    embedding.comp IsEmbedding.subtypeVal
  have embedded : IsEmbedding scale := by
    exact ⟨IsInducing.subtypeVal.of_comp_iff.mp original.isInducing,
      fun x y same => original.injective (congrArg Subtype.val same)⟩
  haveI : CompactSpace (DualUnitDisc E) := isCompact_iff_compactSpace.mp theorem_12_4_2.1
  have induced := (example_13_4_2_embedding (E := E)).1.comp embedded
  rw [isCompact_iff_compactSpace,isCountablyCompact_iff_countablyCompactSpace,
    isSeqCompact_iff_seqCompactSpace,← isCompact_univ_iff,← isCountablyCompact_univ_iff,
    ← isSeqCompact_univ_iff,induced.isCompact_iff,induced.isCountablyCompact_iff,
    induced.isSeqCompact_iff]
  exact theorem_13_4_3_a (by
    rintro _ ⟨x,_,rfl⟩
    exact example_13_4_2_embedding.2 (mem_range_self (scale x)))

theorem example_13_4_2 (S : Set (WeakSpace ℝ E)) :
    (IsCompact S ↔ IsCountablyCompact S) ∧ (IsCompact S ↔ IsSeqCompact S) := by
  by_cases compact : IsCountablyCompact S
  · exact boundedWeakEquivalence (example_13_4_2_bounded compact)
  · exact ⟨⟨IsCompact.isCountablyCompact,fun h => (compact h).elim⟩,
      ⟨fun h => (compact h.isCountablyCompact).elim,fun h => (compact h.isCountablyCompact).elim⟩⟩
abbrev WeakEberleinSmulian := @example_13_4_2 -- 317:14-30 | Compactness, countable compactness and sequential compactness coincide in the weak topology of any real normed space.
theorem example_13_4_2_relative (S : Set (WeakSpace ℝ E)) :
    (IsCompact (closure S) ↔ IsCountablyCompact (closure S)) ∧
      (IsCompact (closure S) ↔ IsSeqCompact (closure S)) := example_13_4_2 _
abbrev RelativeWeakEberleinSmulian := @example_13_4_2_relative -- 317:15-18 | The same equivalence holds for the weak closure.

abbrev largeCube := ℝ → unitInterval
private lemma largeCubeFails : CompactSpace largeCube ∧ ¬ SeqCompactSpace largeCube := by
  have facts := Chapter07.example_7_4_2 (I := ℝ) (by rw [Cardinal.mk_real])
  exact facts.2.2
theorem problem_13_4_108 :
    CompleteSpace (largeCube →ᵇ ℝ) ∧ ∃ S : Set (WeakDual ℝ (largeCube →ᵇ ℝ)),
      IsCompact S ∧ ¬ IsSeqCompact S := by
  obtain ⟨complete,embedding⟩ := problem_12_4_103 largeCube
  exact ⟨complete,_,embedding.isCompact_iff.mp isCompact_univ,fun sequential =>
    largeCubeFails.2 (isSeqCompact_univ_iff.mp (embedding.isSeqCompact_iff.mpr sequential))⟩
abbrev WeakStarCompactNotSequential := problem_13_4_108 -- 318:30-31 | Embed the large interval cube into a Banach dual with its weak-star topology.
theorem problem_13_4_109 (f : largeCube → WeakSpace ℝ E) : ¬ IsEmbedding f := by
  intro embedding
  have compact := embedding.isCompact_iff.mp isCompact_univ
  exact largeCubeFails.2 (isSeqCompact_univ_iff.mp
    (embedding.isSeqCompact_iff.mpr ((example_13_4_2 _).2.mp compact)))
abbrev NoWeakNormedEmbeddingOfLargeCube := @problem_13_4_109 -- 318:32-33 | No weak topology of a Banach or normed space can contain that compact nonsequentially compact cube.

end Wilansky.TopologyForAnalysis.Chapter13
