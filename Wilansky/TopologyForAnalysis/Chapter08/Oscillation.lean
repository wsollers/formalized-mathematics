import Wilansky.TopologyForAnalysis.Chapter08.LineModels
import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter05.ClassifyingSubspaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter

def waveGraph (x : interiorSegment) : ℝ × ℝ := (x.val,Real.sin x.val⁻¹)

theorem example_8_3_1_sequence {a : ℝ} (allowed : a ∈ Icc (-1 : ℝ) 1) :
    ∃ u : ℕ → interiorSegment, Tendsto (fun n => (u n).val) atTop (𝓝 0) ∧
      ∀ n, Real.sin (u n).val⁻¹ = a := by
  let phase (n : ℕ) := Real.arcsin a + (n : ℝ) * (2 * Real.pi)
  have grows : Tendsto phase atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : 0 < 2 * Real.pi))
  obtain ⟨k,large⟩ := eventually_atTop.mp (grows.eventually (eventually_gt_atTop 1))
  have past (n : ℕ) : 1 < phase (n+k) := large _ (Nat.le_add_left _ _)
  refine ⟨fun n => ⟨(phase (n+k))⁻¹,inv_pos.mpr (zero_lt_one.trans (past n)),
    inv_lt_one_of_one_lt₀ (past n)⟩,
    tendsto_inv_atTop_zero.comp (grows.comp (tendsto_add_atTop_nat k)),fun n => ?_⟩
  change Real.sin ((phase (n+k))⁻¹)⁻¹ = a
  rw [inv_inv]
  exact (Real.sin_add_nat_mul_two_pi (Real.arcsin a) (n+k)).trans (Real.sin_arcsin' allowed)
abbrev PrescribedSineValuesArbitrarilyNearZero := @example_8_3_1_sequence

private theorem verticalEdge {a : ℝ} (allowed : a ∈ Icc (-1 : ℝ) 1) :
    (0,a) ∈ closure (range waveGraph) := by
  obtain ⟨u,limit,values⟩ := example_8_3_1_sequence allowed
  apply mem_closure_of_tendsto (limit.prodMk_nhds (tendsto_const_nhds (x := a)))
  exact .of_forall fun n => ⟨u n,Prod.ext rfl (values n)⟩

theorem example_8_3_1 (F : C(Beta (↥(Ioc (0 : ℝ) 1)),ℝ))
    (agrees : ∀ x : Ioc (0 : ℝ) 1, F (eta x) = Real.sin x.val⁻¹) :
    Icc (-1 : ℝ) 1 ⊆ F '' (range eta)ᶜ := by
  let D := Ioc (0 : ℝ) 1
  let coord : C(D,unitInterval) := ⟨inclusion Ioc_subset_Icc_self,continuous_subtype_val.subtype_mk _⟩
  let graph : C(Beta D,ℝ × ℝ) := ⟨fun z => ((extendCompact coord z).val,F z),
    (continuous_subtype_val.comp (extendCompact coord).continuous).prodMk F.continuous⟩
  have graphAt (x : D) : graph (eta x) = (x.val,Real.sin x.val⁻¹) :=
    Prod.ext (congrArg Subtype.val (extendCompact_eta coord x)) (agrees x)
  have contains : range waveGraph ⊆ range graph := by
    rintro _ ⟨x,rfl⟩
    exact ⟨eta (inclusion Ioo_subset_Ioc_self x),graphAt (inclusion Ioo_subset_Ioc_self x)⟩
  intro a allowed
  obtain ⟨z,hit⟩ := closure_minimal contains (isCompact_range graph.continuous).isClosed
    (verticalEdge allowed)
  refine ⟨z,?_,congrArg Prod.snd hit⟩
  rintro ⟨x,rfl⟩
  exact x.property.1.ne' (congrArg Prod.fst ((graphAt x).symm.trans hit))
abbrev SineExtensionAttainsIntervalInRemainder := @example_8_3_1

theorem problem_8_3_201_nonuniform :
    ¬ UniformContinuous (fun x : ↥(Ioc (0 : ℝ) 1) => Real.sin x.val⁻¹) := by
  intro uniform
  obtain ⟨u,first,zero⟩ := example_8_3_1_sequence (a := 0) (by constructor <;> norm_num)
  obtain ⟨v,second,one⟩ := example_8_3_1_sequence (a := 1) (by constructor <;> norm_num)
  obtain ⟨δ,positive,control⟩ := Metric.uniformContinuous_iff.mp uniform 1 one_pos
  have small := (first.dist second).eventually (gt_mem_nhds
    (show dist (0 : ℝ) 0 < δ by simpa using positive))
  obtain ⟨n,close⟩ := small.exists
  let inc := inclusion (Ioo_subset_Ioc_self : interiorSegment ⊆ Ioc (0 : ℝ) 1)
  have estimate : dist (Real.sin (u n).val⁻¹) (Real.sin (v n).val⁻¹) < 1 :=
    control (a := inc (u n)) (b := inc (v n)) close
  rw [zero,one,Real.dist_eq] at estimate
  norm_num at estimate
abbrev SineReciprocalNotUniformOnHalfOpenSegment := problem_8_3_201_nonuniform

theorem problem_8_3_201 {K : Type*} [MetricSpace K] [CompactSpace K]
    (e : ↥(Ioc (0 : ℝ) 1) → K) (F : C(K,ℝ))
    (agrees : ∀ x, F (e x) = Real.sin x.val⁻¹) : ¬ UniformContinuous e := by
  intro uniform
  apply problem_8_3_201_nonuniform
  rw [← show (F ∘ e) = _ from funext agrees]
  exact (CompactSpace.uniformContinuous_of_continuous F.continuous).comp uniform
abbrev ExtendingSineToCompactMetricSpaceForcesNonuniformInclusion := @problem_8_3_201

theorem problem_8_3_201_beta :
    ¬ TopologicalSpace.MetrizableSpace (Beta (↥(Ioc (0 : ℝ) 1))) := by
  intro metric
  have compact : IsCompact (Ioc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mpr corollary_8_3_1
  have closed := compact.isClosed.closure_eq
  rw [closure_Ioc zero_ne_one] at closed
  exact lt_irrefl (0 : ℝ) (show (0 : ℝ) ∈ Ioc 0 1 by rw [← closed]; exact ⟨le_rfl,zero_le_one⟩).1
abbrev HalfOpenSegmentBetaNotMetrizable := problem_8_3_201_beta

theorem problem_8_4_101_hint :
    let graph := fun x : ↥(Ioc (0 : ℝ) 1) => (x.val,Real.sin x.val⁻¹)
    ¬ Nonempty (ℝ ≃ₜ range graph) := by
  intro graph
  have regular : Continuous graph := continuous_subtype_val.prodMk
    (Real.continuous_sin.comp (continuous_subtype_val.inv₀ (fun x : Ioc (0 : ℝ) 1 => x.property.1.ne')))
  have embedding : IsEmbedding graph :=
    IsEmbedding.of_comp regular continuous_fst IsEmbedding.subtypeVal
  rintro ⟨h⟩
  exact Chapter05.problem_5_1_101 ⟨h.trans embedding.toHomeomorph.symm⟩
abbrev HalfOpenOscillationGraphIsNotTheLine := problem_8_4_101_hint

theorem problem_8_4_101 :
    ∃ K : Set (ℝ × ℝ), ∃ e : ℝ → K, HausdorffCompactification e ∧
      TopologicalSpace.MetrizableSpace K ∧ (range e)ᶜ.Infinite := by
  let K := closure (range waveGraph)
  have bounds : range waveGraph ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨x,rfl⟩
    exact ⟨Ioo_subset_Icc_self x.property,Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    isClosed_closure (closure_minimal bounds (isClosed_Icc.prod isClosed_Icc))
  have regular : Continuous waveGraph := continuous_subtype_val.prodMk
    (Real.continuous_sin.comp (continuous_subtype_val.inv₀ (fun x : interiorSegment => x.property.1.ne')))
  have embedded : IsEmbedding waveGraph :=
    IsEmbedding.of_comp regular continuous_fst IsEmbedding.subtypeVal
  let lift : interiorSegment → K := fun x => ⟨waveGraph x,subset_closure (mem_range_self x)⟩
  let e := lift ∘ openSegmentLine.symm
  have dense : DenseRange lift := by
    intro z
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
    exact z.property
  refine ⟨K,e,⟨⟨isCompact_iff_compactSpace.mp compact,
    (embedded.codRestrict _ _).comp openSegmentLine.symm.isEmbedding,
    dense.comp openSegmentLine.symm.surjective.denseRange (regular.subtype_mk _)⟩,
    inferInstance⟩,inferInstance,?_⟩
  have edge : Icc (-1 : ℝ) 1 ⊆ (fun z : K => z.val.2) '' (range e)ᶜ := by
    intro a allowed
    refine ⟨⟨(0,a),verticalEdge allowed⟩,?_,rfl⟩
    rintro ⟨x,equal⟩
    exact (openSegmentLine.symm x).property.1.ne' (congrArg (fun z : K => z.val.1) equal)
  exact fun small => (Icc_infinite (by norm_num : (-1 : ℝ) < 1))
    ((small.image _).subset edge)
abbrev LineHasMetrizableCompactificationWithInfiniteRemainder := problem_8_4_101

end Wilansky.TopologyForAnalysis.Chapter08
