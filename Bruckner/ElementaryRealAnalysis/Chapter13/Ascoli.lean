import Bruckner.ElementaryRealAnalysis.Chapter13.SeparableFunctions
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

/-! §13.12.5. Ascoli's criterion. Definition 13.100 is *uniform*
equicontinuity; ordinary equicontinuity suffices on compact domains. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set

variable {a b : ℝ} {ι X : Type*}

theorem p917_l25 (hab : a ≤ b) :
    CompleteSpace C(Icc a b, ℝ) ∧ TopologicalSpace.SeparableSpace C(Icc a b, ℝ) ∧
    ∀ f g : C(Icc a b, ℝ), IsGreatest (range fun x => |f x - g x|) (dist f g) :=
  ⟨inferInstance, (example_13_51 a b).2.2, p869_l15 hab⟩

abbrev CompleteSeparableIntervalMapsWithMaximumMetric := @p917_l25

theorem p917_l29 {K : Set C(Icc a b, ℝ)} (hK : IsCompact K) :
    IsClosed K ∧ Bornology.IsBounded K := ⟨hK.isClosed, hK.isBounded⟩

abbrev CompactIntervalFamiliesClosedAndBounded := @p917_l29

def definition_13_98 (F : ι → X → ℝ) : Prop := ∃ M > 0, ∀ i x, |F i x| ≤ M

abbrev UniformlyBoundedFamily := @definition_13_98

abbrev ascoliFamily [TopologicalSpace X] (K : Set C(X, ℝ)) (f : K) (x : X) := f.val x

abbrev AscoliFamily := @ascoliFamily

theorem lemma_13_99 [MetricSpace X] [CompactSpace X] (K : Set C(X, ℝ)) :
    definition_13_98 (ascoliFamily K) ↔ Bornology.IsBounded K := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨M, fun f hf => (f.norm_le hM.le).mpr ?_⟩
    intro x
    rw [Real.norm_eq_abs]
    exact h ⟨f, hf⟩ x
  · intro hK
    obtain ⟨M, hM, h⟩ := hK.exists_pos_norm_le
    refine ⟨M, hM, fun f x => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (f.val.norm_coe_le_norm x).trans (h f.val f.property)

abbrev UniformBoundsCharacterizeBoundedContinuousFamilies := @lemma_13_99

theorem exercise_13_12_48 (K : Set C(Icc a b, ℝ)) :
    (∃ M > 0, ∀ f ∈ K, ∀ x, |f x| ≤ M) ↔ Bornology.IsBounded K := by
  rw [← lemma_13_99]
  constructor
  · rintro ⟨M, hM, h⟩
    exact ⟨M, hM, fun f => h f.val f.property⟩
  · rintro ⟨M, hM, h⟩
    exact ⟨M, hM, fun f hf => h ⟨f, hf⟩⟩

abbrev IntervalFamilyCommonBoundIffMetricBound := @exercise_13_12_48

theorem p918_l11 (f : C(Icc a b, ℝ)) :
    (∀ x₀, ContinuousAt f x₀) ∧ UniformContinuous f :=
  ⟨fun _ => f.continuous.continuousAt, CompactSpace.uniformContinuous_of_continuous f.continuous⟩

abbrev IntervalContinuityAllowsPointIndependentDelta := @p918_l11

variable [MetricSpace X]

theorem definition_13_100 (F : ι → X → ℝ) :
    UniformEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → ∀ i, |F i x - F i y| < ε := by
  simp only [Metric.uniformEquicontinuous_iff, Real.dist_eq]

abbrev EquicontinuityWithOneDelta := @definition_13_100

theorem p918_l15 [CompactSpace X] (F : ι → X → ℝ) :
    UniformEquicontinuous F ↔ Equicontinuous F :=
  ⟨fun h => h.equicontinuous, CompactSpace.uniformEquicontinuous_of_equicontinuous⟩

abbrev UniformAndPointwiseEquicontinuityOnCompactDomains := @p918_l15

theorem p918_l19 {F : ι → X → ℝ} {M : ℝ} (hM : 0 < M)
    (h : ∀ i x y, |F i x - F i y| ≤ M * dist x y) :
    UniformEquicontinuous F := by
  refine (definition_13_100 _).mpr fun ε hε => ⟨ε / M, div_pos hε hM, ?_⟩
  intro x y hxy i
  exact (h i x y).trans_lt ((lt_div_iff₀' hM).mp hxy)

abbrev CommonLipschitzBoundGivesEquicontinuity := @p918_l19

theorem example_13_101 (a b : ℝ) {M : ℝ} (hM : 0 < M) :
    let F := {f : Icc a b → ℝ | ∀ x y, |f x - f y| ≤ M * |x.val - y.val|}
    UniformEquicontinuous (fun f : F => f.val) ∧
    ∀ ε > 0, ∀ x y : Icc a b, |x.val - y.val| < ε / M →
      ∀ f ∈ F, |f x - f y| < ε := by
  intro F
  refine ⟨p918_l19 hM ?_, fun _ _ x y hxy f hf =>
    (hf x y).trans_lt ((lt_div_iff₀' hM).mp hxy)⟩
  intro f x y
  rw [Subtype.dist_eq, Real.dist_eq]
  exact f.property x y

abbrev LipschitzClassUsesEpsilonOverConstant := @example_13_101

variable [CompactSpace X] {K : Set C(X, ℝ)}

theorem p919_l07 (hc : IsClosed K) :
    IsComplete K ∧ (IsCompact K ↔ TotallyBounded K) :=
  ⟨hc.isComplete, fun h => h.totallyBounded, fun h => h.isCompact_of_isClosed hc⟩

abbrev ClosedContinuousFamiliesReduceToTotalBoundedness := @p919_l07

theorem p919_l11 (hK : TotallyBounded K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ K, S.Finite ∧ (∀ f ∈ K, ∃ g ∈ S, dist f g < ε / 3) ∧
      ∃ δ > 0, ∀ x y, dist x y < δ → ∀ g ∈ S, |g x - g y| < ε / 3 := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨S, hs, hfin, hcover⟩ := exists_finite_cover_balls_of_isCompact_closure
    (hK.closure.isCompact_of_isClosed isClosed_closure) he
  haveI := hfin.to_subtype
  have hu : UniformEquicontinuous (ascoliFamily S) :=
    uniformEquicontinuous_finite.mpr fun g =>
      CompactSpace.uniformContinuous_of_continuous g.val.continuous
  obtain ⟨δ, hd, h⟩ := (definition_13_100 _).mp hu _ he
  refine ⟨S, hs, hfin, ?_, δ, hd, fun x y hxy g hg => h x y hxy ⟨g, hg⟩⟩
  intro f hf
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hcover hf)
  exact ⟨g, hg, hfg⟩

abbrev FiniteThirdEpsilonNetWithCommonDelta := @p919_l11

theorem p919_l18 (f g : X → ℝ) (x y : X) :
    |f x - f y| ≤ |f x - g x| + |g x - g y| + |g y - f y| :=
  (abs_sub_le _ (g y) _).trans (add_le_add (abs_sub_le _ (g x) _) le_rfl)

abbrev OscillationThroughApproximant := @p919_l18

theorem p919_l10 (hK : TotallyBounded K) :
    definition_13_98 (ascoliFamily K) ∧ UniformEquicontinuous (ascoliFamily K) := by
  refine ⟨(lemma_13_99 _).mpr hK.isBounded, (definition_13_100 _).mpr ?_⟩
  intro ε hε
  obtain ⟨S, _, _, hn, δ, hd, hu⟩ := p919_l11 hK hε
  refine ⟨δ, hd, fun x y hxy f => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hn f.val f.property
  have h₁ := (ContinuousMap.dist_apply_le_dist (f := f.val) (g := g) x).trans_lt hfg
  have h₂ := (ContinuousMap.dist_apply_le_dist (f := f.val) (g := g) y).trans_lt hfg
  rw [Real.dist_eq] at h₁ h₂
  apply (p919_l18 f.val g x y).trans_lt
  rw [abs_sub_comm (g y)]
  linarith [hu x y hxy g hg]

abbrev TotallyBoundedFamiliesHaveUniformControl := @p919_l10

theorem p919_l26 (hb : definition_13_98 (ascoliFamily K))
    (he : UniformEquicontinuous (ascoliFamily K)) : TotallyBounded K := by
  obtain ⟨M, _, hm⟩ := hb
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  have hc : IsCompact (closure (e '' K)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc _ ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      exact abs_le.mp (hm ⟨f, hf⟩ x)
    · apply UniformEquicontinuous.equicontinuous
      refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
      obtain ⟨δ, hd, hδ⟩ := Metric.uniformEquicontinuous_iff.mp he ε hε
      refine ⟨δ, hd, fun x y hxy => ?_⟩
      rintro ⟨_, f, hf, rfl⟩
      exact hδ x y hxy ⟨f, hf⟩
  apply (hc.image e.symm.continuous).totallyBounded.subset
  exact fun f hf => ⟨e f, subset_closure (mem_image_of_mem e hf), e.symm_apply_apply f⟩

abbrev UniformControlGivesTotalBoundedness := @p919_l26

theorem exercise_13_12_58 (hc : IsClosed K) :
    IsCompact K ↔ definition_13_98 (ascoliFamily K) ∧ UniformEquicontinuous (ascoliFamily K) :=
  (p919_l07 hc).2.trans ⟨p919_l10, fun h => p919_l26 h.1 h.2⟩

abbrev ArzelaAscoliCompactMetricDomain := @exercise_13_12_58

theorem note_372 (hc : IsClosed K) :
    IsCompact K ↔ Bornology.IsBounded K ∧ Equicontinuous (ascoliFamily K) := by
  rw [exercise_13_12_58 hc, lemma_13_99, p918_l15]

abbrev CompactDomainAscoliInMathlibTerms := @note_372

theorem theorem_13_102 {S : Set C(Icc a b, ℝ)} (hc : IsClosed S) :
    IsCompact S ↔ definition_13_98 (ascoliFamily S) ∧ UniformEquicontinuous (ascoliFamily S) :=
  exercise_13_12_58 hc

abbrev ArzelaAscoliForClosedIntervalFamilies := @theorem_13_102

end Bruckner.ElementaryRealAnalysis.Chapter13
