import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesLines

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem exercise_4_9 (f : X → Y) : UniformContinuous f ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set X, Metric.ediam E < ENNReal.ofReal δ →
      Metric.ediam (f '' E) < ENNReal.ofReal ε := by
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro h ε he
    obtain ⟨δ, hd, k⟩ := h (ε/2) (half_pos he)
    refine ⟨δ, hd, fun E hE => lt_of_le_of_lt (Metric.ediam_le_of_forall_dist_le ?_)
      (ENNReal.ofReal_lt_ofReal_iff he |>.mpr (half_lt_self he))⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    apply le_of_lt
    apply k
    have H := (Metric.edist_le_ediam_of_mem hx hy).trans_lt hE
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hd] at H
  intro h ε he
  obtain ⟨δ, hd, k⟩ := h ε he
  refine ⟨δ, hd, fun x y hxy => ?_⟩
  have H := k {x,y} (by rw [Metric.ediam_pair, edist_dist, ENNReal.ofReal_lt_ofReal_iff hd]; exact hxy)
  rwa [image_pair, Metric.ediam_pair, edist_dist, ENNReal.ofReal_lt_ofReal_iff he] at H
abbrev UniformContinuityByDiameter := @exercise_4_9

theorem exercise_4_10_pairs {f : X → Y} (h : ¬UniformContinuous f) :
    ∃ ε > 0, ∃ u v : ℕ → X, Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) ∧
      ∀ n, ε < dist (f (u n)) (f (v n)) := by
  rw [Metric.uniformContinuous_iff] at h
  push Not at h
  obtain ⟨ε, he, k⟩ := h
  choose u v huv using fun n : ℕ => k (1 / (n+1 : ℝ)) (by positivity)
  refine ⟨ε/2, half_pos he, u, v, ?_, fun n => (half_lt_self he).trans_le (huv n).2⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (huv n).1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
abbrev FailureOfUniformContinuityGivesClosePairs := @exercise_4_10_pairs

theorem exercise_4_10 [CompactSpace X] {f : X → Y} (h : Continuous f) :
    UniformContinuous f := by
  by_contra hn
  obtain ⟨ε, he, u, v, ht, hk⟩ := exercise_4_10_pairs hn
  obtain ⟨x, φ, hφ, hu⟩ := CompactSpace.tendsto_subseq u
  have hv : Tendsto (v ∘ φ) atTop (𝓝 x) := hu.congr_dist (ht.comp hφ.tendsto_atTop)
  have H := ((h.tendsto x).comp hu).dist ((h.tendsto x).comp hv)
  rw [dist_self] at H
  exact he.not_ge (ge_of_tendsto H (Eventually.of_forall fun n => (hk (φ n)).le))
abbrev SequentialCompactUniformProof := @exercise_4_10

theorem exercise_4_11 {f : X → Y} (h : UniformContinuous f) {u : ℕ → X}
    (hu : CauchySeq u) : CauchySeq (f ∘ u) := hu.map h
abbrev UniformMapsPreserveCauchy := @exercise_4_11

theorem exercise_4_12 {f : X → Y} {g : Y → Z} (h : UniformContinuous f)
    (k : UniformContinuous g) : UniformContinuous (g ∘ f) := k.comp h
abbrev UniformComposition := @exercise_4_12

theorem exercise_4_13 [CompleteSpace Y] {E : Set X} (hd : Dense E)
    {f : E → Y} (hf : UniformContinuous f) :
    ∃ g : X → Y, UniformContinuous g ∧ (∀ x : E, g x = f x) ∧
      ∀ h : X → Y, Continuous h → (∀ x : E, h x = f x) → h = g := by
  have h := hd.isDenseInducing_val
  have he := h.extend_eq hf.continuous
  have hg : UniformContinuous (h.extend f) :=
    uniformContinuous_uniformly_extend isUniformEmbedding_subtype_val.isUniformInducing
      hd.denseRange_val hf
  exact ⟨_, hg, he, fun k hk he' => hd.denseRange_val.equalizer hk hg.continuous
    (funext fun x => (he' x).trans (he x).symm)⟩
abbrev DenseUniformExtension := @exercise_4_13

theorem exercise_4_11_extension [CompleteSpace Y] {E : Set X}
    {f : E → Y} (hf : UniformContinuous f) (x : X) (u : ℕ → E)
    (hu : Tendsto (fun n => (u n : X)) atTop (𝓝 x)) :
    ∃ y, Tendsto (f ∘ u) atTop (𝓝 y) ∧
      ∀ v : ℕ → E, Tendsto (fun n => (v n : X)) atTop (𝓝 x) →
        Tendsto (f ∘ v) atTop (𝓝 y) := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (exercise_4_11 hf hc)
  refine ⟨y, hy, fun v hv => hy.congr_dist ?_⟩
  have ht : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) := by
    simpa only [dist_self] using! hu.dist hv
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hd', hk⟩ := Metric.uniformContinuous_iff.mp hf ε he
  filter_upwards [ht.eventually (gt_mem_nhds hd')] with n hn
  simpa [Real.dist_eq] using hk hn
abbrev CauchyImageLimitIndependentOfApproximatingSequence := @exercise_4_11_extension

theorem exercise_4_13_intersection {E : Set X} (hd : Dense E) {g : X → Y}
    (hg : Continuous g) (x : X) :
    (⋂ n : ℕ, closure (g '' (E ∩ Metric.ball x (1 / (n+1 : ℝ))))) = {g x} := by
  ext y
  rw [mem_iInter, mem_singleton_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨δ, hδ, k⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x))
      (dist y (g x)/2) (half_pos (dist_pos.mpr hn))
    obtain ⟨n, hn'⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).exists
    have hs : g '' (E ∩ Metric.ball x (1 / (n+1 : ℝ))) ⊆ Metric.closedBall (g x) (dist y (g x)/2) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (k ((Metric.mem_ball.mp hz.2).trans hn')).le
    exact (half_lt_self (dist_pos.mpr hn)).not_ge (Metric.mem_closedBall.mp
      (closure_minimal hs Metric.isClosed_closedBall (h n)))
  rintro rfl n
  apply exercise_4_2 hg
  refine ⟨x, ?_, rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨z, hz, hk⟩ := Metric.mem_closure_iff.mp (hd x) (min ε (1/(n+1 : ℝ))) (by positivity)
  exact ⟨z, ⟨hz, Metric.mem_ball.mpr (by rw [dist_comm]; exact (lt_min_iff.mp hk).2)⟩,
    (lt_min_iff.mp hk).1⟩
abbrev ShrinkingImageClosuresDetermineExtension := @exercise_4_13_intersection

theorem exercise_4_13_failure :
    ∃ E : Set ℝ, Dense E ∧ UniformContinuous (id : E → E) ∧
      ¬∃ g : ℝ → E, Continuous g ∧ ∀ x : E, g x = x := by
  let E : Set ℝ := {0}ᶜ
  have hd : Dense E := by
    rw [dense_iff_closure_eq]
    exact closure_compl_singleton (0 : ℝ)
  refine ⟨E, hd, uniformContinuous_id, ?_⟩
  rintro ⟨g,hg,h⟩
  have he : (fun x => (g x : ℝ)) = id :=
    hd.denseRange_val.equalizer (continuous_subtype_val.comp hg) continuous_id
      (funext fun x => congrArg Subtype.val (h x))
  exact (g 0).property (show (g 0 : ℝ) = 0 from congrFun he 0)
abbrev IncompleteTargetObstructsDenseExtension := @exercise_4_13_failure

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
