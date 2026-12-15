import Bartle.RealAnalysis.Chapter11.Metrics

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology
open scoped Classical
universe u
variable {S : Type u} {T : Type*} {ι : Type*}

def ballOpen (d : S → S → ℝ) (G : Set S) := ∀ x ∈ G, MetricNeighborhood d x G

theorem hint_11_4_7 (x : S) : DistanceBall discrete x 1 = {x} := by
  ext y
  by_cases h : x = y
  · subst y; simp [DistanceBall,definition_11_4_3,discrete]
  · simp [DistanceBall,definition_11_4_3,discrete,h,Ne.symm h]

theorem exercise_11_4_7 (G : Set S) : ballOpen discrete G ∧ ballOpen discrete Gᶜ := by
  have o (A : Set S) : ballOpen discrete A := fun x h =>
    ⟨1,one_pos,by change DistanceBall discrete x 1 ⊆ A; rw [hint_11_4_7]; exact singleton_subset_iff.mpr h⟩
  exact ⟨o G,o Gᶜ⟩

theorem definition_11_4_9_counterexample :
    IsOpen (∅ : Set ℝ) ∧ ¬ ∀ x : ℝ, ∃ U ∈ 𝓝 x, U ⊆ (∅ : Set ℝ) := by
  refine ⟨isOpen_empty,fun h => ?_⟩
  obtain ⟨U,p,s⟩ := h 0
  exact s (mem_of_mem_nhds p)

section
variable [PseudoMetricSpace S] [PseudoMetricSpace T] {G : Set S} {f : S → T}

theorem definition_11_4_9_corrected : IsOpen G ↔ ∀ x ∈ G, ∃ U ∈ 𝓝 x, U ⊆ G :=
  ⟨fun h _ hx => ⟨G,h.mem_nhds hx,Subset.rfl⟩,fun h => isOpen_iff_mem_nhds.mpr
    fun x hx => by obtain ⟨_,p,s⟩ := h x hx; exact mem_of_superset p s⟩

lemma openBridge : IsOpen G ↔ ballOpen dist G := by
  simp only [ballOpen,neighborhoodBridge,isOpen_iff_mem_nhds]

theorem definition_11_4_9_closed : IsClosed G ↔ ballOpen dist Gᶜ :=
  isOpen_compl_iff.symm.trans openBridge

theorem p343_l33_open (U : ι → Set S) (h : ∀ i, IsOpen (U i)) :
    IsOpen (⋃ i, U i) ∧ (Finite ι → IsOpen (⋂ i, U i)) :=
  ⟨isOpen_iUnion h,fun _ => isOpen_iInter_of_finite h⟩

theorem p343_l33_closed (F : ι → Set S) (h : ∀ i, IsClosed (F i)) :
    IsClosed (⋂ i, F i) ∧ (Finite ι → IsClosed (⋃ i, F i)) :=
  ⟨isClosed_iInter h,fun _ => isClosed_iUnion_of_finite h⟩

theorem exercise_11_4_9 (x : S) (ε : ℝ) : IsOpen (DistanceBall dist x ε) := by
  rw [ballBridge]; exact Metric.isOpen_ball

theorem p343_l48 (c : S) : ContinuousAt f c ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, dist x c < δ → dist (f x) (f c) < ε :=
  Metric.continuousAt_iff

theorem definition_11_4_10 (c : S) : ContinuousAt f c ↔
    ∀ ε > 0, ∃ δ > 0, MapsTo f (DistanceBall dist c δ) (DistanceBall dist (f c) ε) := by
  simp only [p343_l48,ballBridge,MapsTo,Metric.mem_ball]

theorem hint_11_4_10 (h : Continuous f) {V : Set T} (o : IsOpen V) {x : S} (hx : x ∈ f ⁻¹' V) :
    ∃ ε > 0, ∃ δ > 0, DistanceBall dist (f x) ε ⊆ V ∧
      MapsTo f (DistanceBall dist x δ) (DistanceBall dist (f x) ε) := by
  obtain ⟨ε,l,q⟩ := openBridge.mp o (f x) hx
  obtain ⟨δ,r,t⟩ := (definition_11_4_10 x).mp (h.continuousAt) ε l
  exact ⟨ε,l,δ,r,q,t⟩

theorem theorem_11_4_11 : Continuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V) := by
  constructor
  · intro h V o
    apply openBridge.mpr
    intro x hx
    obtain ⟨_,_,δ,p,s,m⟩ := hint_11_4_10 h o hx
    exact ⟨δ,p,fun _ a => s (m a)⟩
  · intro h
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (definition_11_4_10 x).mpr
    intro e p
    exact openBridge.mp (h _ (exercise_11_4_9 (f x) e)) x
      (by rw [mem_preimage,ballBridge]; exact Metric.mem_ball_self p)

theorem exercise_11_4_10 : Continuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V) :=
  theorem_11_4_11

theorem p344_l05 : CompactSpace S ↔ ∀ {κ : Type u} (V : κ → Set S),
    (∀ i, IsOpen (V i)) → (univ ⊆ ⋃ i, V i) → ∃ s : Finset κ, univ ⊆ ⋃ i ∈ s, V i :=
  ⟨fun h => (isCompact_univ_iff.mpr h).elim_finite_subcover,
    fun h => isCompact_univ_iff.mp (isCompact_of_finite_subcover h)⟩

variable {g : S → ℝ}

theorem hint_11_4_11 (h : Continuous g) (V : ι → Set ℝ)
    (o : ∀ i, IsOpen (V i)) (c : range g ⊆ ⋃ i, V i) :
    (∀ i, IsOpen (g ⁻¹' V i)) ∧ univ ⊆ ⋃ i, g ⁻¹' V i := by
  refine ⟨fun i => theorem_11_4_11.mp h _ (o i),fun x _ => ?_⟩
  obtain ⟨i,p⟩ := mem_iUnion.mp (c (mem_range_self x))
  exact mem_iUnion.mpr ⟨i,p⟩

theorem theorem_11_4_12 [CompactSpace S] (h : Continuous g) : IsCompact (range g) := by
  apply isCompact_of_finite_subcover
  intro κ V o c
  obtain ⟨m,r⟩ := hint_11_4_11 h V o c
  obtain ⟨s,t⟩ := isCompact_univ.elim_finite_subcover _ m r
  refine ⟨s,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,p⟩ := mem_iUnion.mp (t (mem_univ x))
  obtain ⟨hi,q⟩ := mem_iUnion.mp p
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,q⟩⟩

theorem exercise_11_4_11 [CompactSpace S] (h : Continuous g) : IsCompact (range g) :=
  theorem_11_4_12 h

theorem p344_l15 [CompactSpace S] (h : Continuous g) :
    ∃ M > 0, ∀ x, |g x| ≤ M := by
  obtain ⟨M,b⟩ := (theorem_11_4_12 h).isBounded.exists_norm_le
  refine ⟨max 1 M,by positivity,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (b _ (mem_range_self x)).trans (le_max_right ..)

theorem p344_l16 [CompactSpace S] [Nonempty S] (h : Continuous g) :
    (∃ x, IsLeast (range g) (g x)) ∧ (∃ y, IsGreatest (range g) (g y)) := by
  obtain ⟨l,r⟩ := exercise_11_2_10 (theorem_11_4_12 h) (range_nonempty g)
  obtain ⟨a,e⟩ := l.1
  obtain ⟨b,k⟩ := r.1
  exact ⟨⟨a,e.symm ▸ l⟩,b,k.symm ▸ r⟩

theorem p344_l17 [CompactSpace S] (h : Continuous g) : UniformContinuous g :=
  CompactSpace.uniformContinuous_of_continuous h

def p345_l45 (A : Set S) := ∃ x : S, ∃ B > 0, A ⊆ {y | dist y x ≤ B}

end

theorem exercise_11_4_12_counterexample :
    letI : MetricSpace Empty := p340_l14 example_11_4_2_f
    IsCompact (∅ : Set Empty) ∧ IsClosed (∅ : Set Empty) ∧ ¬ p345_l45 (∅ : Set Empty) := by
  letI : MetricSpace Empty := p340_l14 example_11_4_2_f
  exact ⟨isCompact_empty,isClosed_empty,fun ⟨x,_⟩ => Empty.elim x⟩

theorem exercise_11_4_12_corrected [MetricSpace S] [Nonempty S] {A : Set S}
    (h : IsCompact A) : IsClosed A ∧ p345_l45 A := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨B,p,b⟩ := h.isBounded.subset_closedBall_lt 0 x
  exact ⟨h.isClosed,x,B,p,b⟩

abbrev DiscreteSingletonBall := @hint_11_4_7
abbrev DiscreteClopenSets := @exercise_11_4_7
abbrev EmptyOpenObstruction := @definition_11_4_9_counterexample
abbrev OpenMetricSet := @definition_11_4_9_corrected
abbrev ClosedMetricSet := @definition_11_4_9_closed
abbrev MetricOpenOperations := @p343_l33_open
abbrev MetricClosedOperations := @p343_l33_closed
abbrev OpenRadiusBall := @exercise_11_4_9
abbrev MetricEpsilonDelta := @p343_l48
abbrev BallContinuity := @definition_11_4_10
abbrev PullBackBallWitness := @hint_11_4_10
abbrev MetricGlobalContinuity := @theorem_11_4_11
abbrev ProveMetricGlobalContinuity := @exercise_11_4_10
abbrev CompactSpaceCoverTest := @p344_l05
abbrev PullBackRangeCover := @hint_11_4_11
abbrev CompactRealRange := @theorem_11_4_12
abbrev ProveCompactRealRange := @exercise_11_4_11
abbrev CompactSpaceBound := @p344_l15
abbrev CompactSpaceExtrema := @p344_l16
abbrev CompactSpaceUniformity := @p344_l17
abbrev CenteredBound := @p345_l45
abbrev MissingAmbientCenter := @exercise_11_4_12_counterexample
abbrev CompactClosedAndCentered := @exercise_11_4_12_corrected

end
end Bartle.RealAnalysis.Chapter11
