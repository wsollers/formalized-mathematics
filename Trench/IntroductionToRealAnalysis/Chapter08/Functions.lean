import Trench.IntroductionToRealAnalysis.Chapter08.Families
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Filter Topology Metric Bornology
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
variable {D S : Set X} {f : X → Y} {x : X} {y : Y}

def p555_l19 (D : Set X) (f : X → Y) := (D, f '' D)
abbrev DomainAndRange := @p555_l19
def definition_8_3_1 (D : Set X) (f : X → Y) (x : X) (y : Y) :=
  x ∈ D ∧ Tendsto f (𝓝[D \ {x}] x) (𝓝 y)
abbrev DeletedLimit := @definition_8_3_1
def definition_8_3_2 (D S : Set X) (f : X → Y) :=
  S ⊆ D ∧ ∀ x ∈ S, ContinuousWithinAt f D x
abbrev ContinuousFromDomain := @definition_8_3_2

theorem p555_l48 : ContinuousWithinAt f D x ↔
    ∀ ε > 0, ∃ δ > 0, f '' (D ∩ ball x δ) ⊆ ball (f x) ε := by
  rw [Metric.continuousWithinAt_iff]
  simp only [image_subset_iff]
  simp only [subset_def,mem_inter_iff,mem_ball,mem_preimage,and_imp]
abbrev BallImageTest := @p555_l48

theorem p555_l50 (h : x ∉ derivedSet D) : ContinuousWithinAt f D x := by
  rw [← continuousWithinAt_sdiff_self,ContinuousWithinAt]
  have k : 𝓝[D \ {x}] x = ⊥ := by
    by_contra k
    exact h (accPt_principal_iff_nhdsWithin.mpr ⟨k⟩)
  rw [k]; exact tendsto_bot
abbrev IsolatedContinuity := @p555_l50

theorem example_8_3_1 {V : Type*} [NormedAddCommGroup V] :
    Continuous (fun x : V => ‖x‖) ∧ ∀ x y : V, |‖x‖-‖y‖| ≤ ‖x-y‖ :=
  ⟨continuous_norm,abs_norm_sub_norm_le⟩
abbrev NormIsContinuous := @example_8_3_1

lemma sequenceTest : Tendsto f (𝓝[D] x) (𝓝 y) ↔
    ∀ u : ℕ → X, (∀ n, u n ∈ D) → Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) := by
  refine ⟨fun h u hu k => h.comp (tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall hu⟩),?_⟩
  intro h
  apply tendsto_iff_seq_tendsto.mpr
  intro u t
  obtain ⟨l,r⟩ := tendsto_nhdsWithin_iff.mp t
  obtain ⟨a,ha⟩ := r.exists
  classical
  let v (n : ℕ) := if u n ∈ D then u n else u a
  have e : u =ᶠ[atTop] v := r.mono fun n hn => (if_pos hn).symm
  have k := h v (fun n => by unfold v; split <;> assumption) (l.congr' e)
  exact k.congr' (e.symm.mono fun n hn => congrArg f hn)

theorem theorem_8_3_3_counterexample :
    ∃ f : ℝ → ℝ, DeletedLimit univ f 0 1 ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ¬ Tendsto (f ∘ u) atTop (𝓝 1) := by
  refine ⟨fun x => if x = 0 then 0 else 1,⟨trivial,?_⟩,fun _ => 0,tendsto_const_nhds,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (if_neg ht.2).symm
  simp only [Function.comp_def,if_true]
  exact fun h => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
abbrev ConstantSequenceTestsTheDeletedValue := theorem_8_3_3_counterexample

theorem theorem_8_3_3_corrected (hx : x ∈ D) :
    DeletedLimit D f x y ↔ ∀ u : ℕ → X, (∀ n, u n ∈ D \ {x}) →
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) :=
  (and_iff_right hx).trans sequenceTest
abbrev SequentialDeletedLimit := @theorem_8_3_3_corrected

theorem theorem_8_3_4 : (x ∈ D ∧ ContinuousWithinAt f D x) ↔ DeletedLimit D f x (f x) :=
  and_congr_right fun _ => continuousWithinAt_sdiff_self.symm
abbrev ContinuityByDeletedLimit := @theorem_8_3_4
theorem theorem_8_3_5 (hx : x ∈ D) :
    (x ∈ D ∧ ContinuousWithinAt f D x) ↔ ∀ u : ℕ → X, (∀ n, u n ∈ D) →
    Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
  (and_iff_right hx).trans sequenceTest
abbrev ContinuityBySequences := @theorem_8_3_5
theorem theorem_8_3_6 (c : ContinuousFromDomain D S f) (k : IsCompact S) : IsCompact (f '' S) :=
  k.image_of_continuousOn fun x hx => (c.2 x hx).mono c.1
abbrev CompactImage := @theorem_8_3_6
abbrev definition_8_3_7 := @Metric.uniformContinuousOn_iff
abbrev UniformMetricTest := @definition_8_3_7
theorem theorem_8_3_8 (c : ContinuousFromDomain D S f) (k : IsCompact S) :
    UniformContinuousOn f S := k.uniformContinuousOn_of_continuous fun x hx => (c.2 x hx).mono c.1
abbrev CompactUniformContinuity := @theorem_8_3_8

theorem exercise_8_3_1 (f : X → Y) :
    (Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s)) ∧
    (Continuous f ↔ ∀ s, IsClosed s → IsClosed (f ⁻¹' s)) :=
  ⟨continuous_def,continuous_iff_isClosed⟩
abbrev InverseImageEquivalences := @exercise_8_3_1
abbrev p559_l14 := @preconnectedSpace_iff_clopen
abbrev NoProperClopenPart := @p559_l14
abbrev exercise_8_3_2 := @Function.Surjective.connectedSpace
abbrev ConnectedSurjectiveImage := @exercise_8_3_2

theorem exercise_8_3_3_a {g : X → ℝ} (k : IsCompact S) (c : ContinuousOn g S) :
    IsBounded (g '' S) := (k.image_of_continuousOn c).isBounded
abbrev CompactRealImageBounded := @exercise_8_3_3_a
theorem exercise_8_3_3_b_corrected {g : X → ℝ} (k : IsCompact S)
    (c : ContinuousOn g S) (s : S.Nonempty) :
    (∃ x ∈ S, g x = sInf (g '' S)) ∧ ∃ y ∈ S, g y = sSup (g '' S) := by
  obtain ⟨x,hx,m⟩ := k.exists_isMinOn s c
  obtain ⟨y,hy,n⟩ := k.exists_isMaxOn s c
  refine ⟨⟨x,hx,(IsLeast.csInf_eq (s := g '' S) ⟨⟨x,hx,rfl⟩,?_⟩).symm⟩,
    ⟨y,hy,(IsGreatest.csSup_eq (s := g '' S) ⟨⟨y,hy,rfl⟩,?_⟩).symm⟩⟩
  · rintro _ ⟨z,hz,rfl⟩; exact m hz
  rintro _ ⟨z,hz,rfl⟩; exact n hz
abbrev ExtremaInNonemptyDomain := @exercise_8_3_3_b_corrected
theorem exercise_8_3_3_b_counterexample :
    IsCompact ({2} : Set ℝ) ∧ ContinuousOn id ({2} : Set ℝ) ∧
    ¬ ∃ x ∈ Icc (0 : ℝ) 1, id x = sInf (id '' ({2} : Set ℝ)) := by
  refine ⟨isCompact_singleton,continuous_id.continuousOn,?_⟩
  norm_num
abbrev ArbitraryIntervalMissesExtremum := exercise_8_3_3_b_counterexample

theorem exercise_8_3_4_a (h : ContinuousOn f S) (a : X) :
    ContinuousOn (fun t => dist (f t) (f a)) S := continuous_dist.comp_continuousOn (h.prodMk continuousOn_const)
abbrev DistanceFromImagePoint := @exercise_8_3_4_a
theorem exercise_8_3_4_b (h : ContinuousOn f S) (a : X) (k : IsCompact S) :
    UniformContinuousOn (fun t => dist (f t) (f a)) S :=
  k.uniformContinuousOn_of_continuous (exercise_8_3_4_a h a)
abbrev UniformDistanceFromImagePoint := @exercise_8_3_4_b
theorem exercise_8_3_4_c (h : ContinuousOn f S) (ha : x ∈ S) (k : IsCompact S) :
    ∃ y ∈ S, ∀ t ∈ S, dist (f t) (f x) ≤ dist (f y) (f x) := by
  obtain ⟨y,m,p⟩ := k.exists_isMaxOn ⟨x,ha⟩ (exercise_8_3_4_a h x)
  exact ⟨y,m,fun _ ht => p ht⟩
abbrev MostDistantImagePoint := @exercise_8_3_4_c
abbrev exercise_8_3_5 := @Continuous.comp
abbrev ContinuousComposite := @exercise_8_3_5
end Trench.IntroductionToRealAnalysis.Chapter08
