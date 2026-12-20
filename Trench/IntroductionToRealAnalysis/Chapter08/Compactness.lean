import Trench.IntroductionToRealAnalysis.Chapter08.SequenceSpaces
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Filter Topology Metric Bornology
open scoped ENNReal Classical
variable {X : Type*} [MetricSpace X] {S T : Set X}

def p546_l50 {ι : Type*} (T : Set X) (U : ι → Set X) := (∀ i, IsOpen (U i)) ∧ T ⊆ ⋃ i, U i
abbrev OpenCover := @p546_l50
abbrev p546_l56 := @isCompact_iff_finite_subcover
abbrev FiniteSubcoverProperty := @p546_l56
abbrev p546_l66 := @Metric.isCompact_iff_isClosed_bounded
abbrev ProperSpaceHeineBorel := @p546_l66

theorem definition_8_2_1 :
    (IsBounded T ↔ ediam T ≠ ∞) ∧
    ∀ r, ediam T ≤ r ↔ ∀ x ∈ T, ∀ y ∈ T, edist x y ≤ r :=
  ⟨Metric.isBounded_iff_ediam_ne_top,fun _ => Metric.ediam_le_iff⟩
abbrev ExtendedDiameterAndBoundedness := @definition_8_2_1

theorem p540_l07 {S : ℕ → Set X} (h : Antitone S) :
    Shrinks S ↔ Tendsto (fun n => ediam (S n)) atTop (𝓝 0) := by
  constructor
  · intro d
    rw [ENNReal.tendsto_nhds_zero]
    intro ε e
    by_cases w : ε = ∞
    · subst ε; exact Eventually.of_forall fun _ => le_top
    obtain ⟨n,k⟩ := d ε.toReal (ENNReal.toReal_pos e.ne' w)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (ediam_mono (h hm)).trans ((ediam_le_of_forall_dist_le
      (fun x hx y hy => (k x hx y hy).le)).trans_eq (ENNReal.ofReal_toReal w))
  intro t ε e
  obtain ⟨n,k⟩ := (t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr e))).exists
  refine ⟨n,fun x hx y hy => (ENNReal.ofReal_lt_ofReal_iff e).mp ?_⟩
  rw [← edist_dist]
  exact (edist_le_ediam_of_mem hx hy).trans_lt k
abbrev ShrinkingMeansVanishingExtendedDiameter := @p540_l07
abbrev definition_8_2_2 := @IsCompact
abbrev CompactSet := @definition_8_2_2

theorem theorem_8_2_3 :
    IsCompact T ↔ ∀ B ⊆ T, B.Infinite → ∃ x ∈ T, x ∈ derivedSet B :=
  isCompact_iff_isSeqCompact.trans (isCountablyCompact_iff_isSeqCompact.symm.trans
    isCountablyCompact_iff_infinite_subset_has_accPt)
abbrev InfiniteSubsetCriterion := @theorem_8_2_3

theorem p547_l32 {ι : Type*} (U : ι → Set X) (u : OpenCover T U)
    (h : ∀ B ⊆ T, B.Infinite → ∃ x ∈ T, x ∈ derivedSet B) :
    ∃ t : Set ι, t.Countable ∧ T ⊆ ⋃ i ∈ t, U i := by
  obtain ⟨s,k⟩ := (theorem_8_2_3.mpr h).elim_finite_subcover U u.1 u.2
  exact ⟨s,s.finite_toSet.countable,k⟩
abbrev CountableSubcoverFromAccumulation := @p547_l32

theorem p547_l36 (h : ∀ B ⊆ T, B.Infinite → ∃ x ∈ T, x ∈ derivedSet B) {ε : ℝ} (e : 0 < ε) :
    ∃ t ⊆ T, t.Finite ∧ T ⊆ ⋃ x ∈ t, ball x ε :=
  finite_cover_balls_of_compact (theorem_8_2_3.mpr h) e
abbrev FiniteNetsWithInternalCenters := @p547_l36

theorem p547_l53_counterexample :
    IsCompact (Icc (-1:ℝ) 1) ∧ ¬ ∃ x, Icc (-1:ℝ) 1 ⊆ ball x 1 := by
  refine ⟨isCompact_Icc,?_⟩
  rintro ⟨x,h⟩
  have l := mem_ball.mp (h (show (-1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num))
  have r := mem_ball.mp (h (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num))
  have k := dist_triangle (-1:ℝ) x 1
  rw [dist_comm x 1] at k
  norm_num [Real.dist_eq] at l r k
  linarith
abbrev FirstNetNeedsMultipleCenters := p547_l53_counterexample

theorem p548_l31_counterexample :
    (Icc (-1:ℝ) 1).Infinite ∧
    (∀ B ⊆ Icc (-1:ℝ) 1, B.Infinite → ∃ x ∈ Icc (-1:ℝ) 1, x ∈ derivedSet B) ∧
    (∀ n : ℕ, (-1:ℝ)^n ∈ Icc (-1:ℝ) 1) ∧
    ¬ ∃ x, Tendsto (fun n : ℕ => (-1:ℝ)^n) atTop (𝓝 x) := by
  refine ⟨Icc_infinite (by norm_num),theorem_8_2_3.mp isCompact_Icc,?_,?_⟩
  · intro n
    exact abs_le.mp (by simp [abs_pow])
  rintro ⟨x,h⟩
  obtain ⟨n,k⟩ := Metric.cauchySeq_iff.mp h.cauchySeq 1 one_pos
  have l := k n le_rfl (n+1) (Nat.le_succ _)
  rw [Real.dist_eq,pow_succ,mul_neg_one,sub_neg_eq_add,← two_mul,abs_mul,abs_pow] at l
  norm_num at l
abbrev AlternationNeedsSubsequence := p548_l31_counterexample
theorem p548_l31_corrected (U : ℕ → Set X) (h : OpenCover T U)
    (k : ∀ B ⊆ T, B.Infinite → ∃ x ∈ T, x ∈ derivedSet B)
    (u : ℕ → X) (m : ∀ n, u n ∈ T) : ∃ i n, i ≤ n ∧ u n ∈ U i := by
  obtain ⟨x,hx,φ,s,l⟩ := (theorem_8_2_3.mpr k).tendsto_subseq m
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h.2 hx)
  obtain ⟨j,hj,v⟩ := ((s.tendsto_atTop.eventually (eventually_ge_atTop i)).and
    (l.eventually ((h.1 i).mem_nhds hi))).exists
  exact ⟨i,φ j,hj,v⟩
abbrev SubsequencePrecludesEscapingEveryPrefix := @p548_l31_corrected
abbrev p548_l41 := @Set.Finite.isCompact
abbrev FiniteSetsCompact := @p548_l41
abbrev theorem_8_2_4 := @isCompact_iff_isSeqCompact
abbrev SequentialCompactnessCriterion := @theorem_8_2_4
theorem theorem_8_2_5 (k : IsCompact T) {u : ℕ → X} (h : ∀ n, u n ∈ T) (c : CauchySeq u) :
    ∃ x ∈ T, Tendsto u atTop (𝓝 x) := k.isSeqCompact.exists_tendsto h c
abbrev CompactCauchyLimit := @theorem_8_2_5
theorem theorem_8_2_6 (k : IsCompact T) : IsClosed T ∧ IsBounded T := ⟨k.isClosed,k.isBounded⟩
abbrev CompactClosedBounded := @theorem_8_2_6
abbrev definition_8_2_7 := @Metric.totallyBounded_iff
abbrev FiniteBallNets := @definition_8_2_7
abbrev theorem_8_2_8 := @IsCompact.totallyBounded
abbrev CompactTotallyBounded := @theorem_8_2_8

theorem p549_l37 (h : ∀ x y : X, dist x y = disc x y) (S : Set X) :
    IsClosed S ∧ IsBounded S ∧ (S.Infinite → ¬ TotallyBounded S ∧ ¬ IsCompact S) := by
  refine ⟨(p535_l33 h S).1,Metric.isBounded_iff.mpr ⟨1,fun x _ y _ => ?_⟩,?_⟩
  · rw [h,disc]; split <;> norm_num
  intro inf
  have nt : ¬ TotallyBounded S := by
    intro t
    obtain ⟨u,f,k⟩ := Metric.totallyBounded_iff.mp t 1 one_pos
    exact inf (f.subset (by simpa [discBall h] using k))
  exact ⟨nt,fun c => nt c.totallyBounded⟩
abbrev DiscreteClosedBoundedNoncompact := @p549_l37

theorem p550_l07_corrected {ε : ℝ} (h : ¬ ∃ t : Set X, t.Finite ∧ S ⊆ ⋃ y ∈ t, ball y ε)
    (t : Set X) (f : t.Finite) : ∃ x ∈ S, ∀ y ∈ t, ε ≤ dist x y := by
  by_contra! k
  exact h ⟨t,f,fun x hx => by
    obtain ⟨y,hy,e⟩ := k x hx
    exact mem_iUnion₂.mpr ⟨y,hy,e⟩⟩
abbrev FailedNetGivesWeakSeparation := @p550_l07_corrected

theorem p550_l07_counterexample :
    letI := asMetric (example_8_1_2 (X := ℕ))
    letI : Dist ℕ := ⟨disc⟩
    (¬ ∃ t : Set ℕ, t.Finite ∧ univ ⊆ ⋃ y ∈ t, ball y 1) ∧
    ∀ x y : ℕ, ¬ 1 < dist x y := by
  letI := asMetric (example_8_1_2 (X := ℕ))
  letI : Dist ℕ := ⟨disc⟩
  have h : ∀ x y : ℕ, dist x y = disc x y := fun _ _ => rfl
  refine ⟨?_,fun x y => ?_⟩
  · rintro ⟨t,f,k⟩
    exact Set.infinite_univ (f.subset (by simpa [discBall h] using k))
  rw [h,disc]; split <;> norm_num
abbrev DiscreteSeparationNotStrict := @p550_l07_counterexample

theorem theorem_8_2_9 [CompleteSpace X] (h : IsClosed T) (k : TotallyBounded T) : IsCompact T :=
  isCompact_iff_totallyBounded_isComplete.mpr ⟨k,h.isComplete⟩
abbrev CompleteClosedNetCriterion := @theorem_8_2_9
abbrev exercise_8_2_1 := @isCompact_iUnion
abbrev CompactFiniteUnion := @exercise_8_2_1
abbrev exercise_8_2_2_a := @IsCompact.of_isClosed_subset
abbrev ClosedSubsetCompact := @exercise_8_2_2_a
theorem exercise_8_2_2_b {F : Set (Set X)} (h : ∀ A ∈ F, IsClosed A)
    (k : ∃ A ∈ F, IsCompact A) : IsCompact (⋂₀ F) := by
  obtain ⟨A,m,c⟩ := k
  exact c.of_isClosed_subset (isClosed_sInter h) (sInter_subset_of_mem m)
abbrev CompactIntersectionFromOneMember := @exercise_8_2_2_b
theorem exercise_8_2_2_c_corrected {F : Set (Set X)} (ne : F.Nonempty)
    (h : ∀ A ∈ F, IsCompact A) : IsCompact (⋂₀ F) := by
  obtain ⟨A,m⟩ := ne
  exact exercise_8_2_2_b (fun B k => (h B k).isClosed) ⟨A,m,h A m⟩
abbrev CompactNonemptyFamilyIntersection := @exercise_8_2_2_c_corrected
theorem exercise_8_2_2_c_counterexample : ¬ IsCompact (⋂₀ (∅ : Set (Set ℝ))) := by
  rw [sInter_empty]
  intro c
  obtain ⟨b,hb⟩ := c.bddAbove
  exact (lt_add_one b).not_ge (hb (mem_univ (b+1)))
abbrev EmptyIntersectionIsWholeLine := exercise_8_2_2_c_counterexample

def p554_l19 (s t : Set X) := sInf ((fun z : X × X => dist z.1 z.2) '' (s ×ˢ t))
abbrev DistanceBetweenSets := @p554_l19
theorem exercise_8_2_3 (s : S.Nonempty) (t : T.Nonempty) (h : IsCompact S) (k : IsCompact T) :
    ∃ x ∈ S, ∃ y ∈ T, DistanceBetweenSets S T = dist x y := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,m⟩ := (h.prod k).exists_isMinOn (s.prod t)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨x,hx,y,hy,IsLeast.csInf_eq ⟨⟨(x,y),⟨hx,hy⟩,rfl⟩,?_⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  exact m hz
abbrev SetDistanceAttained := @exercise_8_2_3
abbrev exercise_8_2_4_a := @TotallyBounded.isBounded
abbrev TotallyBoundedImpliesBounded := @exercise_8_2_4_a

def spike (n : ℕ) : BSeq := lp.single ∞ n 1
theorem exercise_8_2_4_b : IsBounded (range spike) ∧ ¬ TotallyBounded (range spike) := by
  constructor
  · apply (Metric.isBounded_iff_subset_closedBall 0).mpr
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    apply lp.norm_le_of_forall_le zero_le_one
    intro j
    by_cases e : j = i
    · simp [spike,e]
    simp [spike,lp.coeFn_single,Pi.single_apply,e,Ne.symm e]
  intro h
  have c := theorem_8_2_9 isClosed_closure h.closure
  obtain ⟨_,_,φ,p,q⟩ := c.tendsto_subseq (fun i => subset_closure (mem_range_self (f := spike) i))
  obtain ⟨n,k⟩ := Metric.cauchySeq_iff.mp q.cauchySeq 1 one_pos
  have l := (coordLe _ _ (φ n)).trans_lt (k n le_rfl (n+1) (Nat.le_succ _))
  have ne := (p (Nat.lt_succ_self n)).ne
  simp [spike,Function.comp_def,lp.coeFn_single,Pi.single_apply,ne,ne.symm,Real.dist_eq] at l
abbrev CoordinateSpikesNotTotallyBounded := exercise_8_2_4_b

theorem exercise_8_2_5_corrected (h : IsCompact T) (ne : T.Nonempty) :
    ∃ x ∈ T, ∃ y ∈ T, dist x y = diam T := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,m⟩ := (h.prod h).exists_isMaxOn (ne.prod ne)
    (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨x,hx,y,hy,le_antisymm (dist_le_diam_of_mem h.isBounded hx hy)
    (diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => m (show (a,b) ∈ T ×ˢ T from ⟨ha,hb⟩))⟩
abbrev NonemptyDiameterAttained := @exercise_8_2_5_corrected
theorem exercise_8_2_5_counterexample : IsCompact (∅ : Set ℝ) ∧ ¬ (∅ : Set ℝ).Nonempty :=
  ⟨isCompact_empty,not_nonempty_empty⟩
abbrev EmptyDiameterHasNoWitness := exercise_8_2_5_counterexample

theorem exercise_8_2_8 (x : X) :
    IsBounded S ↔ IsBounded ((fun y => dist y x) '' S) := by
  rw [Metric.isBounded_iff_subset_closedBall x,Metric.isBounded_iff_subset_closedBall (0:ℝ)]
  simp [Set.subset_def,Real.dist_eq,abs_of_nonneg dist_nonneg]
abbrev RadialBoundedness := @exercise_8_2_8
theorem exercise_8_2_9_a (h : IsBounded S) : IsBounded (closure S) ∧ diam (closure S) = diam S :=
  ⟨h.closure,Metric.diam_closure S⟩
abbrev ClosurePreservesDiameter := @exercise_8_2_9_a
theorem exercise_8_2_9_b (h : ∀ s : Set X, IsBounded s → IsClosed s → IsCompact s) :
    CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨a,_,ha⟩ := theorem_8_2_5 (h _ hu.isBounded_range.closure isClosed_closure)
    (fun n => subset_closure (mem_range_self n)) hu
  exact ⟨a,ha⟩
abbrev ProperImpliesComplete := @exercise_8_2_9_b
theorem exercise_8_2_12 (s : ℕ → Set X) (k : IsCompact (s 0)) (c : ∀ n, IsClosed (s n))
    (ne : ∀ n, (s n).Nonempty) (h : ∀ n, s (n+1) ⊆ s n)
    (d : Tendsto (fun n => diam (s n)) atTop (𝓝 0)) :
    ∃ a, (⋂ n, s n) = {a} := by
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s h ne k c
  refine ⟨a,p540_l13 ?_ a ha⟩
  intro ε e
  obtain ⟨n,l⟩ := (d.eventually (gt_mem_nhds e)).exists
  have b := k.isBounded.subset (antitone_nat_of_succ_le h (Nat.zero_le n))
  exact ⟨n,fun _ hx _ hy => (dist_le_diam_of_mem b hx hy).trans_lt l⟩
abbrev CompactNestedSingleton := @exercise_8_2_12
end Trench.IntroductionToRealAnalysis.Chapter08
