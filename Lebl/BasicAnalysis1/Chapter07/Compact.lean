import Lebl.BasicAnalysis1.Chapter07.OtherDistances
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Filter Bornology
open scoped Topology
universe v
variable {X : Type v} [MetricSpace X] {K S : Set X} {u : ℕ → X} {p : X}

def CauchyBy {A : Type*} (d : A → A → ℝ) (u : ℕ → A) :=
  ∀ ε > 0, ∃ M, ∀ n ≥ M, ∀ k ≥ M, d (u n) (u k) < ε

theorem definition_7_4_1 : CauchySeq u ↔ CauchyBy dist u := Metric.cauchySeq_iff
abbrev MetricCauchyTest := @definition_7_4_1 -- 279:9-17 Pairwise small distances on a common inclusive tail.

theorem proposition_7_4_2 (l : SeqLim u p) : CauchySeq u := l.cauchySeq
abbrev ConvergentImpliesCauchy := @proposition_7_4_2 -- 279:18-23 All convergent metric sequences are Cauchy.

theorem definition_7_4_3 : CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ p, SeqLim u p :=
  ⟨fun _ _ h => cauchySeq_tendsto_of_complete h,fun h => Metric.complete_of_cauchySeq_tendsto h⟩
abbrev MetricSequentialCompleteness := @definition_7_4_3 -- 279:24-26 Completeness by convergence of every Cauchy sequence.

theorem proposition_7_4_4 (n : ℕ) : CompleteSpace (E n) := inferInstance
abbrev EuclideanCompleteness := proposition_7_4_4 -- 279:27-57 Euclidean space is complete in every finite dimension.

theorem proposition_7_4_5 (a b : ℝ) : CompleteSpace (Segment a b) := inferInstance
abbrev UniformMetricCompleteness := proposition_7_4_5 -- 280:3-11 Continuous functions on a closed bounded interval are complete for uniform distance.

def recip (n : ℕ) : ℝ := 1/(n+1)
theorem recipPos (n) : 0 < recip n := by unfold recip; positivity
theorem recipNull : SeqLim recip 0 := tendsto_one_div_add_atTop_nhds_zero_nat
theorem recipAnti : StrictAnti recip := by
  intro i j h
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

theorem p280_l12 : (∀ n, recip n ∈ Ioc (0:ℝ) 1) ∧ CauchySeq recip ∧
    (¬∃ p ∈ Ioc (0:ℝ) 1, SeqLim recip p) ∧ ¬CompleteSpace (Ioc (0:ℝ) 1) := by
  have a (n) : recip n ∈ Ioc (0:ℝ) 1 :=
    ⟨recipPos _,div_le_one_of_le₀ (by simp) (by positivity)⟩
  have e : ¬∃ p ∈ Ioc (0:ℝ) 1, SeqLim recip p := by
    rintro ⟨p,h,t⟩; exact h.1.ne (tendsto_nhds_unique recipNull t)
  refine ⟨a,recipNull.cauchySeq,e,fun h => ?_⟩
  exact e ⟨0,(completeSpace_coe_iff_isComplete.mp h).isClosed.mem_of_tendsto
    recipNull (Eventually.of_forall a),recipNull⟩
abbrev MissingReciprocalLimit := p280_l12 -- 280:12-18 The half-open bounded segment loses a Cauchy limit and is incomplete.

theorem proposition_7_4_6 [CompleteSpace X] (c : IsClosed S) : CompleteSpace S :=
  completeSpace_coe_iff_isComplete.mpr c.isComplete
abbrev ClosedSubspaceComplete := @proposition_7_4_6 -- 280:19-20 A closed subspace of a complete metric space is complete.

def p280_l35 {ι : Type*} (S : Set X) (U : ι → Set X) := (∀ i, IsOpen (U i)) ∧ S ⊆ ⋃ i, U i
abbrev Covered := @p280_l35
abbrev IndexedOpenCover := @p280_l35 -- 280:23-36 An indexed family of ambient open sets whose union contains the given set.
def CompactBy {A : Type v} (d : A → A → ℝ) (s : Set A) :=
  ∀ {ι : Type v} (U : ι → Set A), (∀ i, Opens d (U i)) → s ⊆ ⋃ i, U i →
    ∃ t : Finset ι, s ⊆ ⋃ i ∈ t, U i

theorem definition_7_4_7 : IsCompact K ↔
    ∀ {ι : Type v} (U : ι → Set X), Covered K U → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i := by
  constructor
  · exact fun h _ U k => h.elim_finite_subcover U k.1 k.2
  · exact fun h => isCompact_iff_finite_subcover.mpr fun {_} U o k => h U ⟨o,k⟩
abbrev OpenCoverCompactness := @definition_7_4_7 -- 280:23-36 Every indexed open cover admits a finite subcover.

def BadCover (S : Set X) (U : ℕ → Set X) :=
  Covered S U ∧ ∀ t : Finset ℕ, ¬S ⊆ ⋃ i ∈ t, U i

theorem risingCover {U : ℕ → Set X} (o : ∀ i, IsOpen (U i)) (m : Monotone U)
    (c : ∀ x ∈ S, ∃ i, x ∈ U i) (k : ∀ i, ∃ x ∈ S, x ∉ U i) : BadCover S U := by
  refine ⟨⟨o,fun x hx => mem_iUnion.mpr (c x hx)⟩,fun t h => ?_⟩
  obtain ⟨x,a,b⟩ := k (t.sup id)
  obtain ⟨i,j,l⟩ := mem_iUnion₂.mp (h a)
  exact b (m (Finset.le_sup (f := id) j) l)

theorem badCoverNotCompact {U : ℕ → Set X} (h : BadCover S U) : ¬IsCompact S := by
  intro k
  obtain ⟨t,c⟩ := k.elim_finite_subcover U h.1.1 h.1.2
  exact h.2 t c

def strips (n : ℕ) := Ioo (recip (n+2)) (1-recip (n+2))

theorem example_7_4_8 :
    BadCover (univ : Set ℝ) (fun n => Ioo (-(n+1:ℝ)) (n+1)) ∧
    BadCover (Ioo (0:ℝ) 1) strips ∧ ¬IsCompact (univ : Set ℝ) ∧
    ¬IsCompact (Ioo (0:ℝ) 1) ∧ IsCompact ({0} : Set ℝ) ∧ ∀ a b : ℝ, IsCompact (Icc a b) := by
  have a : BadCover (univ : Set ℝ) (fun n => Ioo (-(n+1:ℝ)) (n+1)) := by
    apply risingCover (fun _ => isOpen_Ioo) (fun i j h => Ioo_subset_Ioo (by gcongr) (by gcongr))
    · intro x _
      obtain ⟨n,k⟩ := exists_nat_gt |x|
      exact ⟨n,abs_lt.mp (by linarith : |x| < n+1)⟩
    · exact fun i => ⟨i+1,trivial,fun h => lt_irrefl _ h.2⟩
  have b : BadCover (Ioo (0:ℝ) 1) strips := by
    refine risingCover (fun _ => isOpen_Ioo) (fun i j h =>
      Ioo_subset_Ioo (recipAnti.antitone (Nat.add_le_add_right h _))
        (sub_le_sub_left (recipAnti.antitone (Nat.add_le_add_right h _)) _)) ?_ ?_
    · intro x hx
      obtain ⟨n,k⟩ := (recipNull.eventually
        (gt_mem_nhds (lt_min hx.1 (sub_pos.mpr hx.2)))).exists
      have t := lt_min_iff.mp ((recipAnti (show n < n+2 by omega)).trans k)
      exact ⟨n,t.1,by linarith [t.2]⟩
    · exact fun i => ⟨recip (i+2),⟨recipPos _,by
        simpa [recip] using recipAnti (show 0 < i+2 by omega)⟩,fun h => lt_irrefl _ h.1⟩
  exact ⟨a,b,badCoverNotCompact a,badCoverNotCompact b,isCompact_singleton,fun _ _ => isCompact_Icc⟩
abbrev LineAndIntervalCovers := example_7_4_8 -- 280:37-50 Two explicit covers with no finite subcover contrast with a singleton and closed segments.

theorem proposition_7_4_9_counterexample : IsCompact (∅ : Set Empty) ∧
    ¬∃ p : Empty, ∃ r : ℝ, ∀ x ∈ (∅ : Set Empty), example_7_1_7 p x ≤ r := by
  exact ⟨isCompact_empty,fun ⟨p,_⟩ => nomatch p⟩
abbrev EmptyCompactNoCenter := proposition_7_4_9_counterexample -- 280:51-281:3 The compact empty set need not have a center in its ambient type.

theorem proposition_7_4_9_corrected [Nonempty X] (k : IsCompact K) :
    IsClosed K ∧ definition_7_1_12 K := ⟨k.isClosed,boundBridge.mpr k.isBounded⟩
abbrev CompactClosedAndBounded := @proposition_7_4_9_corrected -- 280:51-281:49 Compact sets are closed and center-bounded in a nonempty ambient space.

theorem p281_l03 (h : IsCompact K) (p : X) :
    Covered K (fun n : ℕ => ball p ((n:ℝ)+1)) ∧
    ∃ n : ℕ, K ⊆ ball p ((n:ℝ)+1) := by
  have c : K ⊆ ⋃ n : ℕ, ball p ((n:ℝ)+1) := by
    intro x _
    obtain ⟨n,i⟩ := exists_nat_gt (dist x p)
    exact mem_iUnion.mpr ⟨n,by rw [mem_ball]; linarith⟩
  obtain ⟨s,k⟩ := h.elim_finite_subcover _ (fun _ => isOpen_ball) c
  refine ⟨⟨fun _ => isOpen_ball,c⟩,s.sup id,fun x hx => ?_⟩
  obtain ⟨n,i,t⟩ := mem_iUnion₂.mp (k hx)
  have l : n ≤ s.sup id := Finset.le_sup (f := id) i
  exact ball_subset_ball (show (n:ℝ)+1 ≤ ((s.sup id : ℕ):ℝ)+1 by gcongr) t
abbrev CompactInsideIntegerBall := @p281_l03 -- 281:3-16 In the increasing cover by integer-radius balls at any fixed point one member contains the whole compact set.

theorem p281_l17 {x : X} (a : x ∈ closure K) (b : x ∉ K) :
    BadCover K (fun n => (closedBall x (recip n))ᶜ) := by
  refine risingCover (fun _ => isClosed_closedBall.isOpen_compl)
    (fun i j h => compl_subset_compl.mpr (closedBall_subset_closedBall (recipAnti.antitone h))) ?_ ?_
  · intro y hy
    obtain ⟨n,i⟩ := exists_nat_one_div_lt (dist_pos.mpr (show y ≠ x from fun e => b (e ▸ hy)))
    exact ⟨n,not_le.mpr i⟩
  · intro n
    obtain ⟨y,i,j⟩ := proposition_7_2_22.mp a _ (recipPos n)
    exact ⟨y,j,fun m => m (ball_subset_closedBall i)⟩
abbrev EscapingClosedBalls := @p281_l17 -- 281:17-49 Complements of shrinking closed balls around a missing closure point cover the set but admit no finite subcover.

theorem p281_l53 : let A := Ioo (0:ℝ) 1;
    IsClosed (univ : Set A) ∧ definition_7_1_12 (univ : Set A) ∧
    ¬IsCompact (univ : Set A) ∧ ¬CompleteSpace A := by
  let A := Ioo (0:ℝ) 1
  let c : A := ⟨1/2,by norm_num [A]⟩
  refine ⟨isClosed_univ,⟨c,1,fun x _ => ?_⟩,
    fun h => example_7_4_8.2.2.2.1 (isCompact_iff_isCompact_univ.mpr h),fun h => ?_⟩
  · change dist (1/2:ℝ) x.val ≤ 1
    rw [Real.dist_eq,abs_le]; constructor <;> linarith [x.property.1,x.property.2]
  · have e := (completeSpace_coe_iff_isComplete.mp h).isClosed.closure_eq
    rw [closure_Ioo zero_ne_one] at e
    have : (0:ℝ) ∈ Ioo 0 1 := e ▸ left_mem_Icc.mpr zero_le_one
    exact lt_irrefl _ this.1
abbrev OpenSegmentAsWholeSpace := p281_l53 -- 281:50-53 Relative closedness and boundedness on the open unit segment do not give compactness.

theorem p282_l09 (S : Set X) : ¬IsClosed (Ioc (0:ℝ) 1) ∧
    IsClosed (Subtype.val ⁻¹' Ioc 0 1 : Set (Ioi (0:ℝ))) ∧ IsClosed (univ : Set S) ∧
    (IsCompact S ↔ IsCompact (univ : Set S)) := by
  refine ⟨fun h => p280_l12.2.2.2 (proposition_7_4_6 h),?_,isClosed_univ,
    isCompact_iff_isCompact_univ⟩
  rw [← example_7_2_21]; exact isClosed_closure
abbrev CompactnessIntrinsicClosednessRelative := @p282_l09 -- 282:9-15 Ambient space matters for closedness but not for compactness in the induced metric.

abbrev p282_l16 (S : Set X) := IsSeqCompact S
abbrev SequentialCompactness := @p282_l16 -- 282:16-19 Subsequences have limits belonging to the same set.

def p282_l55 {ι : Type*} (s : Set X) (U : ι → Set X) (r : ℝ) :=
  0 < r ∧ ∀ x ∈ s, ∃ i, ball x r ⊆ U i
abbrev NumberFor := @p282_l55
abbrev LebesgueNumber := @p282_l55 -- 282:55-56 A radius selected for a cover works uniformly across all centers of the covered set.

theorem lemma_7_4_10 {ι : Type*} (h : IsSeqCompact K) {U : ι → Set X} (c : Covered K U) :
    ∃ r, NumberFor K U r := lebesgue_number_lemma_of_metric h.isCompact c.1 c.2
abbrev LebesgueNumberForAmbientBalls := @lemma_7_4_10 -- 282:20-38 A single positive radius works for all centers in the set, using full ambient balls.

theorem p283_l12 {x y : X} {r : ℝ} (i : y ∈ ball x (r/2)) :
    ball y (r/2) ⊆ ball x r := by
  intro z j
  rw [mem_ball] at i j ⊢
  linarith [dist_triangle z y x]
abbrev HalfRadiusNesting := @p283_l12 -- 283:3-13 A half-radius shift leaves room for an entire half-radius ball.

theorem p282_l26 {ι : Type*} {U : ι → Set X} (c : Covered K U)
    (bad : ¬∃ r, NumberFor K U r) :
    ∃ u : ℕ → X, (∀ n, u n ∈ K ∧ ∀ i, ¬ball (u n) (recip n) ⊆ U i) ∧
      ∀ x ∈ K, ∃ r > 0, ∀ᶠ n in atTop, u n ∉ ball x r := by
  have failure (n : ℕ) : ∃ x ∈ K, ∀ i, ¬ball x (recip n) ⊆ U i := by
    by_contra! h
    exact bad ⟨recip n,recipPos n,h⟩
  choose u i k using failure
  refine ⟨u,fun n => ⟨i n,k n⟩,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (c.2 hx)
  obtain ⟨r,p,h⟩ := Metric.isOpen_iff.mp (c.1 j) x hj
  refine ⟨r/2,half_pos p,?_⟩
  filter_upwards [recipNull.eventually (gt_mem_nhds (half_pos p))] with n hn
  exact fun m => k n j ((ball_subset_ball hn.le).trans ((p283_l12 m).trans h))
abbrev FailedCoverRadiusSequence := @p282_l26 -- 282:25-34 Failure at every scale supplies centers that eventually avoid a neighborhood of each point of the covered set.

theorem theorem_7_4_11 : IsCompact K ↔ ∀ u : ℕ → X, (∀ n, u n ∈ K) →
    ∃ p ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (u ∘ φ) p :=
  ⟨fun h _ a => h.tendsto_subseq a,fun h => isCompact_iff_isSeqCompact.mpr fun ⦃u⦄ => h u⟩
abbrev MetricSequentialCompactness := @theorem_7_4_11 -- 282:52-284:13 Compactness is equivalent to the in-set limit subsequence condition.

theorem p283_l14 (h : ∀ n, u n ∈ K)
    (k : ∀ p ∈ K, ∃ r > 0, {i | u i ∈ ball p r}.Finite) : ¬IsCompact K := by
  intro c
  obtain ⟨p,i,φ,m,t⟩ := c.tendsto_subseq h
  obtain ⟨r,a,b⟩ := k p i
  have z : {i | u i ∈ ball p r}ᶜ ∈ (atTop : Filter ℕ) := by
    rw [← Nat.cofinite_eq_atTop]; exact b.compl_mem_cofinite
  obtain ⟨n,x,y⟩ := ((m.tendsto_atTop.eventually z).and (t.eventually (ball_mem_nhds p a))).exists
  exact x y
abbrev LocallyFiniteVisitsObstructCompactness := @p283_l14 -- 283:14-25 If some sequence visits a neighborhood of each point only finitely often the set is not compact.

theorem p283_l28 (c : IsCompact K) (h : ∀ n, u n ∈ K) :
    ∃ x ∈ K, ∀ r > 0, {n | u n ∈ ball x r}.Infinite := by
  simp only [Set.Infinite]
  by_contra! k
  exact p283_l14 h k c
abbrev RepeatedVisitsInCompactSet := @p283_l28 -- 283:27-34 A sequence in a compact set has an in-set point visited infinitely often at every positive scale.

theorem p283_l47 {δ : ℝ} (p : 0 < δ) (k : ∀ i j, i ≠ j → δ ≤ dist (u i) (u j))
    {φ : ℕ → ℕ} (m : StrictMono φ) : ¬CauchySeq (u ∘ φ) := by
  intro c
  obtain ⟨n,h⟩ := Metric.cauchySeq_iff.mp c δ p
  exact (h n le_rfl (n+1) (Nat.le_succ n)).not_ge (k _ _ (m (Nat.lt_succ_self n)).ne)
abbrev SeparatedSequenceObstruction := @p283_l47 -- 283:47-58 Uniformly separated sequences have no Cauchy subsequence.

theorem p284_l12 {ι : Type*} {U : ι → Set X} {r : ℝ} (n : NumberFor K U r)
    (bad : ∀ t : Finset ι, ¬K ⊆ ⋃ i ∈ t, U i) (s : Finset K) :
    ∃ x ∈ K, ∀ y ∈ s, r ≤ dist x y.val := by
  classical
  choose j h using fun y : K => n.2 y.val y.property
  obtain ⟨x,hx,m⟩ := not_subset.mp (bad (s.image j))
  exact ⟨x,hx,fun y hy => not_lt.mp fun k =>
    m (mem_iUnion₂.mpr ⟨j y,Finset.mem_image_of_mem _ hy,h y k⟩)⟩
abbrev NextSeparatedCenter := @p284_l12 -- 283:40-284:13 Without a finite subcover every finite list of centers can be enlarged by a point outside all their radius balls.

theorem example_7_4_12 (a b : ℝ) : IsSeqCompact (Icc a b) ∧ IsCompact (Icc a b) :=
  ⟨isCompact_Icc.isSeqCompact,isCompact_Icc⟩
abbrev ClosedSegmentCompactness := example_7_4_12 -- 284:14-19 Sequential and cover compactness of closed real intervals.

theorem proposition_7_4_13 (k : IsCompact K) (c : IsClosed S) (i : S ⊆ K) : IsCompact S :=
  k.of_isClosed_subset c i
abbrev ClosedInCompact := @proposition_7_4_13 -- 284:20-29 Closed subsets of compact sets are compact.

theorem theorem_7_4_14 {n} (K : Set (E n)) :
    IsCompact K ↔ IsClosed K ∧ definition_7_1_12 K := by
  rw [boundBridge]; exact Metric.isCompact_iff_isClosed_bounded
abbrev EuclideanHeineBorel := @theorem_7_4_14 -- 284:30-285:22 In finite-dimensional Euclidean space compactness is exactly closedness and boundedness.

theorem p284_l36 {K : Set ℝ} (h : CenterBound K) :
    ∃ a b, a < b ∧ K ⊆ Icc a b ∧ IsCompact (Icc a b) := by
  obtain ⟨r,p,u⟩ := (exercise_7_1_9_a K).mp h 0
  exact ⟨-r,r,by linarith,fun z hz => by
    simpa [Real.dist_eq,abs_le] using (dist_comm z 0).trans_le (u z hz),isCompact_Icc⟩
abbrev EnclosingCompactInterval := @p284_l36 -- 284:36-41 An order-bounded real set lies in a compact interval.

theorem p284_l43 {K : Set (ℝ × ℝ)} (h : CenterBound K) :
    (∃ r : ℝ, 0 < r ∧ K ⊆ Icc (-r) r ×ˢ Icc (-r) r) ∧
    ∀ a b c d : ℝ, IsCompact (Icc a b ×ˢ Icc c d) := by
  obtain ⟨r,p,u⟩ := (exercise_7_1_9_a K).mp h (0,0)
  refine ⟨⟨r,p,fun z hz => ?_⟩,fun _ _ _ _ => isCompact_Icc.prod isCompact_Icc⟩
  have m : max (dist (0:ℝ) z.1) (dist (0:ℝ) z.2) ≤ r := u z hz
  rw [dist_comm 0 z.1,dist_comm 0 z.2] at m
  simpa only [mem_prod,mem_Icc,max_le_iff,Real.dist_eq,sub_zero,abs_le] using m
abbrev CompactPlaneBoxes := @p284_l43 -- 284:42-285:22 A bounded plane set fits in a square and every closed rectangle is compact.

end Lebl.BasicAnalysis1.Chapter07
