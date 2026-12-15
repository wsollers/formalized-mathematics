import Tao.Analysis1.Chapter08.Comparison
import Tao.Analysis1.Chapter06.Subsequences
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Sequences
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

-- 228:11-13 The real line and nonempty closed segments are connected.
theorem p228_l11 (a b : ℝ) (h : a ≤ b) :
    IsConnected (univ : Set ℝ) ∧ IsConnected (Icc a b) :=
  ⟨isConnected_univ,isConnected_Icc h⟩
abbrev ConnectedRealDomains := p228_l11

-- 229:4-6 Real subsets strictly outnumber real points.
theorem p229_l04 : Chapter08.StrictlySmaller ℝ (Set ℝ) :=
  Chapter08.PowerSetStrictGrowth ℝ
abbrev ManyRealSubsets := p229_l04

-- 229:9-11 Include both extended endpoints.
abbrev definition_9_1_1_cc := @Set.Icc EReal _
abbrev ExtendedClosedInterval := definition_9_1_1_cc

-- 229:12-13 Include only the lower endpoint.
abbrev definition_9_1_1_co := @Set.Ico EReal _
abbrev ExtendedRightOpen := definition_9_1_1_co

-- 229:12-14 Include only the upper endpoint.
abbrev definition_9_1_1_oc := @Set.Ioc EReal _
abbrev ExtendedLeftOpen := definition_9_1_1_oc

-- 229:15-17 Exclude both extended endpoints.
abbrev definition_9_1_1_oo := @Set.Ioo EReal _
abbrev ExtendedOpenInterval := definition_9_1_1_oo

-- 229:26-28 With real endpoints each interval has just the embedded real members.
theorem examples_9_1_3_finite (a b : ℝ) :
    ExtendedClosedInterval a b = Real.toEReal '' Icc a b ∧
    ExtendedRightOpen a b = Real.toEReal '' Ico a b ∧
    ExtendedLeftOpen a b = Real.toEReal '' Ioc a b ∧
    ExtendedOpenInterval a b = Real.toEReal '' Ioo a b := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext x <;> cases x <;>
    simp [ExtendedClosedInterval,ExtendedRightOpen,ExtendedLeftOpen,ExtendedOpenInterval,
      definition_9_1_1_cc,definition_9_1_1_co,definition_9_1_1_oc,definition_9_1_1_oo,
      mem_image]
abbrev RealIntervalImages := examples_9_1_3_finite

-- 229:28-34 The four rays and the two lines differ by their endpoint tests.
theorem examples_9_1_3_rays :
    Ioo (0:EReal) ⊤ = Real.toEReal '' Ioi 0 ∧
    Ico (0:EReal) ⊤ = Real.toEReal '' Ici 0 ∧
    Ioo (⊥:EReal) 0 = Real.toEReal '' Iio 0 ∧
    Ioc (⊥:EReal) 0 = Real.toEReal '' Iic 0 ∧
    Ioo (⊥:EReal) ⊤ = range Real.toEReal ∧ Icc (⊥:EReal) ⊤ = univ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ext x <;> cases x <;>
    simp [mem_image,mem_range]
abbrev ExtendedRayImages := examples_9_1_3_rays

-- 229:34-37 Count the infinite endpoints, allowing zero, one or two.
def examples_9_1_3_class (a b : EReal) : ℕ := by
  classical
  exact (if FinitePoint a then 0 else 1) + (if FinitePoint b then 0 else 1)
abbrev InfiniteEndpointCount := examples_9_1_3_class

-- 229:37-39 The sample pair, two axes and full lines realize all three counts.
theorem examples_9_1_3_counts :
    InfiniteEndpointCount (2:ℝ) (3:ℝ) = 0 ∧ InfiniteEndpointCount 0 ⊤ = 1 ∧
    InfiniteEndpointCount ⊥ 0 = 1 ∧ InfiniteEndpointCount ⊥ ⊤ = 2 := by
  simp [InfiniteEndpointCount,examples_9_1_3_class,FinitePoint,Chapter06.definition_6_2_1_finite]
abbrev IntervalCountExamples := examples_9_1_3_counts

-- 230:4-5 Reversed endpoints give four empty sets.
theorem example_9_1_4_reverse (a b : EReal) (h : b < a) :
    Icc a b = ∅ ∧ Ico a b = ∅ ∧ Ioc a b = ∅ ∧ Ioo a b = ∅ :=
  ⟨Icc_eq_empty_of_lt h,Ico_eq_empty_of_le h.le,Ioc_eq_empty_of_le h.le,Ioo_eq_empty_of_le h.le⟩
abbrev ReversedIntervals := example_9_1_4_reverse

-- 230:5-8 Coincident endpoints give only one nonempty interval.
theorem example_9_1_4_equal (a : EReal) :
    Icc a a = {a} ∧ Ico a a = ∅ ∧ Ioc a a = ∅ ∧ Ioo a a = ∅ := by simp
abbrev CoincidentIntervals := example_9_1_4_equal

abbrev Nset := range ((↑) : ℕ → ℝ)
abbrev Zset := range ((↑) : ℤ → ℝ)
abbrev Qset := range ((↑) : ℚ → ℝ)

-- 230:9-17 The union misses an intermediate point; the intersection selects rational points.
theorem p230_l14 :
    ¬IsPreconnected (Ioo (1:ℝ) 2 ∪ Icc 3 4) ∧
    (∀ x : ℝ, x ∈ Icc (-1:ℝ) 1 ∩ Qset ↔ -1 ≤ x ∧ x ≤ 1 ∧ ∃ q : ℚ, (q:ℝ) = x) ∧
    (range (fun n : ℕ => Icc (n:ℝ) n ∩ Qset)).Infinite := by
  refine ⟨fun h => ?_,fun x => and_assoc,Set.infinite_range_of_injective ?_⟩
  · have p := (isPreconnected_iff_ordConnected.mp h).out
      (show (1.5:ℝ) ∈ Ioo 1 2 ∪ Icc 3 4 by norm_num)
      (show (3:ℝ) ∈ Ioo 1 2 ∪ Icc 3 4 by norm_num)
      (show (2:ℝ) ∈ Icc 1.5 3 by norm_num)
    norm_num at p
  · intro i j E
    have p : (i:ℝ) ∈ Icc (j:ℝ) j ∩ Qset := by
      dsimp only at E
      rw [← E]
      exact ⟨⟨le_rfl,le_rfl⟩,i,by simp⟩
    exact_mod_cast p.1.2.antisymm p.1.1
abbrev MixedSetExamples := p230_l14

-- 230:20-22 One hit suffices, including at the edge of the tolerance.
def definition_9_1_5 (X : Set ℝ) (x e : ℝ) := 0 < e ∧ ∃ y ∈ X, |x-y| ≤ e
abbrev NearSet := definition_9_1_5

-- 230:26-29 The tenth-unit boundary is missing, while half-unit witnesses exist.
theorem example_9_1_7 :
    NearSet (Ioo 0 1) 1.1 0.5 ∧ ¬NearSet (Ioo 0 1) 1.1 0.1 ∧
    NearSet {1,2,3} 1.1 0.5 ∧ NearSet {1,2,3} 1 0.5 := by
  refine ⟨⟨by norm_num,0.9,by norm_num,by norm_num⟩,?_,
    ⟨by norm_num,1,by simp,by norm_num⟩,⟨by norm_num,1,by simp,by norm_num⟩⟩
  rintro ⟨_,y,hy,h⟩
  linarith [hy.2,(abs_le.mp h).2]
abbrev NearSetExamples := example_9_1_7

-- 230:30-32 All positive tolerances have witnesses.
def definition_9_1_8 (X : Set ℝ) (x : ℝ) := ∀ e, 0 < e → NearSet X x e
abbrev AdherentTo := definition_9_1_8

-- 230:38-40 Halving the radius identifies adherence with topological closure.
theorem definition_9_1_10_iff (X : Set ℝ) (x : ℝ) :
    AdherentTo X x ↔ x ∈ closure X := by
  rw [Metric.mem_closure_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h e he
    obtain ⟨y,hy,p⟩ := (h (e/2) (half_pos he)).2
    exact ⟨y,hy,p.trans_lt (half_lt_self he)⟩
  · intro h e he
    obtain ⟨y,hy,p⟩ := h e he
    exact ⟨he,y,hy,p.le⟩
abbrev AdherenceBridge := definition_9_1_10_iff

-- 230:38-40 Use closure on the real line, not its compactification.
abbrev definition_9_1_10 := @closure ℝ _
abbrev RealClosure := definition_9_1_10

-- 230:33-37 An omitted endpoint adheres, unlike two; the midpoint belongs.
theorem example_9_1_9 :
    AdherentTo (Ioo 0 1) 1 ∧ AdherentTo (Ioo 0 1) 0.5 ∧
    ¬ NearSet (Ioo 0 1) 2 0.5 ∧ ¬AdherentTo (Ioo 0 1) 2 := by
  simp only [AdherenceBridge,closure_Ioo zero_ne_one]
  refine ⟨by norm_num,by norm_num,?_,by norm_num⟩
  rintro ⟨_,y,hy,h⟩
  linarith [hy.2,(abs_le.mp h).2]
abbrev UnitIntervalAdherence := example_9_1_9

-- 231:4-7 Closure is extensive, preserves binary unions, subpreserves intersections and is monotone.
theorem lemma_9_1_11 (X Y : Set ℝ) :
    X ⊆ closure X ∧ closure (X ∪ Y) = closure X ∪ closure Y ∧
    closure (X ∩ Y) ⊆ closure X ∩ closure Y ∧ (X ⊆ Y → closure X ⊆ closure Y) :=
  ⟨subset_closure,closure_union,subset_inter (closure_mono inter_subset_left)
    (closure_mono inter_subset_right),closure_mono⟩
abbrev RealClosureRules := lemma_9_1_11

-- 231:9-16 Close all finite ends of each nondegenerate interval.
theorem lemma_9_1_12 (a b : ℝ) (h : a < b) :
    closure (Ioo a b) = Icc a b ∧ closure (Ico a b) = Icc a b ∧
    closure (Ioc a b) = Icc a b ∧ closure (Icc a b) = Icc a b ∧
    closure (Ioi a) = Ici a ∧ closure (Ici a) = Ici a ∧
    closure (Iio a) = Iic a ∧ closure (Iic a) = Iic a ∧ closure (univ : Set ℝ) = univ :=
  ⟨closure_Ioo h.ne,closure_Ico h.ne,closure_Ioc h.ne,isClosed_Icc.closure_eq,
    closure_Ioi a,isClosed_Ici.closure_eq,closure_Iio a,isClosed_Iic.closure_eq,closure_univ⟩
abbrev RealIntervalClosures := lemma_9_1_12

-- 231:17-20 Each endpoint is approachable inside.
theorem p231_l17 (a b : ℝ) (h : a < b) :
    AdherentTo (Ioo a b) a ∧ AdherentTo (Ioo a b) b := by
  simp [AdherenceBridge,closure_Ioo h.ne,h.le]
abbrev EndpointHits := p231_l17

-- 231:21-26 Exterior points miss even the radius reaching the nearer endpoint.
theorem p231_l21 (a b x : ℝ) :
    (b < x → ¬NearSet (Ioo a b) x (x-b)) ∧ (x < a → ¬NearSet (Ioo a b) x (a-x)) := by
  constructor <;> rintro _ ⟨_,y,hy,k⟩ <;> linarith [hy.1,hy.2,(abs_le.mp k).1,(abs_le.mp k).2]
abbrev ExteriorMisses := p231_l21

-- 234:4-5 Use rational density on the left half of a neighborhood.
theorem exercise_9_1_3_hint (x : ℝ) : AdherentTo Qset x := by
  intro e he
  obtain ⟨q,l,u⟩ := Chapter05.DenseRationals (x-e) x (by linarith)
  exact ⟨he,q,mem_range_self q,abs_le.mpr ⟨by linarith,by linarith⟩⟩
abbrev RationalHits := exercise_9_1_3_hint

theorem natClosed : IsClosed Nset := by
  have E : Nset = Zset ∩ Ici 0 := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨⟨n,by simp⟩,by simp⟩
    · rintro ⟨⟨z,rfl⟩,h⟩
      have p : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z from h)
      exact ⟨z.toNat,by exact_mod_cast Int.toNat_of_nonneg p⟩
  rw [E]
  exact Real.isClosed_range_intCast.inter isClosed_Ici

-- 231:27-30 Compute the five basic closures.
theorem lemma_9_1_13 :
    closure Nset = Nset ∧ closure Zset = Zset ∧ closure Qset = univ ∧
    closure (univ : Set ℝ) = univ ∧ closure (∅ : Set ℝ) = ∅ :=
  ⟨natClosed.closure_eq,Real.isClosed_range_intCast.closure_eq,
    eq_univ_of_forall fun x => (AdherenceBridge _ _).mp (RationalHits x),closure_univ,closure_empty⟩
abbrev NumberSetClosures := lemma_9_1_13

-- 234:8-9 Simultaneously select a witness for each reciprocal budget, starting at zero.
theorem exercise_9_1_5_hint (X : Set ℝ) (x : ℝ) (h : AdherentTo X x) :
    ∃ a : Stream, ∀ i, a i ∈ X ∧ |x-a i| ≤ unitFrac i :=
  Classical.axiomOfChoice fun i => (h _ (fracPos i)).2
abbrev ChooseApproximations := exercise_9_1_5_hint

-- 231:33-37 Adherence is the existence of a convergent sequence in the set.
theorem lemma_9_1_14 (X : Set ℝ) (x : ℝ) :
    AdherentTo X x ↔ ∃ a : Stream, (∀ i, a i ∈ X) ∧ Approaches a x := by
  constructor
  · intro h
    obtain ⟨a,h⟩ := ChooseApproximations _ _ h
    refine ⟨a,fun i => (h i).1,(WeakLimitCriterion _ _).mpr ?_⟩
    intro e he
    obtain ⟨N,b⟩ := (WeakLimitCriterion _ _).mp UnitFractionLimit e he
    refine ⟨N,fun i hi => ?_⟩
    rw [abs_sub_comm]
    exact (h i).2.trans (by simpa [abs_of_pos (fracPos i)] using b i hi)
  · rintro ⟨a,m,t⟩ e he
    obtain ⟨N,b⟩ := (WeakLimitCriterion _ _).mp t e he
    exact ⟨he,a N,m N,by rw [abs_sub_comm]; exact b N le_rfl⟩
abbrev AdherentSequence := lemma_9_1_14

-- 232:4-5 Closed sets equal their closures.
abbrev definition_9_1_15 := @IsClosed ℝ _
abbrev ClosedRealSet := definition_9_1_15

-- 232:4-5 Equivalently every adherent point belongs.
theorem definition_9_1_15_iff (X : Set ℝ) :
    ClosedRealSet X ↔ closure X = X ∧ ∀ x, AdherentTo X x → x ∈ X := by
  exact ⟨fun h => ⟨h.closure_eq,fun x h' => h.closure_eq ▸ (AdherenceBridge _ _).mp h'⟩,
    fun h => isClosed_of_closure_subset h.1.subset⟩
abbrev ClosedAdherence := definition_9_1_15_iff

-- 232:6-9 Exactly the intervals containing all finite ends are closed.
theorem examples_9_1_16_intervals (a b : ℝ) (h : a < b) :
    IsClosed (Icc a b) ∧ IsClosed (Ici a) ∧ IsClosed (Iic a) ∧ IsClosed (univ : Set ℝ) ∧
    ¬IsClosed (Ioo a b) ∧ ¬IsClosed (Ioc a b) ∧ ¬IsClosed (Ico a b) ∧
    ¬IsClosed (Ioi a) ∧ ¬IsClosed (Iio a) := by
  refine ⟨isClosed_Icc,isClosed_Ici,isClosed_Iic,isClosed_univ,?_,?_,?_,?_,?_⟩
  · exact fun c => (lt_irrefl a) (((ClosedAdherence _).mp c).2 a (EndpointHits _ _ h).1).1
  · intro c
    have k : a ∈ closure (Ioc a b) := by
      rw [closure_Ioc h.ne]
      exact ⟨le_rfl,h.le⟩
    rw [c.closure_eq] at k
    exact (lt_irrefl _) k.1
  · intro c
    have k : b ∈ closure (Ico a b) := by
      rw [closure_Ico h.ne]
      exact ⟨h.le,le_rfl⟩
    rw [c.closure_eq] at k
    exact (lt_irrefl _) k.2
  · intro c
    have k : a ∈ closure (Ioi a) := by
      rw [closure_Ioi]
      exact le_refl a
    rw [c.closure_eq] at k
    exact (lt_irrefl a) k
  · intro c
    have k : a ∈ closure (Iio a) := by
      rw [closure_Iio]
      exact le_refl a
    rw [c.closure_eq] at k
    exact (lt_irrefl a) k
abbrev ClosedIntervalExamples := examples_9_1_16_intervals

-- 232:8-9 The rational subset misses irrational closure points.
theorem examples_9_1_16_numbers :
    IsClosed Nset ∧ IsClosed Zset ∧ IsClosed (∅ : Set ℝ) ∧ ¬IsClosed Qset := by
  refine ⟨natClosed,Real.isClosed_range_intCast,isClosed_empty,fun h => ?_⟩
  exact irrational_sqrt_two ((ClosedAdherence _ |>.mp h).2 _ (RationalHits _))
abbrev ClosedNumberExamples := examples_9_1_16_numbers

-- 232:11-17 The sequential closedness criterion in both directions.
theorem corollary_9_1_17 (X : Set ℝ) :
    IsClosed X ↔ ∀ (a : Stream) (x : ℝ), (∀ i, a i ∈ X) → Approaches a x → x ∈ X := by
  constructor
  · exact fun h a x m t => h.mem_of_tendsto t (Eventually.of_forall m)
  · intro h
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨a,m,t⟩ := (AdherentSequence _ _).mp ((AdherenceBridge _ _).mpr hx)
    exact h a x m t
abbrev ClosedSequenceTest := corollary_9_1_17

-- 233:44-45 Sandwiching between a set and its closure preserves closure.
theorem exercise_9_1_1 (X Y : Set ℝ) (h : X ⊆ Y) (k : Y ⊆ closure X) :
    closure Y = closure X :=
  Subset.antisymm (closure_minimal k isClosed_closure) (closure_mono h)
abbrev ClosureSandwich := exercise_9_1_1

-- 233:46-46 Apply the four closure laws.
abbrev exercise_9_1_2 := RealClosureRules
abbrev ClosureRulesProof := exercise_9_1_2

-- 234:4-5 Apply the five closure computations.
abbrev exercise_9_1_3 := NumberSetClosures
abbrev NumberClosuresProof := exercise_9_1_3

-- 234:6-7 Two disjoint open rays acquire a common endpoint.
theorem exercise_9_1_4 :
    ∃ X Y : Set ℝ, closure (X ∩ Y) ≠ closure X ∩ closure Y := by
  refine ⟨Iio 0,Ioi 0,fun h => ?_⟩
  have k : Iio (0:ℝ) ∩ Ioi 0 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x m => (show x < 0 from m.1).not_gt (show 0 < x from m.2)
  have p : (0:ℝ) ∈ closure (Iio 0) ∩ closure (Ioi 0) := by simp [closure_Iio,closure_Ioi]
  rw [← h,k,closure_empty] at p
  exact p
abbrev ClosureIntersectionStrict := exercise_9_1_4

-- 234:8-9 Use the reciprocal selection equivalence.
abbrev exercise_9_1_5 := AdherentSequence
abbrev AdherentSequenceProof := exercise_9_1_5

-- 234:10-13 Closure is a fixed point and the least closed superset.
theorem exercise_9_1_6 (X : Set ℝ) :
    closure (closure X) = closure X ∧ IsLeast {Y | X ⊆ Y ∧ IsClosed Y} (closure X) :=
  ⟨closure_closure,⟨subset_closure,isClosed_closure⟩,fun _ m => closure_minimal m.1 m.2⟩
abbrev LeastClosedSuperset := exercise_9_1_6

-- 234:14-15 A finite nonempty union of closed sets is closed.
theorem exercise_9_1_7 (n : ℕ) (_ : 1 ≤ n) (X : Fin n → Set ℝ) (h : ∀ i, IsClosed (X i)) :
    IsClosed (⋃ i, X i) := isClosed_iUnion_of_finite h
abbrev FiniteClosedUnion := exercise_9_1_7

-- 234:16-19 An arbitrary intersection of closed sets is closed.
theorem exercise_9_1_8 {ι : Type*} (X : ι → Set ℝ) (h : ∀ i, IsClosed (X i)) :
    IsClosed (⋂ i, X i) := isClosed_iInter h
abbrev ArbitraryClosedIntersection := @exercise_9_1_8

end Tao.Analysis1.Chapter09
