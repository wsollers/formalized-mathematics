import Lebl.BasicAnalysis1.Chapter07.Compact
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Filter Bornology
open scoped Topology
variable {X : Type*} [MetricSpace X] {K : Set X}

def wide (n : ℤ) := Ioo (n : ℝ) (n+2)
def narrow (n : ℤ) := Ioo ((n:ℝ)/2) ((n+2)/2)

theorem p282_l39 : Covered (Icc (-10) 10) wide ∧ NumberFor (Icc (-10) 10) wide (1/2) ∧
    Covered (Icc (-10) 10) narrow ∧
    IsGreatest {r | NumberFor (Icc (-10) 10) narrow r} (1/4) := by
  have w (x : ℝ) : ∃ n, ball x (1/2) ⊆ wide n := by
    have a := Int.floor_le x
    have b := Int.lt_floor_add_one x
    by_cases h : x < ⌊x⌋ + (1/2:ℝ)
    · refine ⟨⌊x⌋-1,fun y hy => ?_⟩
      rw [(example_7_2_2 ..).1] at hy
      simp only [wide,mem_Ioo,Int.cast_sub,Int.cast_one]
      constructor <;> linarith [hy.1,hy.2]
    · refine ⟨⌊x⌋,fun y hy => ?_⟩
      rw [(example_7_2_2 ..).1] at hy
      constructor <;> linarith [hy.1,hy.2]
  have v (x : ℝ) : ∃ n, ball x (1/4) ⊆ narrow n := by
    obtain ⟨n,k⟩ := w (2*x)
    refine ⟨n,fun y i => ?_⟩
    rw [(example_7_2_2 ..).1] at k i
    have l := k (show 2*y ∈ Ioo (2*x-1/2) (2*x+1/2) by constructor <;> linarith [i.1,i.2])
    constructor <;> linarith [l.1,l.2]
  refine ⟨⟨fun _ => isOpen_Ioo,fun x _ => by
      obtain ⟨n,h⟩ := w x; exact mem_iUnion.mpr ⟨n,h (mem_ball_self (by norm_num))⟩⟩,
    ⟨by norm_num,fun x _ => w x⟩,⟨fun _ => isOpen_Ioo,fun x _ => by
      obtain ⟨n,h⟩ := v x; exact mem_iUnion.mpr ⟨n,h (mem_ball_self (by norm_num))⟩⟩,
    ⟨by norm_num,fun x _ => v x⟩,fun r h => ?_⟩
  by_contra! k
  obtain ⟨n,i⟩ := h.2 (1/4) (by norm_num)
  have a := (i (show (0:ℝ) ∈ ball (1/4) r by norm_num [mem_ball,Real.dist_eq]; linarith)).1
  have b := (i (show (1/2:ℝ) ∈ ball (1/4) r by norm_num [mem_ball,Real.dist_eq]; linarith)).2
  have j : n < 0 := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
  have l : -1 < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
  omega
abbrev GridCoverRadii := p282_l39 -- 282:39-49 Integer and half-integer covers have radii one half and one quarter; the latter is sharp.

theorem exercise_7_4_1 (h : K.Finite) : IsCompact K := h.isCompact
abbrev FiniteIsCompact := @exercise_7_4_1 -- 285:39-39 Every finite set is compact.

theorem exercise_7_4_2_a : ¬IsCompact (range recip) := by
  apply badCoverNotCompact (U := fun n => Ioi (recip n))
  refine risingCover (fun _ => isOpen_Ioi)
    (fun _ _ h => Ioi_subset_Ioi (recipAnti.antitone h)) ?_ ?_
  · rintro _ ⟨n,rfl⟩; exact ⟨n+1,recipAnti (Nat.lt_succ_self _)⟩
  · exact fun n => ⟨recip n,mem_range_self _,fun h => lt_irrefl _ (mem_Ioi.mp h)⟩
abbrev ReciprocalOpenCover := exercise_7_4_2_a -- 285:40-41 The increasing ray cover of the reciprocal range has no finite subcover.

theorem exercise_7_4_2_b : IsCompact (range recip ∪ {0}) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U o h
  obtain ⟨i,k⟩ := mem_iUnion.mp (h (Or.inr rfl))
  obtain ⟨N,t⟩ := proposition_7_3_11.mp recipNull _ ⟨o i,k⟩
  choose j l using fun n => mem_iUnion.mp (h (Or.inl (mem_range_self n)))
  refine ⟨insert i ((Finset.range N).image j),?_⟩
  rintro _ (⟨n,rfl⟩|rfl)
  · rcases lt_or_ge n N with a|a
    · exact mem_iUnion₂.mpr ⟨j n,Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr a)),l n⟩
    · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self ..,t n a⟩
  · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self ..,k⟩
abbrev CoverTheLimitAndPrefix := exercise_7_4_2_b -- 285:42-42 Cover zero and the whole tail at once, then select members for the finite prefix.

theorem exercise_7_4_3_a (d : DiscreteDistances X) : CompleteSpace X := by
  apply definition_7_4_3.mpr
  intro u h
  obtain ⟨N,k⟩ := Metric.cauchySeq_iff.mp h 1 zero_lt_one
  refine ⟨u N,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n i
  exact of_not_not fun ne => (k N le_rfl n i).ne (d _ _ ne)
abbrev CompleteDiscreteMetric := @exercise_7_4_3_a -- 285:43-44 At tolerance one a discrete Cauchy tail is constant.

theorem exercise_7_4_3_b (d : DiscreteDistances X) : CompactSpace X ↔ Finite X := by
  letI := discreteTop d
  rw [← isCompact_univ_iff,isCompact_iff_finite,finite_univ_iff]
abbrev CompactDiscreteSpace := @exercise_7_4_3_b -- 285:45-45 A discrete metric space is compact exactly in the finite case.

theorem example_7_4_15 [Infinite X] (d : DiscreteDistances X) (K : Set X) :
    CompleteSpace X ∧ (IsClosed K ∧ definition_7_1_12 K) ∧ (IsCompact K ↔ K.Finite) ∧
    ∀ {ι : Type*} (U : ι → Set X), Covered K U → NumberFor K U (1/2) := by
  letI := discreteTop d
  refine ⟨exercise_7_4_3_a d,⟨isClosed_discrete _,
    boundBridge.mpr ((boundBridge.mp (p261_l24_corrected d)).subset (subset_univ _))⟩,
    isCompact_iff_finite,fun {_} U c => ⟨by norm_num,fun x hx => ?_⟩⟩
  obtain ⟨i,h⟩ := mem_iUnion.mp (c.2 hx)
  exact ⟨i,(ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    (by rw [discreteUnit d]; exact singleton_subset_iff.mpr h)⟩
abbrev InfiniteDiscreteSpaceProperties := @example_7_4_15 -- 285:23-31 Completeness, closedness, boundedness, finite compact sets and a common cover radius.

theorem exercise_7_4_4_a {ι : Type*} [Finite ι] {s : ι → Set X} (h : ∀ i, IsCompact (s i)) :
    IsCompact (⋃ i, s i) := isCompact_iUnion h
abbrev CompactFiniteUnion := @exercise_7_4_4_a -- 285:46-47 A finite union preserves compactness.

theorem exercise_7_4_4_b : (∀ x : ℝ, IsCompact {x}) ∧ ¬IsCompact (⋃ x : ℝ, {x}) :=
  ⟨fun _ => isCompact_singleton,by rw [show (⋃ x : ℝ, {x}) = (univ : Set ℝ) by ext; simp]; exact example_7_4_8.2.2.1⟩
abbrev NoncompactUnionOfSingletons := exercise_7_4_4_b -- 285:48-48 The union of all real singletons is not compact.

theorem exercise_7_4_5 {n} {K : Set (E n)} (c : IsClosed K) (h : definition_7_1_12 K) :
    IsCompact K := (theorem_7_4_14 K).mpr ⟨c,h⟩
abbrev AllFiniteDimensions := @exercise_7_4_5 -- 285:49-50 The Euclidean converse in arbitrary finite dimension.

theorem exercise_7_4_6 (h : IsCompact K) : CompleteSpace K :=
  completeSpace_coe_iff_isComplete.mpr h.isComplete
abbrev CompactSubspaceComplete := @exercise_7_4_6 -- 286:3-4 Compact subsets are complete regardless of ambient completeness.
abbrev exercise_7_4_7 := proposition_7_4_5
abbrev ContinuousMapCompleteness := exercise_7_4_7 -- 286:5-7 Uniform completeness on a closed interval.

theorem exercise_7_4_9 : ∃ d : ℝ → ℝ → ℝ, definition_7_1_1 d ∧ CompactBy d univ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_real.trans
    (Cardinal.mk_Icc_real (show (0:ℝ) < 1 by norm_num)).symm)
  refine ⟨_,pull (laws Slab) e.injective,?_⟩
  intro ι U o c
  have a (i) : IsOpen (e.symm ⁻¹' U i) := by
    apply Metric.isOpen_iff.mpr; intro x hx
    obtain ⟨r,p,k⟩ := o i (e.symm x) hx
    exact ⟨r,p,fun y hy => k (e.symm y) (by simpa [mem_ball] using hy)⟩
  have b : (univ : Set Slab) ⊆ ⋃ i, e.symm ⁻¹' U i :=
    fun x _ => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (c (mem_univ (e.symm x)))
      exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨t,h⟩ := isCompact_univ.elim_finite_subcover _ a b
  refine ⟨t,fun x _ => ?_⟩
  obtain ⟨i,j,k⟩ := mem_iUnion₂.mp (h (mem_univ (e x)))
  exact mem_iUnion₂.mpr ⟨i,j,by simpa using k⟩
abbrev CompactMetricOnTheRealCarrier := exercise_7_4_9 -- 286:16-16 Transport the unit segment metric through an equivalence of underlying sets.

theorem exercise_7_4_10 (s : ℕ → Set X) (k : ∀ i, IsCompact (s i))
    (h : ∀ i, (s i).Nonempty) (m : ∀ i, s (i+1) ⊆ s i) : (⋂ i, s i).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s m h (k 0)
    (fun i => (k i).isClosed)
abbrev NestedCompactIntersection := @exercise_7_4_10 -- 286:17-19 Nested nonempty compact sets intersect even without ambient completeness.

abbrev p286_l32 := @TotallyBounded
abbrev FiniteNetsAtEveryScale := @p286_l32 -- 286:29-33 The metric form of total boundedness requires finite nets at every positive radius.

theorem exercise_7_4_12 [CompleteSpace X] : IsCompact K ↔ IsClosed K ∧
    ∀ ε > 0, ∃ t : Set X, t.Finite ∧ K ⊆ ⋃ y ∈ t, ball y ε := by
  rw [← Metric.totallyBounded_iff]
  exact ⟨fun h => ⟨h.isClosed,h.totallyBounded⟩,fun ⟨c,t⟩ => t.isCompact_of_isClosed c⟩
abbrev CompleteHeineBorelReplacement := @exercise_7_4_12 -- 286:29-33 In a complete space use closedness and finite nets at every scale.

def positiveIntegers := range fun n : ℕ => (n:ℝ)+1
def thinCover (n : ℕ) := Ioo ((n:ℝ)+1-recip n) ((n:ℝ)+1+recip n)

theorem exercise_7_4_13 : Covered positiveIntegers thinCover ∧
    (¬∃ δ, NumberFor positiveIntegers thinCover δ) ∧ ¬IsSeqCompact positiveIntegers := by
  have c : Covered positiveIntegers thinCover := by
    refine ⟨fun _ => isOpen_Ioo,?_⟩
    rintro _ ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨n,by constructor <;> linarith [recipPos n]⟩
  have k : ¬∃ δ, NumberFor positiveIntegers thinCover δ := by
    rintro ⟨δ,p,h⟩
    obtain ⟨n,q⟩ := exists_nat_one_div_lt p
    obtain ⟨m,b⟩ := h _ (mem_range_self n)
    have a := b (mem_ball_self p)
    have t : recip m ≤ 1 := (p280_l12.1 m).2
    have i : (n:ℝ) < m+1 := by linarith [a.2]
    have j : (m:ℝ) < n+1 := by linarith [a.1]
    have : n = m := by
      have : n < m+1 := by exact_mod_cast i
      have : m < n+1 := by exact_mod_cast j
      omega
    subst m
    rw [(example_7_2_2 ..).1] at b
    change recip n < δ at q
    exact (lt_irrefl _ (b (show (n:ℝ)+1+recip n ∈ Ioo (n+1-δ) (n+1+δ)
      by constructor <;> linarith [recipPos n])).2)
  exact ⟨c,k,fun h => k (lemma_7_4_10 h c)⟩
abbrev NoLebesgueNumberOnIntegers := exercise_7_4_13 -- 286:34-35 Shrinking intervals at positive integers have no uniform ambient radius.

theorem p282_l50 : ¬IsSeqCompact positiveIntegers := exercise_7_4_13.2.2
abbrev CountingSetNotSequentiallyCompact := p282_l50 -- 282:50-51 Failure of the uniform radius test rules out sequential compactness.

theorem exercise_7_4_14 {n} {u : ℕ → E n} (h : definition_7_1_12 (range u)) :
    ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (u ∘ φ) p := by
  obtain ⟨p,_,k⟩ := tendsto_subseq_of_bounded (boundBridge.mp h) (fun i => mem_range_self i)
  exact ⟨p,k⟩
abbrev EuclideanBolzanoWeierstrass := @exercise_7_4_14 -- 286:36-38 Every bounded Euclidean sequence has a convergent subsequence.

theorem exercise_7_4_15 (X : Type*) [MetricSpace X] :
    definition_7_1_1 (fun s t : {a : Body X // IsCompact a.val} => haus s.val t.val) := by
  refine ⟨fun s t => (exercise_7_1_8_a s.val t.val s.val).1,fun s t => ⟨fun h => ?_,?_⟩,
    fun s t => (exercise_7_1_8_a s.val t.val s.val).2.2.1,
    fun s t u => (exercise_7_1_8_a s.val t.val u.val).2.2.2⟩
  · have e := (hausdorffDist_zero_iff_closure_eq_closure
      (hausdorffEDist_ne_top_of_nonempty_of_bounded s.val.property.1 t.val.property.1
        s.property.isBounded t.property.isBounded)).mp ((p262_l32 _ _).2.symm.trans h)
    rw [s.property.isClosed.closure_eq,t.property.isClosed.closure_eq] at e
    exact Subtype.ext (Subtype.ext e)
  · rintro rfl; exact (exercise_7_1_8_a s.val s.val s.val).2.1
abbrev HausdorffMetricOnCompacts := exercise_7_4_15 -- 286:39-42 Closedness of compact sets supplies separation for Hausdorff distance.

abbrev exercise_7_4_16 := @proposition_7_4_6
abbrev ProveClosedSubspaceComplete := @exercise_7_4_16 -- 286:43-45 Closed subsets inherit completeness.

theorem exercise_7_4_17 (h : ¬CompleteSpace X) :
    ∃ S : Set X, IsClosed S ∧ definition_7_1_12 S ∧ ¬IsCompact S := by
  rw [definition_7_4_3] at h
  push Not at h
  obtain ⟨u,c,k⟩ := h
  letI : Nonempty X := ⟨u 0⟩
  refine ⟨closure (range u),isClosed_closure,boundBridge.mpr c.isBounded_range.closure,fun i => ?_⟩
  obtain ⟨p,_,l⟩ := i.isSeqCompact.exists_tendsto (fun n => subset_closure (mem_range_self n)) c
  exact k p l
abbrev IncompleteSpaceCounterexample := @exercise_7_4_17 -- 286:46-47 Closure of a nonconvergent Cauchy range is closed bounded and noncompact.

theorem exercise_7_4_18 : IsCompact K ↔ IsCompact (univ : Set K) :=
  isCompact_iff_isCompact_univ
abbrev SubspaceCompactness := @exercise_7_4_18 -- 286:48-49 Compactness is intrinsic to the subspace.

def p287_l03 (K : Set X) := IsCompact (closure K)
abbrev RelativelyCompact := @p287_l03 -- 287:3-4 Relative compactness means that the ambient closure is compact.

theorem exercise_7_4_20 : IsCompact (closure K) ↔ ∀ u : ℕ → X, (∀ i, u i ∈ K) →
    ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (u ∘ φ) x := by
  constructor
  · intro h u i
    obtain ⟨x,_,k⟩ := h.tendsto_subseq fun n => subset_closure (i n)
    exact ⟨x,k⟩
  · intro h
    apply theorem_7_4_11.mpr
    intro u i
    choose v a b using fun n => Metric.mem_closure_iff.mp (i n) _ (recipPos n)
    obtain ⟨x,φ,m,k⟩ := h v a
    have d : SeqLim (fun j => dist (u (φ j)) (v (φ j))) 0 :=
      squeeze_zero (fun _ => dist_nonneg) (fun j => (b (φ j)).le)
        (recipNull.comp m.tendsto_atTop)
    exact ⟨x,exercise_7_3_1 (fun j => a (φ j)) k,φ,m,(tendsto_iff_of_dist d).mpr k⟩
abbrev RelativeCompactnessBySequences := @exercise_7_4_20 -- 287:3-7 Compact closure means every sequence has a subsequence converging in the ambient space.

end Lebl.BasicAnalysis1.Chapter07
