import Abbott.UnderstandingAnalysis.Chapter03.SequenceSets
import Abbott.UnderstandingAnalysis.Chapter03.PerfectSets

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

noncomputable def OddBranch (n : ℕ) : ℝ := -1 + 2/(2*(n:ℝ)+1)
noncomputable def EvenBranch (n : ℕ) : ℝ := 1 + 2/(2*(n:ℝ)+2)
def AlternatingPoints := range OddBranch ∪ range EvenBranch
def RationalInterval := RationalPoints ∩ Ioo 0 1

theorem BranchReindex : AlternatingPoints =
    range (fun n : ℕ => (-1:ℝ)^(n+1)+2/((n:ℝ)+1)) := by
  have ho (n : ℕ) : (-1:ℝ)^(2*n+1)+2/(((2*n:ℕ):ℝ)+1) = OddBranch n := by
    rw [pow_succ,pow_mul]; norm_num [OddBranch]
  have he (n : ℕ) : (-1:ℝ)^(2*n+1+1)+2/(((2*n+1:ℕ):ℝ)+1) = EvenBranch n := by
    rw [pow_succ,pow_succ,pow_mul]; norm_num [EvenBranch]; ring
  ext x
  constructor
  · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact ⟨_,ho n⟩
    · exact ⟨_,he n⟩
  · rintro ⟨n,rfl⟩
    rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
    · rw [hk,← two_mul]; exact Or.inl ⟨_,(ho k).symm⟩
    · rw [hk]; exact Or.inr ⟨_,(he k).symm⟩

theorem IntervalDerived (a b : ℝ) (hab : a < b) :
    derivedSet (RationalPoints ∩ Ioo a b) = Icc a b := by
  have h : closure (RationalPoints ∩ Ioo a b) = Icc a b := by
    apply Subset.antisymm (closure_minimal (inter_subset_right.trans Ioo_subset_Icc_self) isClosed_Icc)
    rw [← closure_Ioo hab.ne]
    apply closure_minimal _ isClosed_closure
    exact fun x hx => isOpen_Ioo.closure_inter ⟨Rat.denseRange_cast x,hx⟩
  rw [← derivedSet_closure,h,← closure_Ioo hab.ne]
  exact (perfect_iff_eq_derivedSet.mp isOpen_Ioo.perfect_closure).symm

theorem OddRangeLimit : derivedSet (range OddBranch) = {-1} := by
  apply ConvergentRangeDerived
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
    unfold OddBranch
    simpa [Function.comp_def,div_eq_mul_inv] using (ht.const_mul 2).const_add (-1)
  · intro n
    exact ne_of_gt (lt_add_of_pos_right _ (by positivity : (0:ℝ)<2/(2*(n:ℝ)+1)))

theorem EvenRangeLimit : derivedSet (range EvenBranch) = {1} := by
  apply ConvergentRangeDerived
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n+1 by omega) tendsto_id)
    unfold EvenBranch
    simpa [Function.comp_def,div_eq_mul_inv,add_assoc,one_add_one_eq_two] using (ht.const_mul 2).const_add 1
  · intro n
    exact ne_of_gt (lt_add_of_pos_right _ (by positivity : (0:ℝ)<2/(2*(n:ℝ)+2)))

theorem exercise_3_2_2_a : derivedSet AlternatingPoints = ({-1,1} : Set ℝ) ∧
    derivedSet RationalInterval = Icc 0 1 :=
  ⟨by rw [AlternatingPoints,derivedSet_union,OddRangeLimit,EvenRangeLimit,singleton_union],
    IntervalDerived _ _ zero_lt_one⟩
abbrev BothLimitPointSets := @exercise_3_2_2_a

theorem exercise_3_2_2_c : AlternatingPoints \ derivedSet AlternatingPoints = AlternatingPoints \ {1} ∧
    (AlternatingPoints \ {1}).Nonempty ∧ RationalInterval \ derivedSet RationalInterval = ∅ := by
  rw [exercise_3_2_2_a.1,exercise_3_2_2_a.2]
  have h : (-1:ℝ) ∉ AlternatingPoints := by
    rintro (⟨n,hn⟩|⟨n,hn⟩)
    · unfold OddBranch at hn; linarith [show (0:ℝ)<2/(2*(n:ℝ)+1) by positivity]
    · unfold EvenBranch at hn; linarith [show (0:ℝ)<2/(2*(n:ℝ)+2) by positivity]
  refine ⟨by ext; simp; grind,⟨EvenBranch 0,Or.inr (mem_range_self _),by norm_num [EvenBranch]⟩,
    sdiff_eq_empty.mpr (inter_subset_right.trans Ioo_subset_Icc_self)⟩
abbrev BothIsolationAnswers := @exercise_3_2_2_c

theorem exercise_3_2_2_b : (¬ IsOpen AlternatingPoints ∧ ¬ IsClosed AlternatingPoints) ∧
    (¬ IsOpen RationalInterval ∧ ¬ IsClosed RationalInterval) := by
  obtain ⟨x,hx⟩ := exercise_3_2_2_c.2.1
  rw [← exercise_3_2_2_c.1] at hx
  refine ⟨⟨fun h => hx.2 (h.preperfect _ hx.1),?_⟩,⟨?_,?_⟩⟩
  · intro h
    have hm := (definition_3_2_7 _).mp h (show (-1:ℝ) ∈ derivedSet AlternatingPoints by
      rw [exercise_3_2_2_a.1]; simp)
    rcases hm with ⟨n,hn⟩|⟨n,hn⟩
    · unfold OddBranch at hn; linarith [show (0:ℝ)<2/(2*(n:ℝ)+1) by positivity]
    · unfold EvenBranch at hn; linarith [show (0:ℝ)<2/(2*(n:ℝ)+2) by positivity]
  · intro h
    obtain ⟨y,hy,hi⟩ := dense_irrational.inter_open_nonempty _ h
      ⟨1/2,⟨1/2,by norm_num⟩,by norm_num⟩
    exact hi hy.1
  · intro h
    have hm := (definition_3_2_7 _).mp h (show (0:ℝ) ∈ derivedSet RationalInterval by
      rw [exercise_3_2_2_a.2]; norm_num)
    exact lt_irrefl _ hm.2.1
abbrev NeitherOpenNorClosed := @exercise_3_2_2_b

theorem exercise_3_2_2_d : closure AlternatingPoints = AlternatingPoints ∪ {-1,1} ∧
    closure RationalInterval = Icc 0 1 := by
  rw [definition_3_2_11,definition_3_2_11,exercise_3_2_2_a.1,exercise_3_2_2_a.2]
  exact ⟨rfl,union_eq_self_of_subset_left (inter_subset_right.trans Ioo_subset_Icc_self)⟩
abbrev BothClosures := @exercise_3_2_2_d

theorem exercise_3_2_10_ii : RationalInterval.Countable ∧ RationalInterval.Infinite ∧ RationalInterval ⊆ Icc 0 1 ∧
    RationalInterval \ derivedSet RationalInterval = ∅ := by
  refine ⟨(countable_range _).mono inter_subset_left,fun hf => exercise_3_2_2_b.2.2 hf.isClosed,
    inter_subset_right.trans Ioo_subset_Icc_self,exercise_3_2_2_c.2.2⟩
abbrev CountablyInfiniteWithoutIsolates := @exercise_3_2_10_ii

theorem exercise_3_3_2_b : ¬ IsCompact (RationalPoints ∩ Icc 0 1) := by
  intro h
  obtain ⟨x,hx,hi⟩ := dense_irrational.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr (show (0:ℝ)<1 by norm_num))
  have hm : x ∈ closure RationalInterval := exercise_3_2_2_d.2.symm ▸ Ioo_subset_Icc_self hx
  exact hi ((closure_minimal (inter_subset_inter_right _ Ioo_subset_Icc_self) h.isClosed hm).1)
abbrev RationalClosedIntervalNotCompact := @exercise_3_3_2_b

theorem exercise_3_5_9_a : ¬ Dense (RationalPoints ∩ Icc 0 5) ∧ ¬ IsNowhereDense (RationalPoints ∩ Icc 0 5) := by
  constructor
  · intro h
    have := closure_minimal inter_subset_right isClosed_Icc (h 6)
    norm_num at this
  · intro h
    have hs : Ioo (0:ℝ) 5 ⊆ closure (RationalPoints ∩ Icc 0 5) := by
      intro x hx
      exact closure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)
        (isOpen_Ioo.closure_inter ⟨Rat.denseRange_cast x,hx⟩)
    have hm := interior_maximal hs isOpen_Ioo (show (1:ℝ) ∈ Ioo 0 5 by norm_num)
    rw [show interior _ = ∅ from h] at hm
    exact hm
abbrev RestrictedRationalsIntermediate := @exercise_3_5_9_a

end Abbott.UnderstandingAnalysis.Chapter03
