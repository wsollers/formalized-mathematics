import Abbott.UnderstandingAnalysis.Chapter03.Cantor
import Abbott.UnderstandingAnalysis.Chapter03.OpenClosed

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem definition_3_3_1 (K : Set ℝ) : IsCompact K ↔ IsSeqCompact K := isCompact_iff_isSeqCompact
abbrev SequentialCompactness := @definition_3_3_1

theorem example_3_3_2 (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc
abbrev CompactIntervals := @example_3_3_2

theorem definition_3_3_3 (K : Set ℝ) : Bornology.IsBounded K ↔ ∃ M > 0, ∀ x ∈ K, |x| < M := by
  rw [isBounded_iff_subset_ball 0]
  constructor
  · rintro ⟨r,h⟩
    refine ⟨max 1 r,lt_max_of_lt_left zero_lt_one,fun x hx => ?_⟩
    exact lt_of_lt_of_le (by simpa [mem_ball,Real.dist_eq] using h hx : |x| < r) (le_max_right _ _)
  · rintro ⟨r,_,h⟩
    exact ⟨r,fun x hx => by simpa [mem_ball,Real.dist_eq] using h x hx⟩
abbrev AbsoluteBound := @definition_3_3_3

theorem theorem_3_3_4 (K : Set ℝ) : IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K :=
  isCompact_iff_isClosed_bounded
abbrev CompactClosedBounded := @theorem_3_3_4

theorem theorem_P109L012 : IsCompact cantorSet := isCompact_cantorSet
abbrev CantorCompact := @theorem_P109L012

theorem theorem_3_3_5 (K : ℕ → Set ℝ) (hm : Antitone K) (hn : ∀ n, (K n).Nonempty)
    (hc : ∀ n, IsCompact (K n)) : (⋂ n, K n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => hm (Nat.le_succ n)) hn (hc 0) (fun n => (hc n).isClosed)
abbrev NestedCompactIntersection := @theorem_3_3_5

def OpenCoverOf {ι : Type} (K : Set ℝ) (U : ι → Set ℝ) :=
  (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i

def FiniteCoverOf {ι : Type} (K : Set ℝ) (U : ι → Set ℝ) :=
  ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i

theorem definition_3_3_6 {ι : Type} (K : Set ℝ) (U : ι → Set ℝ) :
    (OpenCoverOf K U ↔ (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i) ∧
    (FiniteCoverOf K U ↔ ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i) := ⟨Iff.rfl,Iff.rfl⟩
abbrev OpenCoverAndFiniteSubcover := @definition_3_3_6

theorem example_3_3_7 : let U := fun x : Ioo (0:ℝ) 1 => Ioo (x.val/2) 1
    OpenCoverOf (Ioo 0 1) U ∧ ¬ FiniteCoverOf (Ioo 0 1) U := by
  intro U
  refine ⟨⟨fun _ => isOpen_Ioo,fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,?_,hx.2⟩⟩,?_⟩
  · change x/2 < x
    linarith [hx.1]
  · rintro ⟨t,ht⟩
    have hn : t.Nonempty := by
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (ht (show (1/2:ℝ) ∈ Ioo 0 1 from by norm_num))
      exact ⟨i,hi⟩
    let m := t.min' hn
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht (show m.val/2 ∈ Ioo (0:ℝ) 1 from
      ⟨by linarith [m.property.1],by linarith [m.property.2]⟩))
    exact (not_lt_of_ge (div_le_div_of_nonneg_right
      (show m.val ≤ i.val from t.min'_le i hi) (by norm_num : (0:ℝ) ≤ 2))) hx.1
abbrev ShrinkingLeftEnds := @example_3_3_7

theorem theorem_3_3_8 (K : Set ℝ) : (IsSeqCompact K ↔ IsClosed K ∧ Bornology.IsBounded K) ∧
    (IsCompact K ↔ ∀ {ι : Type} (U : ι → Set ℝ), OpenCoverOf K U → FiniteCoverOf K U) := by
  refine ⟨(definition_3_3_1 K).symm.trans (theorem_3_3_4 K),?_⟩
  rw [isCompact_iff_finite_subcover]
  exact ⟨fun h _ U hu => h U hu.1 hu.2,fun h _ U ho hc => h U ⟨ho,hc⟩⟩
abbrev HeineBorelEquivalences := @theorem_3_3_8

theorem exercise_3_3_1 (K : Set ℝ) (hc : IsCompact K) (hn : K.Nonempty) :
    IsGreatest K (sSup K) ∧ IsLeast K (sInf K) :=
  ⟨⟨hc.sSup_mem hn,fun _ hx => le_csSup hc.bddAbove hx⟩,
    ⟨hc.sInf_mem hn,fun _ hx => csInf_le hc.bddBelow hx⟩⟩
abbrev CompactExtrema := @exercise_3_3_1

theorem exercise_3_3_2_c : IsSeqCompact cantorSet := isCompact_cantorSet.isSeqCompact
abbrev CompactCantorExample := @exercise_3_3_2_c

theorem exercise_3_3_3 (K : Set ℝ) (hc : IsClosed K) (hb : Bornology.IsBounded K) : IsCompact K :=
  (theorem_3_3_4 K).2 ⟨hc,hb⟩
abbrev ClosedBoundedCompact := @exercise_3_3_3

theorem exercise_3_3_4_a (K F : Set ℝ) (hk : IsCompact K) (hf : IsClosed F) :
    IsCompact (K ∩ F) ∧ IsClosed (K ∩ F) := ⟨hk.inter_right hf,hk.isClosed.inter hf⟩
abbrev CompactIntersectClosed := @exercise_3_3_4_a

theorem exercise_3_3_4_d (K F : Set ℝ) (hk : IsCompact K) : IsCompact (closure (K ∩ Fᶜ)) :=
  hk.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_left hk.isClosed)
abbrev CompactClosureDifference := @exercise_3_3_4_d

theorem exercise_3_3_5_a {ι : Type*} [Nonempty ι] (K : ι → Set ℝ) (h : ∀ i, IsCompact (K i)) :
    IsCompact (⋂ i, K i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h i).of_isClosed_subset (isClosed_iInter fun j => (h j).isClosed) (iInter_subset K i)
abbrev NonemptyCompactIntersection := @exercise_3_3_5_a

theorem exercise_3_3_7_a (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 2) :
    ∃ x ∈ preCantorSet n, ∃ y ∈ preCantorSet n, x+y=s := by
  induction n generalizing s with
  | zero =>
    have h : s/2 ∈ preCantorSet 0 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact ⟨_,h,_,h,by ring⟩
  | succ n ih =>
    rw [preCantorSet_succ]
    by_cases h : 3*s ≤ 2
    · obtain ⟨x,hx,y,hy,he⟩ := ih (3*s) ⟨by linarith [hs.1],h⟩
      exact ⟨_,Or.inl ⟨_,hx,rfl⟩,_,Or.inl ⟨_,hy,rfl⟩,by linarith⟩
    by_cases k : 3*s ≤ 4
    · obtain ⟨x,hx,y,hy,he⟩ := ih (3*s-2) ⟨by linarith,by linarith⟩
      exact ⟨_,Or.inl ⟨_,hx,rfl⟩,_,Or.inr ⟨_,hy,rfl⟩,by linarith⟩
    obtain ⟨x,hx,y,hy,he⟩ := ih (3*s-4) ⟨by linarith,by linarith [hs.2]⟩
    exact ⟨_,Or.inr ⟨_,hx,rfl⟩,_,Or.inr ⟨_,hy,rfl⟩,by linarith⟩
abbrev CantorStageSum := @exercise_3_3_7_a

theorem exercise_3_3_7_b : {s : ℝ | ∃ x ∈ cantorSet, ∃ y ∈ cantorSet, x+y=s} = Icc 0 2 := by
  ext s
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,b⟩ := cantorSet_subset_unitInterval hx
    obtain ⟨c,d⟩ := cantorSet_subset_unitInterval hy
    exact ⟨by linarith,by linarith⟩
  · intro hs
    let K := fun n => preCantorSet n ∩ (fun x => s-x) ⁻¹' preCantorSet n
    have hc (n) : IsCompact (K n) :=
      (isCompact_Icc.of_isClosed_subset (isClosed_preCantorSet n)
        preCantorSet_subset_unitInterval).inter_right
        ((isClosed_preCantorSet n).preimage (continuous_const.sub continuous_id))
    have hm : Antitone K := fun _ _ h _ hx =>
      ⟨preCantorSet_antitone h hx.1,preCantorSet_antitone h hx.2⟩
    have hn (n) : (K n).Nonempty := by
      obtain ⟨x,hx,y,hy,he⟩ := exercise_3_3_7_a n s hs
      exact ⟨x,hx,show s-x ∈ preCantorSet n from (show s-x=y by linarith).symm ▸ hy⟩
    obtain ⟨x,hx⟩ := theorem_3_3_5 K hm hn hc
    exact ⟨x,mem_iInter.mpr fun n => (mem_iInter.mp hx n).1,s-x,
      mem_iInter.mpr fun n => (mem_iInter.mp hx n).2,by ring⟩
abbrev CantorSumInterval := @exercise_3_3_7_b

end Abbott.UnderstandingAnalysis.Chapter03
