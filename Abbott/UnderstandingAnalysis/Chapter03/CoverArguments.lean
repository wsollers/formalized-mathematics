import Abbott.UnderstandingAnalysis.Chapter03.CompactExercises

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

variable {ι : Type} {U : ι → Set ℝ}

theorem CoverMonotone {A B : Set ℝ} (h : A ⊆ B) (hc : FiniteCoverOf B U) :
    FiniteCoverOf A U := by
  obtain ⟨t,ht⟩ := hc
  exact ⟨t,h.trans ht⟩

theorem CoverJoin {A B : Set ℝ} (ha : FiniteCoverOf A U) (hb : FiniteCoverOf B U) :
    FiniteCoverOf (A ∪ B) U := by
  classical
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  refine ⟨s ∪ t,?_⟩
  rintro x (hx|hx)
  · obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union_left _ hi,hu⟩
  · obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union_right _ hi,hu⟩

theorem CoverOne (i : ι) : FiniteCoverOf (U i) U :=
  ⟨{i},fun _ h => mem_iUnion₂.mpr ⟨i,by simp,h⟩⟩

theorem exercise_3_3_9_a (K : Set ℝ) (a b : ℝ) (hab : a ≤ b) (hs : K ⊆ Icc a b)
    (h : ¬ FiniteCoverOf K U) :
    ∃ l r : ℕ → ℝ, l 0 = a ∧ r 0 = b ∧ Monotone l ∧ Antitone r ∧
      (∀ n, l n ≤ r n ∧ ¬ FiniteCoverOf (K ∩ Icc (l n) (r n)) U) ∧
      Tendsto (fun n => r n - l n) atTop (𝓝 0) := by
  classical
  let D := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ ¬ FiniteCoverOf (K ∩ Icc p.1 p.2) U}
  have step (p : D) : ∃ q : D, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧
      q.val.2-q.val.1 = (p.val.2-p.val.1)/2 := by
    let x := p.val.1
    let y := p.val.2
    let m := (x+y)/2
    have hxy : x ≤ y := p.property.1
    have hl : x ≤ m := by unfold m; linarith
    have hr : m ≤ y := by unfold m; linarith
    by_cases hc : FiniteCoverOf (K ∩ Icc x m) U
    · have hn : ¬ FiniteCoverOf (K ∩ Icc m y) U := by
        intro hf
        apply p.property.2
        apply CoverMonotone _ (CoverJoin hc hf)
        rintro z ⟨hz,h1,h2⟩
        exact (le_total z m).elim (fun h => Or.inl ⟨hz,h1,h⟩) (fun h => Or.inr ⟨hz,h,h2⟩)
      exact ⟨⟨(m,y),hr,hn⟩,hl,le_rfl,by change y-m=(y-x)/2; unfold m; ring⟩
    exact ⟨⟨(x,m),hl,hc⟩,le_rfl,hr,by change m-x=(y-x)/2; unfold m; ring⟩
  choose f hf using step
  let p : D := ⟨(a,b),hab,by simpa only [inter_eq_self_of_subset_left hs] using h⟩
  let v : ℕ → D := fun n => f^[n] p
  have hv (n : ℕ) : v (n+1) = f (v n) := Function.iterate_succ_apply' f n p
  refine ⟨fun n => (v n).val.1,fun n => (v n).val.2,rfl,rfl,
    monotone_nat_of_le_succ (fun n => by rw [hv]; exact (hf _).1),
    antitone_nat_of_succ_le (fun n => by rw [hv]; exact (hf _).2.1),
    fun n => (v n).property,?_⟩
  have he (n : ℕ) : (v n).val.2 - (v n).val.1 = (b-a)*(1/2:ℝ)^n := by
    induction n with
    | zero => rw [pow_zero,mul_one]; rfl
    | succ n ih => rw [hv,(hf _).2.2,ih,pow_succ]; ring
  simp_rw [he]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (b-a)
abbrev BadIntervalBisection := @exercise_3_3_9_a

theorem exercise_3_3_9_b (K : Set ℝ) (hk : IsClosed K) (l r : ℕ → ℝ) (hl : Monotone l) (hr : Antitone r)
    (h : ∀ n, ¬ FiniteCoverOf (K ∩ Icc (l n) (r n)) U) :
    ∃ x ∈ K, ∀ n, x ∈ Icc (l n) (r n) := by
  let A := fun n => K ∩ Icc (l n) (r n)
  have hn (n) : (A n).Nonempty := by
    by_contra! he
    exact h n ⟨∅,by change A n ⊆ _; rw [he]; exact empty_subset _⟩
  obtain ⟨x,hx⟩ := theorem_3_3_5 A (fun _ _ h => inter_subset_inter_right _
    (Icc_subset_Icc (hl h) (hr h))) hn (fun _ => isCompact_Icc.inter_left hk)
  exact ⟨x,(mem_iInter.mp hx 0).1,fun n => (mem_iInter.mp hx n).2⟩
abbrev BadIntervalsCommonPoint := @exercise_3_3_9_b

theorem exercise_3_3_9_c (K : Set ℝ) (ho : OpenCoverOf K U) (l r : ℕ → ℝ) (x : ℝ) (hx : x ∈ K)
    (hm : ∀ n, x ∈ Icc (l n) (r n)) (ht : Tendsto (fun n => r n-l n) atTop (𝓝 0)) :
    ∃ n, FiniteCoverOf (K ∩ Icc (l n) (r n)) U := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ho.2 hx)
  obtain ⟨ε,hε,hs⟩ := (definition_3_2_1 _).mp (ho.1 i) x hi
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  rw [Real.ball_eq_Ioo] at hs
  refine ⟨n,CoverMonotone (fun y hy => hs ?_) (CoverOne i)⟩
  change r n-l n < ε at hn
  constructor <;> linarith [(hm n).1,(hm n).2,hy.2.1,hy.2.2]
abbrev ShrinkingIntervalsCovered := @exercise_3_3_9_c

def CoveredPrefixes (a b : ℝ) (U : ι → Set ℝ) :=
  {x ∈ Icc a b | FiniteCoverOf (Icc a x) U}

theorem exercise_3_3_10_a (a b : ℝ) (hab : a ≤ b) (h : OpenCoverOf (Icc a b) U) :
    (CoveredPrefixes a b U).Nonempty ∧ BddAbove (CoveredPrefixes a b U) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h.2 (left_mem_Icc.mpr hab))
  exact ⟨⟨a,⟨le_rfl,hab⟩,CoverMonotone (by simpa using hi : Icc a a ⊆ U i) (CoverOne i)⟩,
    b,fun _ hx => hx.1.2⟩
abbrev PrefixSupremumExists := @exercise_3_3_10_a

theorem exercise_3_3_10_b (a b : ℝ) (hab : a ≤ b) (h : OpenCoverOf (Icc a b) U) :
    sSup (CoveredPrefixes a b U) = b ∧ FiniteCoverOf (Icc a b) U := by
  let S := CoveredPrefixes a b U
  obtain ⟨hn,hb⟩ := exercise_3_3_10_a a b hab h
  have hs : sSup S ∈ closure S := csSup_mem_closure hn hb
  have hm : sSup S ∈ Icc a b := closure_minimal (fun _ hx => hx.1) isClosed_Icc hs
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h.2 hm)
  obtain ⟨ε,hε,hu⟩ := (definition_3_2_1 _).mp (h.1 i) _ hi
  rw [Real.ball_eq_Ioo] at hu
  obtain ⟨x,hx,hlt⟩ := exists_lt_of_lt_csSup hn (show sSup S-ε < sSup S by linarith)
  let y := min b (sSup S+ε/2)
  have hy : y ∈ S := by
    refine ⟨⟨le_min hab (by linarith [hm.1]),min_le_left _ _⟩,CoverMonotone ?_ (CoverJoin hx.2 (CoverOne i))⟩
    rintro z ⟨hz,hz'⟩
    rcases le_total z x with hzx|hzx
    · exact Or.inl ⟨hz,hzx⟩
    · exact Or.inr (hu ⟨hlt.trans_le hzx,by linarith [show y ≤ sSup S+ε/2 from min_le_right _ _]⟩)
  have he : y = b := by
    have hle : y ≤ sSup S := le_csSup hb hy
    exact min_eq_left (by rcases le_total b (sSup S+ε/2) with h|h; exact h
                          rw [show y = sSup S+ε/2 from min_eq_right h] at hle; linarith)
  rw [he] at hy
  exact ⟨le_antisymm hm.2 (le_csSup hb hy),hy.2⟩
abbrev PrefixSupremumReachesEnd := @exercise_3_3_10_b

theorem exercise_3_3_10_c (K : Set ℝ) (hc : IsClosed K) (hb : Bornology.IsBounded K) (h : OpenCoverOf K U) :
    FiniteCoverOf K U := (exercise_3_3_3 K hc hb).elim_finite_subcover U h.1 h.2
abbrev ClosedBoundedSubcover := @exercise_3_3_10_c

end Abbott.UnderstandingAnalysis.Chapter03
