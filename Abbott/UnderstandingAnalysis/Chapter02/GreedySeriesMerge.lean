import Abbott.UnderstandingAnalysis.Chapter02.ConditionalParts

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology
noncomputable section

def NatSeriesPartial (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n,f k

def GreedyCounts (f g : ℕ → ℝ) (r : ℝ) : ℕ → ℕ×ℕ
  | 0 => (0,0)
  | n+1 => let p := GreedyCounts f g r n
      if NatSeriesPartial f p.1+NatSeriesPartial g p.2≤r then (p.1+1,p.2) else (p.1,p.2+1)

def GreedyValue (f g : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  NatSeriesPartial f (GreedyCounts f g r n).1+NatSeriesPartial g (GreedyCounts f g r n).2

def GreedyTag (f g : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℕ⊕ℕ :=
  if GreedyValue f g r n≤r then Sum.inl (GreedyCounts f g r n).1 else Sum.inr (GreedyCounts f g r n).2

theorem GreedyCountsStep (f g : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    GreedyCounts f g r (n+1)=if GreedyValue f g r n≤r
      then ((GreedyCounts f g r n).1+1,(GreedyCounts f g r n).2)
      else ((GreedyCounts f g r n).1,(GreedyCounts f g r n).2+1) := rfl

theorem GreedyCountsTotal (f g : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    (GreedyCounts f g r n).1+(GreedyCounts f g r n).2=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GreedyCountsStep]; split_ifs <;> simp only <;> omega

theorem GreedyCountsIncrements (f g : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    (GreedyCounts f g r n).1≤(GreedyCounts f g r (n+1)).1 ∧
    (GreedyCounts f g r (n+1)).1≤(GreedyCounts f g r n).1+1 ∧
    (GreedyCounts f g r n).2≤(GreedyCounts f g r (n+1)).2 ∧
    (GreedyCounts f g r (n+1)).2≤(GreedyCounts f g r n).2+1 := by
  rw [GreedyCountsStep]
  split_ifs <;> simp

theorem GreedyFirstMonotone (f g : ℕ → ℝ) (r : ℝ) : Monotone (fun n => (GreedyCounts f g r n).1) :=
  monotone_nat_of_le_succ (fun n => (GreedyCountsIncrements f g r n).1)

theorem GreedySecondMonotone (f g : ℕ → ℝ) (r : ℝ) : Monotone (fun n => (GreedyCounts f g r n).2) :=
  monotone_nat_of_le_succ (fun n => (GreedyCountsIncrements f g r n).2.2.1)

theorem NatMonotoneNotCofinalConstant (p : ℕ → ℕ) (hp : Monotone p) (ht : ¬ Tendsto p atTop atTop) :
    ∃ P N,∀ n≥N,p n=P := by
  classical
  have hb : ∃ B,∀ n,p n≤B := by
    by_contra h
    push Not at h
    apply ht
    exact hp.tendsto_atTop_atTop (fun B => by obtain ⟨n,hn⟩ := h B; exact ⟨n,hn.le⟩)
  obtain ⟨B,hB⟩ := hb
  let P := Nat.findGreatest (fun k => ∃ n,p n=k) B
  have hP : ∃ n,p n=P := Nat.findGreatest_spec (P := fun k => ∃ n,p n=k) (hB 0) ⟨0,rfl⟩
  obtain ⟨N,hN⟩ := hP
  refine ⟨P,N,fun n hn => ?_⟩
  apply le_antisymm (Nat.le_findGreatest (hB n) ⟨n,rfl⟩)
  change P≤p n
  rw [← hN]
  exact hp hn

theorem GreedyCountsCofinal (f g : ℕ → ℝ) (r : ℝ)
    (hf : Tendsto (NatSeriesPartial f) atTop atTop) (hg : Tendsto (NatSeriesPartial g) atTop atBot) :
    Tendsto (fun n => (GreedyCounts f g r n).1) atTop atTop ∧
    Tendsto (fun n => (GreedyCounts f g r n).2) atTop atTop := by
  constructor
  · by_contra h
    obtain ⟨P,N,hP⟩ := NatMonotoneNotCofinalConstant _ (GreedyFirstMonotone f g r) h
    have hq : Tendsto (fun n => (GreedyCounts f g r n).2) atTop atTop := by
      apply (GreedySecondMonotone f g r).tendsto_atTop_atTop
      intro B
      refine ⟨max N (P+B),?_⟩
      have hh := GreedyCountsTotal f g r (max N (P+B))
      rw [hP _ (le_max_left _ _)] at hh
      omega
    have hv : Tendsto (GreedyValue f g r) atTop atBot := by
      have hh := tendsto_atBot_add_const_left atTop (NatSeriesPartial f P) (hg.comp hq)
      apply hh.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [GreedyValue,hP n hn,Function.comp_def]
    have hr : ∀ᶠ n in atTop,r<GreedyValue f g r n := by
      filter_upwards [eventually_ge_atTop N] with n hn
      by_contra hnr
      have hle : GreedyValue f g r n≤r := le_of_not_gt hnr
      have hs := GreedyCountsStep f g r n
      have he := congrArg Prod.fst hs
      rw [if_pos hle] at he
      simp only at he
      rw [hP n hn,hP (n+1) (by omega)] at he
      omega
    obtain ⟨n,hn,hn'⟩ := (hr.and (hv.eventually (eventually_lt_atBot r))).exists
    exact lt_asymm hn hn'
  · by_contra h
    obtain ⟨Q,N,hQ⟩ := NatMonotoneNotCofinalConstant _ (GreedySecondMonotone f g r) h
    have hp : Tendsto (fun n => (GreedyCounts f g r n).1) atTop atTop := by
      apply (GreedyFirstMonotone f g r).tendsto_atTop_atTop
      intro B
      refine ⟨max N (Q+B),?_⟩
      have hh := GreedyCountsTotal f g r (max N (Q+B))
      rw [hQ _ (le_max_left _ _)] at hh
      omega
    have hv : Tendsto (GreedyValue f g r) atTop atTop := by
      have hh := tendsto_atTop_add_const_right atTop (NatSeriesPartial g Q) (hf.comp hp)
      apply hh.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [GreedyValue,hQ n hn,Function.comp_def]
    have hr : ∀ᶠ n in atTop,GreedyValue f g r n≤r := by
      filter_upwards [eventually_ge_atTop N] with n hn
      by_contra hnr
      have hs := GreedyCountsStep f g r n
      have he := congrArg Prod.snd hs
      rw [if_neg hnr] at he
      simp only at he
      rw [hQ n hn,hQ (n+1) (by omega)] at he
      omega
    obtain ⟨n,hn,hn'⟩ := (hr.and (hv.eventually (eventually_gt_atTop r))).exists
    exact (not_lt_of_ge hn) hn'

theorem UnitCountHitsEveryStep (p : ℕ → ℕ) (h0 : p 0=0) (hstep : ∀ n,p (n+1)≤p n+1)
    (ht : Tendsto p atTop atTop) (k : ℕ) : ∃ n,p n=k ∧ p (n+1)=k+1 := by
  have hex : ∃ n,k<p n := (ht.eventually (eventually_gt_atTop k)).exists
  have hpos : Nat.find hex≠0 := by intro he; have hh := Nat.find_spec hex; rw [he,h0] at hh; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : p n≤k := le_of_not_gt (Nat.find_min hex (by omega : n<Nat.find hex))
  have hnext := Nat.find_spec hex
  rw [hn] at hnext
  change k<p (n+1) at hnext
  have hs := hstep n
  exact ⟨n,by omega,by omega⟩

theorem GreedyValueStep (f g : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    GreedyValue f g r (n+1)=GreedyValue f g r n+
      (if GreedyValue f g r n≤r then f (GreedyCounts f g r n).1 else g (GreedyCounts f g r n).2) := by
  by_cases h : GreedyValue f g r n≤r
  · rw [if_pos h,GreedyValue,GreedyCountsStep,if_pos h]
    simp only [GreedyValue,NatSeriesPartial,Finset.sum_range_succ]
    ring
  · rw [if_neg h,GreedyValue,GreedyCountsStep,if_neg h]
    simp only [GreedyValue,NatSeriesPartial,Finset.sum_range_succ]
    ring

theorem GreedyCrossesBelow (f g : ℕ → ℝ) (r : ℝ)
    (hp : Tendsto (fun n => (GreedyCounts f g r n).1) atTop atTop) (N : ℕ) :
    ∃ n≥N,GreedyValue f g r n≤r := by
  obtain ⟨n,hn,hs⟩ := UnitCountHitsEveryStep (fun n => (GreedyCounts f g r n).1) rfl
    (fun n => (GreedyCountsIncrements f g r n).2.1) hp ((GreedyCounts f g r N).1+1)
  have hN : N≤n := by
    by_contra h
    have hm := GreedyFirstMonotone f g r (le_of_not_ge h)
    dsimp at hn hs hm
    omega
  refine ⟨n,hN,?_⟩
  by_contra h
  have he := congrArg Prod.fst (GreedyCountsStep f g r n)
  rw [if_neg h] at he
  simp only at he
  omega

theorem GreedyCrossesAbove (f g : ℕ → ℝ) (r : ℝ)
    (hq : Tendsto (fun n => (GreedyCounts f g r n).2) atTop atTop) (N : ℕ) :
    ∃ n≥N,r<GreedyValue f g r n := by
  obtain ⟨n,hn,hs⟩ := UnitCountHitsEveryStep (fun n => (GreedyCounts f g r n).2) rfl
    (fun n => (GreedyCountsIncrements f g r n).2.2.2) hq ((GreedyCounts f g r N).2+1)
  have hN : N≤n := by
    by_contra h
    have hm := GreedySecondMonotone f g r (le_of_not_ge h)
    dsimp at hn hs hm
    omega
  refine ⟨n,hN,?_⟩
  by_contra h
  have he := congrArg Prod.snd (GreedyCountsStep f g r n)
  rw [if_pos (le_of_not_gt h)] at he
  simp only at he
  omega

theorem GreedyPartialSums (f g : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n,Sum.elim f g (GreedyTag f g r k))=GreedyValue f g r n := by
  induction n with
  | zero => simp [GreedyValue,GreedyCounts,NatSeriesPartial]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,GreedyValueStep]
    unfold GreedyTag
    split_ifs <;> rfl

end
end Abbott.UnderstandingAnalysis.Chapter02
