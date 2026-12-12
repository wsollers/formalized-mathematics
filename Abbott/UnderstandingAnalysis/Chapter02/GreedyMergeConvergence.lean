import Abbott.UnderstandingAnalysis.Chapter02.GreedySeriesMerge

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem GreedyValueTendsto (f g : ℕ → ℝ) (r : ℝ)
    (hf : ∀ n,0≤f n) (hg : ∀ n,g n≤0)
    (hf0 : Tendsto f atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 0))
    (hfTop : Tendsto (NatSeriesPartial f) atTop atTop)
    (hgBot : Tendsto (NatSeriesPartial g) atTop atBot) :
    Tendsto (GreedyValue f g r) atTop (𝓝 r) := by
  obtain ⟨hp,hq⟩ := GreedyCountsCofinal f g r hfTop hgBot
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hft := Metric.tendsto_nhds.1 (hf0.comp hp) ε hε
  have hgt := Metric.tendsto_nhds.1 (hg0.comp hq) ε hε
  simp only [Real.dist_eq,sub_zero,Function.comp_def] at hft hgt
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hft.and hgt)
  obtain ⟨q,hqN,hqabove⟩ := GreedyCrossesAbove f g r hq N
  obtain ⟨p,hpq,hpbelow⟩ := GreedyCrossesBelow f g r hp q
  have hex : ∃ j,GreedyValue f g r (q+j)≤r := by
    exact ⟨p-q,by simpa only [Nat.add_sub_of_le hpq] using hpbelow⟩
  have hpos : Nat.find hex≠0 := by
    intro hzero
    have hh := Nat.find_spec hex
    rw [hzero,add_zero] at hh
    exact (not_le_of_gt hqabove) hh
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hbefore : r<GreedyValue f g r (q+j) :=
    lt_of_not_ge (Nat.find_min hex (by omega : j<Nat.find hex))
  have hafter := Nat.find_spec hex
  rw [hj] at hafter
  change GreedyValue f g r (q+(j+1))≤r at hafter
  have hstart : r-ε<GreedyValue f g r (q+j+1) ∧ GreedyValue f g r (q+j+1)<r+ε := by
    have hstep := GreedyValueStep f g r (q+j)
    rw [if_neg (not_le_of_gt hbefore)] at hstep
    have hterm := abs_lt.mp (hN (q+j) (by omega)).2
    have he : q+j+1=q+(j+1) := by omega
    rw [← he] at hafter
    constructor <;> linarith
  have hstay : ∀ n, q+j+1 ≤ n → r-ε < GreedyValue f g r n ∧ GreedyValue f g r n < r+ε := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact hstart
    | succ n hn ih =>
      have hstep := GreedyValueStep f g r n
      have hnN : N≤n := by omega
      by_cases hbranch : GreedyValue f g r n≤r
      · rw [if_pos hbranch] at hstep
        have hfbound := (abs_lt.mp (hN n hnN).1).2
        have hnonneg := hf (GreedyCounts f g r n).1
        constructor <;> linarith [ih.1]
      · rw [if_neg hbranch] at hstep
        have hgbound := (abs_lt.mp (hN n hnN).2).1
        have hnonpos := hg (GreedyCounts f g r n).2
        have hrlt := lt_of_not_ge hbranch
        constructor <;> linarith [ih.2]
  refine eventually_atTop.2 ⟨q+j+1,fun n hn => ?_⟩
  rw [Real.dist_eq,abs_lt]
  obtain ⟨hl,hu⟩ := hstay n hn
  constructor <;> linarith

theorem GreedyTagInjective (f g : ℕ → ℝ) (r : ℝ) : Function.Injective (GreedyTag f g r) := by
  have hne (m n : ℕ) (hmn : m<n) : GreedyTag f g r m≠GreedyTag f g r n := by
    intro h
    have hp := GreedyFirstMonotone f g r (show m+1≤n by omega)
    have hq := GreedySecondMonotone f g r (show m+1≤n by omega)
    dsimp at hp hq
    have hs := GreedyCountsStep f g r m
    by_cases hm : GreedyValue f g r m≤r
    · by_cases hn : GreedyValue f g r n≤r
      · simp only [GreedyTag,if_pos hm,if_pos hn,Sum.inl.injEq] at h
        rw [if_pos hm] at hs
        rw [hs] at hp
        simp only at hp
        omega
      · simp [GreedyTag,hm,hn] at h
    · by_cases hn : GreedyValue f g r n≤r
      · simp [GreedyTag,hm,hn] at h
      · simp only [GreedyTag,if_neg hm,if_neg hn,Sum.inr.injEq] at h
        rw [if_neg hm] at hs
        rw [hs] at hq
        simp only at hq
        omega
  intro m n h
  rcases lt_trichotomy m n with hmn|he|hnm
  · exact False.elim (hne m n hmn h)
  · exact he
  · exact False.elim (hne n m hnm h.symm)

theorem GreedyTagSurjective (f g : ℕ → ℝ) (r : ℝ)
    (hfTop : Tendsto (NatSeriesPartial f) atTop atTop)
    (hgBot : Tendsto (NatSeriesPartial g) atTop atBot) : Function.Surjective (GreedyTag f g r) := by
  obtain ⟨hp,hq⟩ := GreedyCountsCofinal f g r hfTop hgBot
  intro s
  cases s with
  | inl k =>
    obtain ⟨n,hn,hs⟩ := UnitCountHitsEveryStep (fun n => (GreedyCounts f g r n).1) rfl
      (fun n => (GreedyCountsIncrements f g r n).2.1) hp k
    have hbranch : GreedyValue f g r n≤r := by
      by_contra h
      have he := congrArg Prod.fst (GreedyCountsStep f g r n)
      rw [if_neg h] at he
      simp only at he
      omega
    exact ⟨n,by rw [GreedyTag,if_pos hbranch,hn]⟩
  | inr k =>
    obtain ⟨n,hn,hs⟩ := UnitCountHitsEveryStep (fun n => (GreedyCounts f g r n).2) rfl
      (fun n => (GreedyCountsIncrements f g r n).2.2.2) hq k
    have hbranch : ¬ GreedyValue f g r n≤r := by
      intro h
      have he := congrArg Prod.snd (GreedyCountsStep f g r n)
      rw [if_pos h] at he
      simp only at he
      omega
    exact ⟨n,by rw [GreedyTag,if_neg hbranch,hn]⟩

theorem GreedyMergeEquivalence (f g : ℕ → ℝ) (r : ℝ)
    (hf : ∀ n,0≤f n) (hg : ∀ n,g n≤0)
    (hf0 : Tendsto f atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 0))
    (hfTop : Tendsto (NatSeriesPartial f) atTop atTop)
    (hgBot : Tendsto (NatSeriesPartial g) atTop atBot) :
    ∃ e : ℕ ≃ (ℕ⊕ℕ),Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,Sum.elim f g (e k)) atTop (𝓝 r) := by
  let e : ℕ ≃ (ℕ⊕ℕ) := Equiv.ofBijective (GreedyTag f g r)
    ⟨GreedyTagInjective f g r,GreedyTagSurjective f g r hfTop hgBot⟩
  refine ⟨e,?_⟩
  simpa only [e,Equiv.ofBijective_apply,GreedyPartialSums] using GreedyValueTendsto f g r hf hg hf0 hg0 hfTop hgBot

end Abbott.UnderstandingAnalysis.Chapter02
