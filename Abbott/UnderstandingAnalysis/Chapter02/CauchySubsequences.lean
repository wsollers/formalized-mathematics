import Abbott.UnderstandingAnalysis.Chapter02.CauchySequences
import Abbott.UnderstandingAnalysis.Chapter02.PeakTerms
import Abbott.UnderstandingAnalysis.Chapter02.MonotoneConsequences

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def BolzanoWeierstrassPrinciple : Prop :=
  ∀ a : ℕ+ → ℝ, BoundedSequence a → ∃ L, SubsequentialLimit a L

def CauchyConvergencePrinciple : Prop :=
  ∀ a : ℕ+ → ℝ, CauchySeq a → ∃ L, Tendsto a atTop (𝓝 L)

theorem exercise_2_6_7_a (hBW : BolzanoWeierstrassPrinciple) : MonotoneConvergencePrinciple := by
  intro a hm hb
  obtain ⟨L,hL⟩ := hBW a hb
  exact ⟨L,exercise_2_5_2_d a hm L hL⟩
abbrev BolzanoWeierstrassImpliesMonotoneConvergence := exercise_2_6_7_a

def FrequentInterval (a : ℕ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ᶠ n in atTop, a n ∈ Set.Icc p.1 p.2

noncomputable def FrequentHalf (a : ℕ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if FrequentInterval a (p.1,(p.1+p.2)/2)
    then (p.1,(p.1+p.2)/2) else ((p.1+p.2)/2,p.2)

theorem FrequentHalfProperties (a : ℕ → ℝ) (p : ℝ × ℝ)
    (hp : FrequentInterval a p) (hab : p.1 ≤ p.2) :
    FrequentInterval a (FrequentHalf a p) ∧
    p.1 ≤ (FrequentHalf a p).1 ∧ (FrequentHalf a p).1 ≤ (FrequentHalf a p).2 ∧
    (FrequentHalf a p).2 ≤ p.2 ∧
    (FrequentHalf a p).2-(FrequentHalf a p).1=(p.2-p.1)/2 := by
  classical
  unfold FrequentHalf
  split <;> rename_i h
  · exact ⟨h,le_rfl,by linarith,by linarith,by ring⟩
  · have hf : FrequentInterval a ((p.1+p.2)/2,p.2) := by
      have hh := hp.and_eventually (not_frequently.1 h)
      apply hh.mono
      intro n hn
      rcases hn with ⟨⟨hlo,hhi⟩,hn⟩
      refine ⟨?_,hhi⟩
      by_contra! hbad
      exact hn ⟨hlo,hbad.le⟩
    exact ⟨hf,by linarith,by linarith,le_rfl,by ring⟩

noncomputable def FrequentIntervals (a : ℕ → ℝ) (M : ℝ) (n : ℕ) : ℝ × ℝ :=
  (FrequentHalf a)^[n] (-M,M)

theorem FrequentIntervalsProperties (a : ℕ → ℝ) (M : ℝ) (hM : 0 < M)
    (hb : ∀ n, |a n| ≤ M) (n : ℕ) :
    FrequentInterval a (FrequentIntervals a M n) ∧
    (FrequentIntervals a M n).1 ≤ (FrequentIntervals a M n).2 ∧
    (FrequentIntervals a M n).2-(FrequentIntervals a M n).1=2*M*(1/2:ℝ)^n := by
  induction n with
  | zero =>
    refine ⟨Eventually.frequently (Eventually.of_forall (fun n => abs_le.mp (hb n))),?_,?_⟩
    · change -M≤M; linarith
    · change M-(-M)=2*M*(1/2:ℝ)^0; ring
  | succ n ih =>
    have hs : FrequentIntervals a M (n+1)=FrequentHalf a (FrequentIntervals a M n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hs]
    have hh := FrequentHalfProperties a _ ih.1 ih.2.1
    refine ⟨hh.1,hh.2.2.1,?_⟩
    rw [hh.2.2.2.2,ih.2.2,pow_succ]
    ring

theorem FrequentIntervalsNested (a : ℕ → ℝ) (M : ℝ) (hM : 0 < M)
    (hb : ∀ n, |a n| ≤ M) {i j : ℕ} (hij : i ≤ j) :
    Set.Icc (FrequentIntervals a M j).1 (FrequentIntervals a M j).2 ⊆
      Set.Icc (FrequentIntervals a M i).1 (FrequentIntervals a M i).2 := by
  have hlo : Monotone (fun n => (FrequentIntervals a M n).1) := by
    apply monotone_nat_of_le_succ
    intro n
    have hp := FrequentIntervalsProperties a M hM hb n
    have hh := (FrequentHalfProperties a _ hp.1 hp.2.1).2.1
    simpa only [FrequentIntervals,Function.iterate_succ_apply'] using hh
  have hhi : Antitone (fun n => (FrequentIntervals a M n).2) := by
    apply antitone_nat_of_succ_le
    intro n
    have hp := FrequentIntervalsProperties a M hM hb n
    have hh := (FrequentHalfProperties a _ hp.1 hp.2.1).2.2.2.1
    simpa only [FrequentIntervals,Function.iterate_succ_apply'] using hh
  intro x hx
  exact ⟨(hlo hij).trans hx.1,hx.2.trans (hhi hij)⟩

theorem BoundedSequenceHasCauchySubsequence (a : ℕ+ → ℝ) (hb : BoundedSequence a)
    (hgeo : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0)) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ CauchySeq (a ∘ φ) := by
  classical
  obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 a).1 hb
  let u : ℕ → ℝ := a ∘ OrderIso.pnatIsoNat.symm
  let p := FrequentIntervals u M
  have hp (k : ℕ) := FrequentIntervalsProperties u M hM (fun n => hbound _) k
  have hchoose (k N : ℕ) : ∃ n > N, u n ∈ Set.Icc (p k).1 (p k).2 := by
    obtain ⟨n,hn,hm⟩ := frequently_atTop.1 (hp k).1 (N+1)
    exact ⟨n,by omega,hm⟩
  choose next hnext hmem using hchoose
  let φ : ℕ → ℕ := fun n => Nat.recOn n (next 0 0) (fun k prev => next (k+1) prev)
  have hs (n : ℕ) : φ (n+1)=next (n+1) (φ n) := rfl
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun n => hnext (n+1) (φ n))
  have hφmem (n : ℕ) : u (φ n) ∈ Set.Icc (p n).1 (p n).2 := by
    cases n with
    | zero => exact hmem 0 0
    | succ n => exact hmem (n+1) (φ n)
  have hc : CauchySeq (u ∘ φ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hw : Tendsto (fun n => 2*M*(1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hgeo
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hw ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    have hm' := FrequentIntervalsNested u M hM (fun n => hbound _) hm (hφmem m)
    have hn' := FrequentIntervalsNested u M hM (fun n => hbound _) hn (hφmem n)
    have hh := hN N le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
    rw [← (hp N).2.2] at hh
    change |u (φ m)-u (φ n)|<ε
    rw [abs_lt]
    constructor <;> linarith [hm'.1,hm'.2,hn'.1,hn'.2]
  refine ⟨LiftSubsequenceIndex φ,LiftSubsequenceStrictMono φ hφ,?_⟩
  exact hc.comp_tendsto OrderIso.pnatIsoNat.tendsto_atTop

theorem exercise_2_6_7_b (hCC : CauchyConvergencePrinciple)
    (hgeo : Tendsto (fun n : ℕ+ => (1/2:ℝ)^(n:ℕ)) atTop (𝓝 0)) :
    BolzanoWeierstrassPrinciple := by
  intro a hb
  obtain ⟨φ,hφ,hc⟩ := BoundedSequenceHasCauchySubsequence a hb ((PositiveCountTendstoIffNat _ _).1 hgeo)
  obtain ⟨L,hL⟩ := hCC _ hc
  exact ⟨L,φ,hφ,hL⟩
abbrev CauchyCriterionAndGeometricDecayImplyBolzanoWeierstrass := exercise_2_6_7_b

theorem exercise_2_6_7_c : Archimedean ℚ ∧ ∃ S : Set ℚ,
    S.Nonempty ∧ BddAbove S ∧ ¬ ∃ L, IsLUB S L :=
  ⟨inferInstance,Chapter01.theorem_P029L058⟩
abbrev ArchimedeanRationalsAreNotComplete := exercise_2_6_7_c

end Abbott.UnderstandingAnalysis.Chapter02
