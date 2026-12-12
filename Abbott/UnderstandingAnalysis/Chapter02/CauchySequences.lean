import Abbott.UnderstandingAnalysis.Chapter02.Subsequences
import Mathlib.Topology.MetricSpace.Cauchy

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem definition_2_6_1 (a : ℕ+ → ℝ) : CauchySeq a ↔
    ∀ ε > 0, ∃ N : ℕ+, ∀ m ≥ N, ∀ n ≥ N, |a m-a n| < ε := by
  simpa only [Real.dist_eq] using (Metric.cauchySeq_iff (u := a))
abbrev CauchySequenceEpsilonDefinition := definition_2_6_1

theorem theorem_2_6_2 (a : ℕ+ → ℝ) (L : ℝ) (h : Tendsto a atTop (𝓝 L)) :
    CauchySeq a := by
  rw [definition_2_6_1]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 a L).1 h (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  calc
    |a m-a n| = |(a m-L)+(L-a n)| := by congr 1; ring
    _ ≤ |a m-L|+|L-a n| := abs_add_le _ _
    _ = |a m-L|+|a n-L| := by rw [abs_sub_comm L]
    _ < ε := by linarith [hN m hm,hN n hn]
abbrev EveryConvergentSequenceIsCauchy := theorem_2_6_2

theorem lemma_2_6_3 (a : ℕ+ → ℝ) (h : CauchySeq a) : BoundedSequence a := by
  have hb := (h.comp_tendsto OrderIso.pnatIsoNat.symm.tendsto_atTop).isBounded_range
  have he : Set.range (a ∘ OrderIso.pnatIsoNat.symm) = Set.range a := by
    ext y
    constructor
    · rintro ⟨n,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨OrderIso.pnatIsoNat n,by simp⟩
  rw [he] at hb
  exact hb
abbrev EveryCauchySequenceIsBounded := lemma_2_6_3

theorem CauchySequenceInheritsSubsequenceLimit (a : ℕ+ → ℝ) (h : CauchySeq a)
    (L : ℝ) (hL : SubsequentialLimit a L) : Tendsto a atTop (𝓝 L) := by
  obtain ⟨φ,hφ,hφL⟩ := hL
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_6_1 a).1 h (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := (definition_2_2_3 _ L).1 hφL (ε/2) (by positivity)
  let k := max N K
  have hNk : N ≤ φ k := (le_max_left N K).trans (theorem_P075L010 φ hφ k)
  have htail := hK k (le_max_right N K)
  refine ⟨N,fun n hn => ?_⟩
  calc
    |a n-L| = |(a n-a (φ k))+(a (φ k)-L)| := by congr 1; ring
    _ ≤ |a n-a (φ k)|+|a (φ k)-L| := abs_add_le _ _
    _ < ε := by have hh := hN n hn (φ k) hNk; change |a (φ k)-L|<ε/2 at htail; linarith

theorem theorem_2_6_4 (a : ℕ+ → ℝ) : (∃ L, Tendsto a atTop (𝓝 L)) ↔ CauchySeq a := by
  constructor
  · rintro ⟨L,hL⟩; exact theorem_2_6_2 a L hL
  · intro h
    obtain ⟨L,hL⟩ := theorem_2_5_5 a (lemma_2_6_3 a h)
    exact ⟨L,CauchySequenceInheritsSubsequenceLimit a h L hL⟩
abbrev CauchyCriterion := theorem_2_6_4

theorem exercise_2_6_1 (a : ℕ+ → ℝ) (L : ℝ) (h : Tendsto a atTop (𝓝 L)) :
    CauchySeq a := theorem_2_6_2 a L h
abbrev EpsilonProofOfConvergentSequencesBeingCauchy := exercise_2_6_1

theorem exercise_2_6_2_b (a : ℕ+ → ℝ) (h : CauchySeq a) (φ : ℕ+ → ℕ+) :
    BoundedSequence (a ∘ φ) := by
  obtain ⟨M,hM,hb⟩ := (definition_2_3_1 a).1 (lemma_2_6_3 a h)
  exact (definition_2_3_1 _).2 ⟨M,hM,fun n => hb (φ n)⟩
abbrev CauchySequencesCannotHaveUnboundedSubsequences := exercise_2_6_2_b

theorem exercise_2_6_2_c (a : ℕ+ → ℝ) (ha : MonotoneSequence a)
    (φ : ℕ+ → ℕ+) (hφ : StrictMono φ) (hc : CauchySeq (a ∘ φ)) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := (theorem_2_6_4 _).2 hc
  exact ⟨L,exercise_2_5_2_d a ha L ⟨φ,hφ,hL⟩⟩
abbrev MonotoneSequenceWithCauchySubsequenceConverges := exercise_2_6_2_c

theorem exercise_2_6_3_a (a b : ℕ+ → ℝ) (ha : CauchySeq a) (hb : CauchySeq b) :
    CauchySeq (fun n => a n+b n) := by
  rw [definition_2_6_1]
  intro ε hε
  obtain ⟨A,hA⟩ := (definition_2_6_1 a).1 ha (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := (definition_2_6_1 b).1 hb (ε/2) (by positivity)
  refine ⟨max A B,fun m hm n hn => ?_⟩
  have h1 := hA m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have h2 := hB m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  calc
    |a m+b m-(a n+b n)| = |(a m-a n)+(b m-b n)| := by congr 1; ring
    _ ≤ |a m-a n|+|b m-b n| := abs_add_le _ _
    _ < ε := by linarith
abbrev DirectCauchyProofForSums := exercise_2_6_3_a

theorem exercise_2_6_3_b (a b : ℕ+ → ℝ) (ha : CauchySeq a) (hb : CauchySeq b) :
    CauchySeq (fun n => a n*b n) := by
  obtain ⟨M,hM,hMa⟩ := (definition_2_3_1 a).1 (lemma_2_6_3 a ha)
  obtain ⟨K,hK,hKb⟩ := (definition_2_3_1 b).1 (lemma_2_6_3 b hb)
  rw [definition_2_6_1]
  intro ε hε
  obtain ⟨A,hA⟩ := (definition_2_6_1 a).1 ha (ε/(2*K)) (by positivity)
  obtain ⟨B,hB⟩ := (definition_2_6_1 b).1 hb (ε/(2*M)) (by positivity)
  refine ⟨max A B,fun m hm n hn => ?_⟩
  have h1 := hA m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have h2 := hB m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have h1' : |a m-a n| * K < ε/2 := by
    have := (lt_div_iff₀ (by positivity : 0<2*K)).1 h1
    nlinarith
  have h2' : M * |b m-b n| < ε/2 := by
    have := (lt_div_iff₀ (by positivity : 0<2*M)).1 h2
    nlinarith
  calc
    |a m*b m-a n*b n| = |a m*(b m-b n)+(a m-a n)*b n| := by congr 1; ring
    _ ≤ |a m*(b m-b n)|+|(a m-a n)*b n| := abs_add_le _ _
    _ = |a m| * |b m-b n|+|a m-a n| * |b n| := by rw [abs_mul,abs_mul]
    _ ≤ M * |b m-b n|+|a m-a n| * K := add_le_add
      (mul_le_mul_of_nonneg_right (hMa m) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hKb n) (abs_nonneg _))
    _ < ε := by linarith
abbrev DirectCauchyProofForProducts := exercise_2_6_3_b

end Abbott.UnderstandingAnalysis.Chapter02
