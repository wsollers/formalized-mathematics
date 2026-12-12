import Abbott.UnderstandingAnalysis.Chapter02.CauchySequences
import Abbott.UnderstandingAnalysis.Chapter02.Exercises23A
import Abbott.UnderstandingAnalysis.Chapter02.LimitCounterexamples
import Abbott.UnderstandingAnalysis.Chapter02.SubsequenceExamples
import Mathlib.Algebra.Order.Floor.Ring

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def AlternatingReciprocal (n : ℕ+) : ℝ := AlternatingSigns n/(n:ℝ)

theorem AlternatingReciprocalLimit : Tendsto AlternatingReciprocal atTop (𝓝 0) := by
  convert exercise_2_3_9_a AlternatingSigns _ AlternatingSignsBounded
    PositiveReciprocalTendstoZero using 1
  funext n
  simp [AlternatingReciprocal,div_eq_mul_inv]

theorem AlternatingReciprocalEven (n : ℕ+) : AlternatingReciprocal (2*n)=1/(2*(n:ℝ)) := by
  simp [AlternatingReciprocal,AlternatingSignsEven]

theorem AlternatingReciprocalOdd (n : ℕ+) : AlternatingReciprocal (2*n+1)= -1/(2*(n:ℝ)+1) := by
  simp [AlternatingReciprocal,AlternatingSignsOdd]

theorem AlternatingReciprocalNotEventuallyMonotone (N : ℕ+) :
    ¬ MonotoneOn AlternatingReciprocal (Set.Ici N) ∧
    ¬ AntitoneOn AlternatingReciprocal (Set.Ici N) := by
  have hN : N ≤ 2*N := by change (N:ℕ)≤2*(N:ℕ); omega
  have hN1 : N ≤ 2*N+1 := by change (N:ℕ)≤2*(N:ℕ)+1; omega
  have hN2 : N ≤ 2*(N+1) := by change (N:ℕ)≤2*((N:ℕ)+1); omega
  constructor
  · intro h
    have hh := h hN hN1 (by change 2*(N:ℕ)≤2*(N:ℕ)+1; omega)
    rw [AlternatingReciprocalEven,AlternatingReciprocalOdd] at hh
    have hp : (0:ℝ)<1/(2*(N:ℝ)) := by positivity
    have hn : (-1:ℝ)/(2*(N:ℝ)+1)<0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  · intro h
    have hh := h hN1 hN2 (by change 2*(N:ℕ)+1≤2*((N:ℕ)+1); omega)
    rw [AlternatingReciprocalEven,AlternatingReciprocalOdd] at hh
    have hp : (0:ℝ)<1/(2*((N+1:ℕ+):ℝ)) := by positivity
    have hn : (-1:ℝ)/(2*(N:ℝ)+1)<0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith

theorem exercise_2_6_2_a : CauchySeq AlternatingReciprocal ∧ ¬ MonotoneSequence AlternatingReciprocal := by
  refine ⟨theorem_2_6_2 _ 0 AlternatingReciprocalLimit,?_⟩
  rintro (h | h)
  · exact (AlternatingReciprocalNotEventuallyMonotone 1).1 (h.monotoneOn _)
  · exact (AlternatingReciprocalNotEventuallyMonotone 1).2 (h.antitoneOn _)
abbrev CauchySequenceNeedNotBeMonotone := exercise_2_6_2_a

theorem exercise_2_6_2_d : ∃ a : ℕ+ → ℝ, ¬ BoundedSequence a ∧
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ CauchySeq (a ∘ φ) := by
  let a := ShuffledSequence (fun _ => (0:ℝ)) (fun n => (n:ℝ))
  refine ⟨a,?_,PositiveOddIndex,?_,?_⟩
  · intro hb
    obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 a).1 hb
    apply PositiveNaturalsUnbounded
    refine (definition_2_3_1 _).2 ⟨M,hM,fun n => ?_⟩
    simpa only [a,ShuffledEven] using hbound (2*n)
  · intro i j hij
    change 2*(i:ℕ)-1 < 2*(j:ℕ)-1
    have := i.pos; have : (i:ℕ)<j := hij; omega
  · apply theorem_2_6_2 _ 0
    simpa only [Function.comp_def,a,ShuffledOdd] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (0:ℝ)) atTop (𝓝 0))
abbrev UnboundedSequenceCanHaveACauchySubsequence := exercise_2_6_2_d

theorem exercise_2_6_4_a (a b : ℕ+ → ℝ) (ha : CauchySeq a) (hb : CauchySeq b) :
    CauchySeq (fun n => |a n-b n|) := by
  obtain ⟨L,hL⟩ := (theorem_2_6_4 a).2 ha
  obtain ⟨M,hM⟩ := (theorem_2_6_4 b).2 hb
  exact theorem_2_6_2 _ _ ((hL.sub hM).abs)
abbrev AbsoluteDifferencesOfCauchySequencesAreCauchy := exercise_2_6_4_a

theorem exercise_2_6_4_b : CauchySeq (fun _ : ℕ+ => (1:ℝ)) ∧
    ¬ CauchySeq (fun n : ℕ+ => (-1:ℝ)^(n:ℕ)*1) := by
  refine ⟨theorem_2_6_2 _ 1 tendsto_const_nhds,?_⟩
  intro h
  apply AlternatingSignsDivergent
  obtain ⟨L,hL⟩ := (theorem_2_6_4 _).2 h
  refine ⟨L,?_⟩
  convert hL using 1
  funext n
  simp [AlternatingSigns]
abbrev AlternatingSignsCanDestroyTheCauchyProperty := exercise_2_6_4_b

theorem AlternatingReciprocalFloorEven (n : ℕ+) : ⌊AlternatingReciprocal (2*n)⌋ = (0:ℤ) := by
  rw [AlternatingReciprocalEven,Int.floor_eq_iff]
  norm_num only [Int.cast_zero,zero_add]
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).2
    have hn : (1:ℝ)≤(n:ℝ) := by exact_mod_cast n.pos
    linarith

theorem AlternatingReciprocalFloorOdd (n : ℕ+) : ⌊AlternatingReciprocal (2*n+1)⌋ = (-1:ℤ) := by
  rw [AlternatingReciprocalOdd,Int.floor_eq_iff]
  norm_num only [Int.cast_neg,Int.cast_one,neg_add_cancel]
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    have hp : (0:ℝ)≤(n:ℝ) := by positivity
    linarith
  · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem exercise_2_6_4_c : CauchySeq AlternatingReciprocal ∧
    ¬ CauchySeq (fun n : ℕ+ => (⌊AlternatingReciprocal n⌋:ℝ)) := by
  refine ⟨theorem_2_6_2 _ 0 AlternatingReciprocalLimit,?_⟩
  intro h
  obtain ⟨L,hL⟩ := (theorem_2_6_4 _).2 h
  have he : L=0 := LimitOfFrequentConstant _ L 0 hL (fun N =>
    ⟨2*N,by change (N:ℕ)≤2*(N:ℕ); omega,by rw [AlternatingReciprocalFloorEven]; norm_num⟩)
  have ho : L= -1 := LimitOfFrequentConstant _ L (-1) hL (fun N =>
    ⟨2*N+1,by change (N:ℕ)≤2*(N:ℕ)+1; omega,by rw [AlternatingReciprocalFloorOdd]; norm_num⟩)
  linarith
abbrev FloorsCanDestroyTheCauchyProperty := exercise_2_6_4_c

end Abbott.UnderstandingAnalysis.Chapter02
