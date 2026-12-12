import Abbott.UnderstandingAnalysis.Chapter02.SeriesAlgebra
import Abbott.UnderstandingAnalysis.Chapter02.LimitCounterexamples

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def definition_P089L052 (a : ℕ+ → ℝ) : Prop := ∃ L, SubsequentialLimit (PositivePartialSum a) L
abbrev SubvergentSeries := definition_P089L052

theorem exercise_2_7_6_a : BoundedSequence (fun _ : ℕ+ => (1:ℝ)) ∧
    ¬ SubvergentSeries (fun _ : ℕ+ => (1:ℝ)) := by
  refine ⟨(definition_2_3_1 _).2 ⟨1,by norm_num,fun n => by norm_num⟩,?_⟩
  rintro ⟨L,hL⟩
  have he : PositivePartialSum (fun _ : ℕ+ => (1:ℝ))=fun n : ℕ+ => (n:ℝ) := by
    funext n; simp [PositivePartialSum]
  rw [he] at hL
  have hm : Monotone (fun n : ℕ+ => (n:ℝ)) := fun i j hij => by
    change (i:ℝ)≤(j:ℝ)
    exact_mod_cast hij
  exact PositiveNaturalsDivergent ⟨L,exercise_2_5_2_d _ (Or.inl hm) L hL⟩
abbrev BoundedTermsDoNotEnsureSubvergence := exercise_2_7_6_a

theorem exercise_2_7_6_b (a : ℕ+ → ℝ) (h : ConvergentSeries a) : SubvergentSeries a := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L,id,strictMono_id,hL⟩
abbrev ConvergentSeriesAreSubvergent := exercise_2_7_6_b

theorem exercise_2_7_6_c (a : ℕ+ → ℝ) (h : SubvergentSeries (fun n => |a n|)) :
    SubvergentSeries a := by
  obtain ⟨L,hL⟩ := h
  have hc : ConvergentSeries (fun n => |a n|) :=
    ⟨L,exercise_2_5_2_d _ (Or.inl (PositivePartialSumMonotone _ (fun n => abs_nonneg _))) L hL⟩
  exact exercise_2_7_6_b a (theorem_2_7_6 a hc)
abbrev AbsoluteSubvergenceForcesSubvergence := exercise_2_7_6_c

theorem ShuffledPartialSumEven (a b : ℕ+ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (2*n),ShuffledSequence a b k.succPNat)=
      ∑ k ∈ Finset.range n,(a k.succPNat+b k.succPNat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : 2*(n+1)=2*n+1+1 := by omega
    have ho : (2*n).succPNat=PositiveOddIndex n.succPNat := Subtype.ext (by
      change 2*n+1=2*(n+1)-1
      omega)
    have he : (2*n+1).succPNat=2*n.succPNat := Subtype.ext (by
      change 2*n+1+1=2*(n+1)
      omega)
    rw [hidx,Finset.sum_range_succ,Finset.sum_range_succ,ih,ho,he,
      ShuffledOdd,ShuffledEven,Finset.sum_range_succ]
    ring

noncomputable def GrowingCancelingPairs : ℕ+ → ℝ :=
  ShuffledSequence (fun n => (n:ℝ)) (fun n => -(n:ℝ))

theorem GrowingCancelingPairsAbs (n : ℕ+) : (n:ℝ)/2 ≤ |GrowingCancelingPairs n| := by
  have hn := n.pos
  have hi : (n:ℕ)≤2*(n.natPred/2+1) := by change (n:ℕ)≤2*(((n:ℕ)-1)/2+1); omega
  have hi' : (n:ℝ)≤2*((n.natPred/2+1:ℕ):ℝ) := by exact_mod_cast hi
  unfold GrowingCancelingPairs ShuffledSequence
  split <;> simp only [abs_neg] <;>
    change (n:ℝ)/2≤|((n.natPred/2+1:ℕ):ℝ)| <;>
    rw [abs_of_nonneg (by positivity)] <;> linarith

theorem exercise_2_7_6_d : SubvergentSeries GrowingCancelingPairs ∧
    ¬ ∃ L, SubsequentialLimit GrowingCancelingPairs L := by
  constructor
  · refine ⟨0,fun n => 2*n,?_,?_⟩
    · intro i j hij; change 2*(i:ℕ)<2*(j:ℕ); have : (i:ℕ)<j := hij; omega
    · have he : PositivePartialSum GrowingCancelingPairs ∘ (fun n : ℕ+ => 2*n)=fun _ => (0:ℝ) := by
        funext n
        change (∑ k ∈ Finset.range (2*(n:ℕ)),ShuffledSequence _ _ k.succPNat)=0
        rw [ShuffledPartialSumEven]
        simp
      rw [he]
      exact tendsto_const_nhds
  · rintro ⟨L,φ,hφ,hL⟩
    obtain ⟨M,_,hM⟩ := (definition_2_3_1 _).1 (theorem_2_3_2 _ L hL)
    obtain ⟨n,hn⟩ := Chapter01.theorem_1_4_2_i (2*M)
    have hh := hM n
    have hlo := GrowingCancelingPairsAbs (φ n)
    have hi : (n:ℝ)≤(φ n:ℝ) := by exact_mod_cast theorem_P075L010 φ hφ n
    change |GrowingCancelingPairs (φ n)|≤M at hh
    linarith
abbrev SubvergentSeriesCanHaveNoConvergentSubsequenceOfTerms := exercise_2_7_6_d

end Abbott.UnderstandingAnalysis.Chapter02
