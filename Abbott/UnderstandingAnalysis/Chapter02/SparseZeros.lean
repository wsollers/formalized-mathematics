import Abbott.UnderstandingAnalysis.Chapter02.SequenceExamples

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def SparseZeroSequence (n : ℕ+) : ℝ :=
  by
    classical
    exact if ∃ k : ℕ+, k*k=n then 0 else 1

theorem SparseZeroAtSquare (k : ℕ+) : SparseZeroSequence (k*k)=0 := by
  simp [SparseZeroSequence]

theorem SparseOneBetweenSquares (k n : ℕ+) (hlo : k*k < n) (hhi : n < (k+1)*(k+1)) :
    SparseZeroSequence n=1 := by
  have h : ¬ ∃ j : ℕ+, j*j=n := by
    rintro ⟨j,rfl⟩
    have hlo' : (k:ℕ)*(k:ℕ) < (j:ℕ)*(j:ℕ) := hlo
    have hhi' : (j:ℕ)*(j:ℕ) < ((k:ℕ)+1)*((k:ℕ)+1) := hhi
    by_cases hj : (j:ℕ) ≤ (k:ℕ)
    · nlinarith
    · have hj' : (k:ℕ)+1 ≤ (j:ℕ) := by omega
      nlinarith
  simp [SparseZeroSequence,h]

theorem SparseZerosFrequent : ∀ N : ℕ+, ∃ n ≥ N, SparseZeroSequence n=0 := by
  intro N
  refine ⟨N*N,?_,SparseZeroAtSquare N⟩
  change (N:ℕ) ≤ (N:ℕ)*(N:ℕ)
  have := N.pos
  nlinarith

theorem SparseOnesFrequent : ∀ N : ℕ+, ∃ n ≥ N, SparseZeroSequence n=1 := by
  intro N
  refine ⟨N*N+1,?_,SparseOneBetweenSquares N (N*N+1) ?_ ?_⟩
  · change (N:ℕ) ≤ (N:ℕ)*(N:ℕ)+1
    have := N.pos; nlinarith
  · change (N:ℕ)*(N:ℕ) < (N:ℕ)*(N:ℕ)+1
    omega
  · change (N:ℕ)*(N:ℕ)+1 < ((N:ℕ)+1)*((N:ℕ)+1)
    have := N.pos; nlinarith

theorem SparseZeroDivergent : Divergent SparseZeroSequence := by
  rintro ⟨L,hL⟩
  have h0 := LimitOfFrequentConstant _ L 0 hL SparseZerosFrequent
  have h1 := LimitOfFrequentConstant _ L 1 hL SparseOnesFrequent
  linarith

theorem SparseLongRun (L : ℕ+) : ∃ start : ℕ+, ∀ j : ℕ,
    j < (L:ℕ) → SparseZeroSequence (start+⟨j+1,by omega⟩)=1 := by
  refine ⟨L*L,fun j hj => SparseOneBetweenSquares L _ ?_ ?_⟩
  · change (L:ℕ)*(L:ℕ) < (L:ℕ)*(L:ℕ)+(j+1)
    omega
  · change (L:ℕ)*(L:ℕ)+(j+1) < ((L:ℕ)+1)*((L:ℕ)+1)
    nlinarith

theorem exercise_2_2_4_c : Divergent SparseZeroSequence ∧
    ∀ L : ℕ+, ∃ start : ℕ+, ∀ j : ℕ, j < (L:ℕ) →
    SparseZeroSequence (start+⟨j+1,by omega⟩)=1 :=
  ⟨SparseZeroDivergent,SparseLongRun⟩
abbrev DivergentSequenceWithArbitrarilyLongRunsOfOnes := exercise_2_2_4_c

def definition_P060L035 (a : ℕ+ → ℝ) : Prop :=
  ∃ M : ℕ+, ∀ N : ℕ+, ∃ n : ℕ+, N ≤ n ∧ n ≤ N+M ∧ a n=0
abbrev ZeroHeavy := definition_P060L035

noncomputable def AlternatingZeroOne (n : ℕ+) : ℝ := if Odd (n:ℕ) then 0 else 1

theorem exercise_2_2_8_a : ZeroHeavy AlternatingZeroOne := by
  refine ⟨1,fun N => ?_⟩
  by_cases h : Odd (N:ℕ)
  · exact ⟨N,le_rfl,by change (N:ℕ)≤(N:ℕ)+1; omega,by simp [AlternatingZeroOne,h]⟩
  · have h' : Odd ((N:ℕ)+1) := by
      rw [Nat.odd_iff] at h ⊢
      omega
    exact ⟨N+1,by change (N:ℕ)≤(N:ℕ)+1; omega,le_rfl,by simp [AlternatingZeroOne,h']⟩
abbrev AlternatingZerosAndOnesAreZeroHeavy := exercise_2_2_8_a

theorem exercise_2_2_8_b (a : ℕ+ → ℝ) (h : ZeroHeavy a) : {n | a n=0}.Infinite := by
  obtain ⟨M,hM⟩ := h
  apply (PositiveInfiniteIffFrequent _).2
  intro N
  obtain ⟨n,hn,_,he⟩ := hM N
  exact ⟨n,hn,he⟩
abbrev ZeroHeavySequencesHaveInfinitelyManyZeros := exercise_2_2_8_b

theorem exercise_2_2_8_c : {n | SparseZeroSequence n=0}.Infinite ∧ ¬ ZeroHeavy SparseZeroSequence := by
  refine ⟨(PositiveInfiniteIffFrequent _).2 SparseZerosFrequent,?_⟩
  rintro ⟨M,hM⟩
  obtain ⟨n,hlo,hhi,he⟩ := hM (M*M+1)
  have h1 : M*M < n := by
    have hlo' : (M:ℕ)*(M:ℕ)+1 ≤ (n:ℕ) := hlo
    change (M:ℕ)*(M:ℕ) < (n:ℕ)
    omega
  have h2 : n < (M+1)*(M+1) := by
    have hhi' : (n:ℕ) ≤ (M:ℕ)*(M:ℕ)+1+(M:ℕ) := hhi
    have := M.pos
    change (n:ℕ) < ((M:ℕ)+1)*((M:ℕ)+1)
    nlinarith
  have := SparseOneBetweenSquares M n h1 h2
  linarith
abbrev InfinitelyManyZerosNeedNotHaveBoundedGaps := exercise_2_2_8_c

theorem exercise_2_2_8_d (a : ℕ+ → ℝ) : ¬ ZeroHeavy a ↔
    ∀ M : ℕ+, ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → n ≤ N+M → a n ≠ 0 := by
  unfold ZeroHeavy definition_P060L035
  push Not
  rfl
abbrev NegationOfZeroHeavyDefinition := exercise_2_2_8_d

end Abbott.UnderstandingAnalysis.Chapter02
