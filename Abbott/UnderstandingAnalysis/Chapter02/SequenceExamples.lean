import Abbott.UnderstandingAnalysis.Chapter02.SequenceLimits

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def example_2_2_2_i (n : ℕ+) : ℝ := 1/(n:ℝ)
noncomputable abbrev ReciprocalSequenceExample := example_2_2_2_i
noncomputable def example_2_2_2_ii (n : ℕ+) : ℝ := (1+(n:ℝ))/(n:ℝ)
noncomputable abbrev SuccessorRatioSequenceExample := example_2_2_2_ii
noncomputable def example_2_2_2_iii (n : ℕ+) : ℝ := 2^(n:ℕ)
noncomputable abbrev PowersOfTwoSequenceExample := example_2_2_2_iii
noncomputable def HalfAffineIterate : ℕ → ℝ
  | 0 => 2
  | n+1 => (HalfAffineIterate n+1)/2
noncomputable def example_2_2_2_iv (n : ℕ+) : ℝ := HalfAffineIterate n.natPred
noncomputable abbrev RecursiveHalfAffineSequenceExample := example_2_2_2_iv

theorem theorem_P054L035 :
    example_2_2_2_i 1 = 1 ∧ example_2_2_2_i 2 = 1/2 ∧
    example_2_2_2_i 3 = 1/3 ∧ example_2_2_2_i 4 = 1/4 ∧
    example_2_2_2_ii 1 = 2 ∧ example_2_2_2_ii 2 = 3/2 ∧
    example_2_2_2_ii 3 = 4/3 := by
  norm_num [example_2_2_2_i,example_2_2_2_ii]
abbrev DisplayedInitialTermsOfSequenceExamples := theorem_P054L035

theorem theorem_P054L042 : example_2_2_2_iv 1 = 2 ∧
    ∀ n : ℕ+, example_2_2_2_iv (n+1) = (example_2_2_2_iv n+1)/2 := by
  refine ⟨rfl,?_⟩
  intro n
  have he : (n+1).natPred = n.natPred+1 := by
    change (n:ℕ)+1-1 = ((n:ℕ)-1)+1
    have := n.pos
    omega
  change HalfAffineIterate (n+1).natPred = (HalfAffineIterate n.natPred+1)/2
  rw [he]
  rfl
abbrev RecursiveSequenceHasPrescribedInitialTermAndRecursion := theorem_P054L042

theorem PositiveInfiniteIffFrequent (A : Set ℕ+) :
    A.Infinite ↔ ∀ N : ℕ+, ∃ n ≥ N, n ∈ A := by
  constructor
  · intro h N
    by_contra hn
    push Not at hn
    apply h
    apply (Set.finite_Iio N).subset
    intro n hnA
    by_contra hlt
    exact hn n (le_of_not_gt hlt) hnA
  · intro h hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    obtain ⟨n,hn,hm⟩ := h (N+1)
    have hu : (n:ℕ) ≤ (N:ℕ) := hN hm
    have hl : (N:ℕ)+1 ≤ (n:ℕ) := hn
    omega

theorem LimitOfFrequentConstant (a : ℕ+ → ℝ) (L c : ℝ)
    (hL : Tendsto a atTop (𝓝 L)) (hc : ∀ N : ℕ+, ∃ n≥N, a n=c) : L=c := by
  by_contra hne
  have hp : 0 < |c-L| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨N,hN⟩ := (definition_2_2_3 a L).mp hL (|c-L|/2) (by positivity)
  obtain ⟨n,hn,he⟩ := hc N
  have h := hN n hn
  rw [he] at h
  linarith

noncomputable def example_2_2_8 (n : ℕ+) : ℝ :=
  (-1 : ℝ)^((n:ℕ)+1) / (min (n:ℕ) 5:ℕ)
noncomputable abbrev EventuallyConstantAmplitudeOscillation := example_2_2_8

theorem DampedOscillationAbs (n : ℕ+) :
    |example_2_2_8 n| = 1/((min (n:ℕ) 5:ℕ):ℝ) := by
  simp [example_2_2_8,abs_div,abs_pow]

theorem theorem_P058L048 :
    (∀ n : ℕ+, 3 ≤ n → |example_2_2_8 n| < 1/2) ∧
    (∀ n : ℕ+, 5 ≤ n → |example_2_2_8 n| < 1/4) ∧
    |example_2_2_8 4| = 1/4 := by
  refine ⟨?_,?_,by norm_num [DampedOscillationAbs]⟩
  · intro n hn
    rw [DampedOscillationAbs]
    have hm : (3:ℝ) ≤ (min (n:ℕ) 5:ℕ) := by exact_mod_cast (show 3≤min (n:ℕ) 5 by have hn' : 3 ≤ (n:ℕ) := hn; omega)
    have hh := one_div_le_one_div_of_le (show (0:ℝ)<3 by norm_num) hm
    linarith
  · intro n hn
    rw [DampedOscillationAbs,min_eq_right (show 5 ≤ (n:ℕ) from hn)]
    norm_num
abbrev CoarseNeighborhoodChallengesAndMinimalQuarterThreshold := theorem_P058L048

theorem theorem_P058L051 : ¬ Tendsto example_2_2_8 atTop (𝓝 0) := by
  rw [theorem_P058L054]
  refine ⟨1/10,by norm_num,fun N => ⟨N,le_rfl,?_⟩⟩
  rw [sub_zero,DampedOscillationAbs]
  have hp : (0:ℝ)<(min (N:ℕ) 5:ℕ) := by exact_mod_cast (show 0<min (N:ℕ) 5 by have := N.pos; omega)
  have hm : ((min (N:ℕ) 5:ℕ):ℝ) ≤ 5 := by exact_mod_cast min_le_right (N:ℕ) 5
  have hh := one_div_le_one_div_of_le hp hm
  linarith
abbrev OscillationFailsTheOneTenthChallengeAtZero := theorem_P058L051

theorem DampedOscillationEven (k : ℕ+) : example_2_2_8 (2*(k+5)) = -1/5 := by
  have hm : min (2*((k:ℕ)+5)) 5 = 5 := by omega
  simp [example_2_2_8,hm,pow_add,pow_mul]

theorem DampedOscillationOdd (k : ℕ+) : example_2_2_8 (2*(k+5)+1) = 1/5 := by
  have hm : min (2*((k:ℕ)+5)+1) 5 = 5 := by omega
  simp [example_2_2_8,hm,pow_add,pow_mul]

theorem theorem_P059L005 : ¬ Tendsto example_2_2_8 atTop (𝓝 (1/5)) := by
  rw [theorem_P058L054]
  refine ⟨1/10,by norm_num,fun N => ⟨2*(N+5),?_,?_⟩⟩
  · change (N:ℕ) ≤ 2*((N:ℕ)+5); omega
  · rw [DampedOscillationEven]; norm_num
abbrev OscillationFailsTheOneTenthChallengeAtOneFifth := theorem_P059L005

theorem theorem_P059L010 : Divergent example_2_2_8 := by
  rintro ⟨L,hL⟩
  have he : L = -1/5 := LimitOfFrequentConstant _ L _ hL (fun N =>
    ⟨2*(N+5),by change (N:ℕ)≤2*((N:ℕ)+5); omega,DampedOscillationEven N⟩)
  have ho : L = 1/5 := LimitOfFrequentConstant _ L _ hL (fun N =>
    ⟨2*(N+5)+1,by change (N:ℕ)≤2*((N:ℕ)+5)+1; omega,DampedOscillationOdd N⟩)
  linarith
abbrev OscillatingExampleDiverges := theorem_P059L010

end Abbott.UnderstandingAnalysis.Chapter02
