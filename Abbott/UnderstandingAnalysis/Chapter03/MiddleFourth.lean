import Abbott.UnderstandingAnalysis.Chapter03.PerfectSets

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

def FourthStage : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n+1 => (fun x => 3*x/8) '' FourthStage n ∪ (fun x => (5+3*x)/8) '' FourthStage n

def FourthCantor := ⋂ n, FourthStage n

theorem FourthStageCompact (n : ℕ) : IsCompact (FourthStage n) := by
  induction n with
  | zero => exact isCompact_Icc
  | succ n ih =>
    rw [FourthStage]
    exact (ih.image (by fun_prop)).union (ih.image (by fun_prop))

theorem FourthEndpoints : (0:ℝ) ∈ FourthCantor ∧ (1:ℝ) ∈ FourthCantor := by
  have h (n : ℕ) : (0:ℝ) ∈ FourthStage n ∧ (1:ℝ) ∈ FourthStage n := by
    induction n with
    | zero => simp [FourthStage]
    | succ n ih => exact ⟨Or.inl ⟨0,ih.1,by norm_num⟩,Or.inr ⟨1,ih.2,by norm_num⟩⟩
  exact ⟨mem_iInter.mpr fun n => (h n).1,mem_iInter.mpr fun n => (h n).2⟩

theorem FourthCopies (x : ℝ) (hx : x ∈ FourthCantor) :
    3*x/8 ∈ FourthCantor ∧ (5+3*x)/8 ∈ FourthCantor := by
  have h0 : x ∈ Icc (0:ℝ) 1 := mem_iInter.mp hx 0
  constructor
  · refine mem_iInter.mpr fun n => ?_
    cases n with
    | zero => exact ⟨by linarith [h0.1],by linarith [h0.2]⟩
    | succ n => exact Or.inl ⟨x,mem_iInter.mp hx n,rfl⟩
  · refine mem_iInter.mpr fun n => ?_
    cases n with
    | zero => exact ⟨by linarith [h0.1],by linarith [h0.2]⟩
    | succ n => exact Or.inr ⟨x,mem_iInter.mp hx n,rfl⟩

theorem FourthApproximation (n : ℕ) (x : ℝ) (hx : x ∈ FourthStage n) :
    ∃ y ∈ FourthCantor, y ≠ x ∧ |x-y| ≤ (3/8:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    change x ∈ Icc (0:ℝ) 1 at hx
    by_cases h : x=0
    · exact ⟨1,FourthEndpoints.2,by norm_num [h],by norm_num [h]⟩
    exact ⟨0,FourthEndpoints.1,Ne.symm h,by simpa [abs_of_nonneg hx.1] using hx.2⟩
  | succ n ih =>
    rw [FourthStage] at hx
    rcases hx with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
    · obtain ⟨y,hy,hn,hd⟩ := ih z hz
      refine ⟨_,(FourthCopies _ hy).1,fun he => hn (by linarith),?_⟩
      rw [pow_succ,abs_le]; rw [abs_le] at hd
      constructor <;> linarith
    · obtain ⟨y,hy,hn,hd⟩ := ih z hz
      refine ⟨_,(FourthCopies _ hy).2,fun he => hn (by linarith),?_⟩
      rw [pow_succ,abs_le]; rw [abs_le] at hd
      constructor <;> linarith

theorem exercise_3_4_4_a : IsCompact FourthCantor ∧ Perfect FourthCantor := by
  have hc : IsClosed FourthCantor := isClosed_iInter fun n => (FourthStageCompact n).isClosed
  refine ⟨(FourthStageCompact 0).of_isClosed_subset hc (iInter_subset _ _),
    hc,fun x hx => (definition_3_2_4 _ _).2 fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3/8:ℝ)<1)
  obtain ⟨y,hy,hne,hd⟩ := FourthApproximation n x (mem_iInter.mp hx n)
  exact ⟨y,⟨by rw [mem_ball,dist_comm,Real.dist_eq]; exact hd.trans_lt hn,hy⟩,hne⟩
abbrev MiddleFourthCompactPerfect := @exercise_3_4_4_a

theorem exercise_3_4_4_b : Tendsto (fun n : ℕ => (2:ℝ)^n * (3/8:ℝ)^n) atTop (𝓝 0) ∧
    ∀ x : ℝ, (8/3:ℝ)^x = 2 ↔ x = Real.log 2 / Real.log (8/3) := by
  constructor
  · simp_rw [← mul_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro x
    rw [← (Real.log_injOn_pos.eq_iff (show (8/3:ℝ)^x ∈ Ioi 0 from
      Real.rpow_pos_of_pos (by norm_num) x) (show (2:ℝ) ∈ Ioi 0 from by norm_num)),
      Real.log_rpow (by norm_num),eq_div_iff (Real.log_pos (by norm_num : (1:ℝ)<8/3)).ne']
abbrev FourthLengthAndDimension := @exercise_3_4_4_b

end Abbott.UnderstandingAnalysis.Chapter03
