import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.AbsoluteRearrangements
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.SequenceExamples
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem exercise_3_1 {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (s : E)
    (hs : definition_3_1 u s) : definition_3_1 (fun n => ‖u n‖) ‖s‖ :=
  (helper_limit_iff _ _).mpr (((helper_limit_iff _ _).mp hs).norm)
abbrev ConvergentSequenceHasConvergentNorms := @exercise_3_1

theorem exercise_3_1_counterexample :
    definition_3_1 (fun n : ℕ => ‖Complex.I^n‖) 1 ∧ diverges (fun n : ℕ => Complex.I^n) := by
  refine ⟨(helper_limit_iff _ _).mpr ?_,example_3_1d.1⟩
  simpa only [norm_pow,Complex.norm_I,one_pow] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
abbrev ConvergentNormsDoNotImplyConvergence := @exercise_3_1_counterexample

theorem helper_sqrt_difference_identity (r : ℝ) (hr : 0<r) :
    Real.sqrt (r^2+r)-r=1/(Real.sqrt (1+1/r)+1) := by
  have hy0 : 0 ≤ Real.sqrt (1+1/r) := Real.sqrt_nonneg _
  have hy := Real.sq_sqrt (show 0 ≤ 1+1/r by positivity)
  have hx := Real.sq_sqrt (show 0 ≤ r^2+r by positivity)
  have he : (r*Real.sqrt (1+1/r))^2=r^2+r := by
    rw [mul_pow,hy]
    field_simp
  have hx0 := Real.sqrt_nonneg (r^2+r)
  have hxy0 : 0 ≤ r*Real.sqrt (1+1/r) := mul_nonneg hr.le hy0
  have hxy : Real.sqrt (r^2+r)=r*Real.sqrt (1+1/r) := by nlinarith
  rw [hxy]
  apply (eq_div_iff (by positivity : Real.sqrt (1+1/r)+1 ≠ 0)).mpr
  have hrinv : r*(1/r)=1 := by field_simp
  nlinarith [congrArg (fun x : ℝ => r*x) hy]
abbrev RationalizedSquareRootDifference := @helper_sqrt_difference_identity

theorem exercise_3_2 : definition_3_1 (fun n : ℕ => Real.sqrt ((n:ℝ)^2+n)-n) (1/2) := by
  apply (helper_limit_iff _ _).mpr
  have ht : Tendsto (fun n : ℕ => (1:ℝ)+1/(n:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0))
  have hs := ht.sqrt
  have hh : Tendsto (fun n : ℕ => (1:ℝ)/(Real.sqrt (1+1/(n:ℝ))+1)) atTop (𝓝 (1/(Real.sqrt 1+1))) := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).div (hs.add_const 1) (by norm_num : Real.sqrt 1+1 ≠ 0)
  have hresult : Tendsto (fun n : ℕ => (1:ℝ)/(Real.sqrt (1+1/(n:ℝ))+1)) atTop (𝓝 (1/2)) := by
    simpa only [Real.sqrt_one,one_add_one_eq_two] using hh
  apply hresult.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (helper_sqrt_difference_identity n (by exact_mod_cast (show 0<n by omega))).symm
abbrev SquareRootQuadraticDifferenceLimit := @exercise_3_2


/-- Index zero represents the source's first term s₁. -/
noncomputable def exercise_3_3_sequence : ℕ → ℝ
  | 0 => Real.sqrt 2
  | n+1 => Real.sqrt (2+Real.sqrt (exercise_3_3_sequence n))
noncomputable abbrev NestedSquareRootSequence := @exercise_3_3_sequence

theorem exercise_3_3_bound (n : ℕ) : 0 ≤ exercise_3_3_sequence n ∧ exercise_3_3_sequence n<2 := by
  induction n with
  | zero =>
    exact ⟨Real.sqrt_nonneg _,(Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  | succ n ih =>
    change 0 ≤ Real.sqrt (2+Real.sqrt (exercise_3_3_sequence n)) ∧ _
    refine ⟨Real.sqrt_nonneg _,(Real.sqrt_lt' (by norm_num)).mpr ?_⟩
    have h : Real.sqrt (exercise_3_3_sequence n)<2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [ih.2])
    linarith
abbrev NestedSquareRootTermsAreBelowTwo := @exercise_3_3_bound

theorem exercise_3_3_monotone : Monotone exercise_3_3_sequence := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    change Real.sqrt 2 ≤ Real.sqrt (2+Real.sqrt (Real.sqrt 2))
    exact Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (Real.sqrt 2)])
  | succ n ih =>
    change Real.sqrt (2+Real.sqrt (exercise_3_3_sequence n)) ≤
      Real.sqrt (2+Real.sqrt (exercise_3_3_sequence (n+1)))
    exact Real.sqrt_le_sqrt (add_le_add le_rfl (Real.sqrt_le_sqrt ih))
abbrev NestedSquareRootSequenceIncreases := @exercise_3_3_monotone

theorem exercise_3_3 : converges exercise_3_3_sequence ∧ ∀ n, exercise_3_3_sequence n<2 := by
  refine ⟨(theorem_3_14 _ (Or.inl (fun n => exercise_3_3_monotone (Nat.le_succ n)))).mpr ?_,
    fun n => (exercise_3_3_bound n).2⟩
  apply (Chapter02.helper_bounded_iff _).mpr
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2,?_⟩
  rintro x ⟨n,rfl⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (exercise_3_3_bound n).1]
  exact (exercise_3_3_bound n).2.le
abbrev NestedSquareRootsConvergeAndStayBelowTwo := @exercise_3_3


/-- Index zero is s₁; even zero-based indices are the source's odd terms. -/
noncomputable def exercise_3_4_sequence (n : ℕ) : ℝ :=
  if n%2=0 then 1-(1/2:ℝ)^(n/2) else (1-(1/2:ℝ)^(n/2))/2
noncomputable abbrev AlternatingAffineRecursiveSequence := @exercise_3_4_sequence

theorem exercise_3_4_recurrences : exercise_3_4_sequence 0=0 ∧
    (∀ m, exercise_3_4_sequence (2*m+1)=exercise_3_4_sequence (2*m)/2) ∧
    (∀ m, exercise_3_4_sequence (2*m+2)=1/2+exercise_3_4_sequence (2*m+1)) := by
  constructor
  · norm_num [exercise_3_4_sequence]
  constructor
  · intro m
    simp [exercise_3_4_sequence,show (2*m+1)/2=m by omega]
  · intro m
    have hdiv : (2*m+2)/2=m+1 := by omega
    have hmod : (2*m+2)%2=0 := by omega
    simp [exercise_3_4_sequence,hmod,hdiv,pow_succ,show (2*m+1)/2=m by omega]
    ring
abbrev AlternatingAffineSourceRecurrences := @exercise_3_4_recurrences

theorem exercise_3_4 : definition_3_16_lower exercise_3_4_sequence = ((1/2:ℝ):EReal) ∧
    definition_3_16_upper exercise_3_4_sequence = 1 := by
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun n => exercise_3_4_sequence (2*n)) atTop (𝓝 1) := by
    simpa [exercise_3_4_sequence] using tendsto_const_nhds.sub hp
  have ho : Tendsto (fun n => exercise_3_4_sequence (2*n+1)) atTop (𝓝 (1/2)) := by
    have hdiv (n : ℕ) : (2*n+1)/2=n := by omega
    simpa [exercise_3_4_sequence,hdiv] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hp).div_const 2
  have h := helper_parity_upper_lower exercise_3_4_sequence 1 ((1/2:ℝ):EReal)
    (by simpa using EReal.tendsto_coe.mpr he) (EReal.tendsto_coe.mpr ho)
  have hle : ((1/2:ℝ):EReal) ≤ 1 := by exact_mod_cast (show (1/2:ℝ) ≤ 1 by norm_num)
  rw [min_eq_right hle,max_eq_left hle] at h
  simpa using h
abbrev AlternatingAffineLowerAndUpperLimits := @exercise_3_4


theorem exercise_3_5 (a b : ℕ → ℝ)
    (h : definition_3_16_upper a ≠ ⊥ ∨ definition_3_16_upper b ≠ ⊤)
    (h' : definition_3_16_upper a ≠ ⊤ ∨ definition_3_16_upper b ≠ ⊥) :
    definition_3_16_upper (fun n => a n+b n) ≤ definition_3_16_upper a+definition_3_16_upper b := by
  simp only [helper_upper_eq_limsup] at h h' ⊢
  have hh : limsup (fun n => (a n:EReal)+(b n:EReal)) atTop ≤
      limsup (fun n => (a n:EReal)) atTop+limsup (fun n => (b n:EReal)) atTop :=
    EReal.limsup_add_le h h'
  simpa only [EReal.coe_add] using hh
abbrev UpperLimitOfSumBoundOutsideIndeterminateInfinity := @exercise_3_5

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
