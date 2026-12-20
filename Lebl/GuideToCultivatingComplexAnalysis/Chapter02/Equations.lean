import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Termwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric FormalMultilinearSeries
open scoped Topology NNReal ENNReal

def expCoeff (n : ℕ) : ℂ := 1 / n.factorial

theorem exercise_2_4_8 : Radius expCoeff = ∞ := by
  apply ofScalars_radius_eq_top_of_tendsto ℂ expCoeff
  · filter_upwards with n
    exact div_ne_zero one_ne_zero (by exact_mod_cast n.factorial_ne_zero)
  apply (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr'
  filter_upwards with n
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [expCoeff,Nat.factorial_succ,norm_inv]
  field_simp <;> ring_nf
  rw [add_comm (1 : ℂ), ← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ,add_comm]
abbrev ExponentialRatioTest := exercise_2_4_8

theorem p048_l37 {f : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ≥0∞}
    (h : Expands f a 0 R) (r : 0 < R) (h0 : f 0 = 1)
    (d : ∀ z ∈ Disk 0 R, deriv f z = f z) :
    a 0 = 1 ∧ ∀ n : ℕ, a n = (n+1:ℂ)*a (n+1) := by
  have k := (proposition_2_4_2 h).2
  have e : a = nextCoeff a := by
    apply exercise_2_3_12 r h
    intro z hz; rw [← d z hz]; exact k z hz
  exact ⟨(constantTerm h r).symm.trans h0,congrFun e⟩
abbrev ExponentialRecursion := @p048_l37

theorem p049_l03 {f : ℂ → ℂ} (d : ∀ z, HasDerivAt f (f z) z) :
    (∀ z, HasDerivAt (fun w => f w / exp w) 0 z) ∧ ∀ z, f z = f 0 * exp z := by
  have k (z : ℂ) : HasDerivAt (fun w => f w / exp w) 0 z := by
    simpa using! (d z).div (Complex.hasDerivAt_exp z) (exp_ne_zero z)
  obtain ⟨C,h⟩ := proposition_2_2_1 isOpen_univ isPreconnected_univ
    (fun z _ => (k z).differentiableAt) (fun z _ => (k z).deriv)
  refine ⟨k,fun z => (div_eq_iff (exp_ne_zero z)).mp ?_⟩
  simpa using (h z trivial).trans (h 0 trivial).symm
abbrev ExponentialQuotient := @p049_l03

theorem proposition_2_4_6 :
    (∀ z, HasSum (Term expCoeff 0 z) (exp z)) ∧ exp 0 = 1 ∧
    (∀ z, HasDerivAt exp (exp z) z) ∧
    ∀ (f : ℂ → ℂ) (a : ℕ → ℂ) (R : ℝ≥0∞), 0 < R → Expands f a 0 R →
      f 0 = 1 → (∀ z ∈ Disk 0 R, deriv f z = f z) → a = expCoeff ∧ EqOn f exp (Disk 0 R) := by
  have e (z : ℂ) : HasSum (Term expCoeff 0 z) (exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    change HasSum (fun n => expCoeff n * (z - 0)^n) _
    simpa [expCoeff,div_eq_mul_inv,mul_comm] using!
      NormedSpace.expSeries_div_hasSum_exp z
  refine ⟨e,exp_zero,Complex.hasDerivAt_exp,fun f a R r h h0 d => ?_⟩
  obtain ⟨u,v⟩ := p048_l37 h r h0 d
  have ha : a = expCoeff := by
    funext n
    induction n with
    | zero => simp [expCoeff,u]
    | succ n ih =>
      have k := v n
      rw [ih] at k
      unfold expCoeff at *
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp at k ⊢
      linear_combination -k
  subst a
  exact ⟨rfl,fun z hz => (sumOn h hz).unique (e z)⟩
abbrev UniqueExponential := proposition_2_4_6

theorem exercise_2_4_9 (z : ℂ) :
    HasSum (fun n : ℕ => (-1)^n * z^(2*n+1) / (2*n+1).factorial) (sin z) ∧
    HasSum (fun n : ℕ => (-1)^n * z^(2*n) / (2*n).factorial) (cos z) ∧
    deriv (deriv sin) z = -sin z ∧ deriv (deriv cos) z = -cos z := by
  refine ⟨Complex.hasSum_sin z,Complex.hasSum_cos z,by rw [Complex.deriv_sin,Complex.deriv_cos],?_⟩
  rw [Complex.deriv_cos']
  exact (Complex.hasDerivAt_sin z).neg.deriv
abbrev OscillatorSeries := exercise_2_4_9

def gaussian (z : ℂ) := exp (-(z^2)/2)

def gaussianEven (n : ℕ) : ℂ := (-1/2:ℂ)^n / n.factorial

theorem p049_l25 (z : ℂ) :
    gaussianEven 0 = 1 ∧
    (∀ n : ℕ, (2*(n:ℂ)+2)*gaussianEven (n+1) = -gaussianEven n) ∧
    HasSum (fun n : ℕ => gaussianEven n*z^(2*n)) (gaussian z) := by
  refine ⟨by simp [gaussianEven],fun n => ?_,?_⟩
  · unfold gaussianEven
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp <;> ring
  unfold gaussian
  convert! proposition_2_4_6.1 (-(z^2)/2) using 1
  funext n
  simp only [Term,p041_l06,gaussianEven,expCoeff,sub_zero,pow_mul,
    show -(z^2)/2 = (-1/2:ℂ)*z^2 by ring,mul_pow]
  ring
abbrev GaussianExpansion := p049_l25

theorem p049_l26 {f : ℂ → ℂ} (h : ∀ z, deriv f z + z*f z = 0) : deriv f 0 = 0 := by
  simpa using h 0
abbrev GaussianInitialSlope := @p049_l26

theorem exercise_2_4_10 :
    ∃ f : ℂ → ℂ, Holomorphic f univ ∧ f 0 = 1 ∧ deriv f 0 = 0 ∧
      (∀ z, deriv f z + z*f z = 0) ∧
      ∀ z, HasSum (fun n : ℕ => gaussianEven n*z^(2*n)) (f z) := by
  have d (z : ℂ) : HasDerivAt gaussian (-z*gaussian z) z := by
    convert! (((p031_l61 z 1).neg.div_const 2).cexp) using 1
    norm_num [gaussian]; ring
  exact ⟨gaussian,fun z _ => (d z).differentiableAt,by simp [gaussian],
    by simp [(d 0).deriv],fun z => by rw [(d z).deriv]; ring,fun z => (p049_l25 z).2.2⟩
abbrev GaussianSolution := exercise_2_4_10

def airy (a b : ℂ) : ℕ → ℂ
  | 0 => a
  | 1 => b
  | 2 => 0
  | n+3 => airy a b n / ((n+3:ℂ)*(n+2:ℂ))

theorem p049_l29 (a b : ℂ) : Radius (airy a b) = ∞ := by
  apply top_unique
  apply ENNReal.le_of_forall_nnreal_lt
  intro r _
  let v (n : ℕ) := ‖airy a b n‖ * (r:ℝ)^n
  obtain ⟨N,hN⟩ := exists_nat_gt ((r:ℝ)^3)
  let C := ∑ i ∈ Finset.range (N+3), v i
  apply (ofScalars ℂ (airy a b)).le_radius_of_bound C
  intro n
  rw [ofScalars_norm]
  change v n ≤ C
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < N+3
    · exact Finset.single_le_sum (f := v) (fun i _ => by unfold v; positivity)
        (Finset.mem_range.mpr e)
    obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
    apply le_trans _ (ih m (by omega))
    have hm : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    have k : (r:ℝ)^3 ≤ ((m:ℝ)+3)*(m+2) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    unfold v
    rw [airy,norm_div,norm_mul,pow_add]
    have eq (j : ℕ) : ‖(m:ℂ)+j‖ = (m:ℝ)+j := by
      rw [← Nat.cast_add,Complex.norm_natCast,Nat.cast_add]
    norm_num [show ‖(m:ℂ)+3‖ = (m:ℝ)+3 by simpa using eq 3,
      show ‖(m:ℂ)+2‖ = (m:ℝ)+2 by simpa using eq 2]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_left k (by positivity)
abbrev EntireAiryExpansion := p049_l29

theorem exercise_2_4_11 (a b : ℂ) :
    ∃ f : ℂ → ℂ, Holomorphic f univ ∧ f 0 = a ∧ deriv f 0 = b ∧
      ∀ z, deriv (deriv f) z = z*f z := by
  let f := value (airy a b) 0
  have H : Expands f (airy a b) 0 ∞ := expValue 0 (p049_l29 a b).ge
  have mem (z : ℂ) : z ∈ Disk 0 ∞ := by simp [Disk,p042_l67]
  obtain ⟨d,h⟩ := proposition_2_4_2 H
  have q := (proposition_2_4_2 h).2
  refine ⟨f,fun z _ => d z (mem z),constantTerm H (by simp),
    by rw [constantTerm h (by simp)]; simp [nextCoeff,airy],fun z => ?_⟩
  apply (sumOn q (mem z)).unique
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one]
  simp only [Term,p041_l06,nextCoeff,show airy a b (0+1+1) = 0 from rfl,
    mul_zero,zero_mul,sub_zero]
  convert! (sumOn H (mem z)).mul_left z using 1
  funext n
  change (((n+1:ℕ):ℂ)+1) * ((((n+2:ℕ):ℂ)+1) * airy a b (n+3)) *
    z^(n+1) = z * Term (airy a b) 0 z n
  rw [airy,Term,p041_l06,sub_zero,pow_succ]
  have h2 : (n:ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have h3 : (n:ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : n + 3 ≠ 0)
  push_cast
  field_simp
  ring
abbrev AiryInitialValues := exercise_2_4_11

theorem p049_l30_counterexample :
    ∃ f : ℂ → ℂ, Holomorphic f univ ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
      (∀ z, deriv (deriv f) z = z*f z) ∧ ∀ x : ℝ, f x = 0 := by
  refine ⟨fun _ => 0,fun _ _ => differentiableAt_const _,rfl,by simp,?_,fun _ => rfl⟩
  intro z
  rw [show deriv (fun _ : ℂ => (0:ℂ)) = fun _ => 0 by funext w; simp]; simp
abbrev DegenerateAirySolution := p049_l30_counterexample

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
