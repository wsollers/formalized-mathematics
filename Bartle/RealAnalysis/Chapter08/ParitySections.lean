import Bartle.RealAnalysis.Chapter08.Exponential
import Bartle.RealAnalysis.Chapter07.Products
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Real Set Filter Topology Chapter03 Chapter07
open Finset (range sum_range_succ)
variable {s x A : ℝ} {n m : ℕ}

-- s = -1 gives the circular sections, s = 1 the hyperbolic ones.
def p259_l30 (s : ℝ) (n : ℕ) (x : ℝ) := ∑ i ∈ range n, s^i * mon (2*i) x
abbrev EvenSection := @p259_l30
def p259_l39 (s : ℝ) (n : ℕ) (x : ℝ) := ∑ i ∈ range n, s^i * mon (2*i+1) x
abbrev OddSection := @p259_l39

lemma sectionZero (s : ℝ) (n : ℕ) (p : 1 ≤ n) :
    EvenSection s n 0 = 1 ∧ OddSection s n 0 = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [EvenSection,p259_l30,OddSection,p259_l39,Finset.sum_range_succ',mon,
      Nat.mul_succ]

theorem p259_l28 (s : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (OddSection s n) (EvenSection s n x) x ∧
    HasDerivAt (EvenSection s (n+1)) (s*OddSection s n x) x := by
  refine ⟨HasDerivAt.fun_sum (u := range n) (fun i _ => (monD (2*i) x).const_mul (s^i)),?_⟩
  have t := HasDerivAt.fun_sum (u := range n)
    (fun i _ => (monD (2*i+1) x).const_mul (s^(i+1)))
  have e : EvenSection s (n+1) = fun y => (∑ i ∈ range n, s^(i+1)*mon (2*i+1+1) y)+1 := by
    ext y
    rw [EvenSection,p259_l30,Finset.sum_range_succ']
    simp [Nat.mul_succ,mon,add_assoc]
  rw [e,OddSection,p259_l39,Finset.mul_sum]
  simpa only [pow_succ',mul_assoc] using t.add_const 1
abbrev ParitySectionDerivatives := @p259_l28

lemma evenC (s : ℝ) (n : ℕ) : Continuous (EvenSection s n) := by
  unfold EvenSection p259_l30 mon; fun_prop
lemma oddC (s : ℝ) (n : ℕ) : Continuous (OddSection s n) := by
  unfold OddSection p259_l39 mon; fun_prop

theorem p259_l23 (s : ℝ) (n : ℕ) (a b : ℝ) :
    Continuous (EvenSection s n) ∧ Continuous (OddSection s n) ∧
    Oriented (EvenSection s n) a b ∧ Oriented (OddSection s n) a b :=
  ⟨evenC s n,oddC s n,orientedC (evenC s n) _ _,orientedC (oddC s n) _ _⟩
abbrev ParitySectionIntegrability := @p259_l23

lemma sectionIntegral (s : ℝ) (n : ℕ) (p : 1 ≤ n) (x : ℝ) :
    EvenSection s 1 x = 1 ∧ OddSection s 1 x = x ∧
    OddSection s n x = J (EvenSection s n) 0 x ∧
    EvenSection s (n+1) x = 1+s*J (OddSection s n) 0 x := by
  refine ⟨by simp [EvenSection,p259_l30,mon],by simp [OddSection,p259_l39,mon],?_,?_⟩
  · rw [primitive (fun y => (p259_l28 s n y).1) (evenC s n),(sectionZero s n p).2,sub_zero]
  have e := primitive (u := EvenSection s (n+1)) (v := fun y => s*OddSection s n y)
    (fun y => (p259_l28 s n y).2) (continuous_const.mul (oddC s n)) 0 x
  rw [(sectionZero s (n+1) (by omega)).1,J,intervalIntegral.integral_const_mul] at e
  unfold J; linarith

abbrev Cn := EvenSection (-1)
abbrev Sn := OddSection (-1)
theorem p259_l15 (p : 1 ≤ n) (x : ℝ) :
    Cn 1 x = 1 ∧ Sn 1 x = x ∧ Sn n x = J (Cn n) 0 x ∧
    Cn (n+1) x = 1-J (Sn n) 0 x := by
  simpa [Cn,Sn,sub_eq_add_neg] using sectionIntegral (-1) n p x
abbrev CircularSectionsByIntegration := @p259_l15

theorem p259_l41 (hs : |s| = 1) (p : 0 < A) (q : |x| ≤ A) (l : 2*A < n) (h : n < m) :
    let r := (A/(2*n:ℝ))^2
    r < 1/16 ∧
    |EvenSection s m x-EvenSection s n x| ≤ mon (2*n) A * ∑ i ∈ range (m-n), r^i ∧
    mon (2*n) A * (∑ i ∈ range (m-n), r^i) < mon (2*n) A * (16/15) := by
  have N : (0:ℝ) < n := by linarith
  have t : A/(2*n:ℝ) < 1/4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have u : 0 < A/(2*n:ℝ) := by positivity
  have r : (A/(2*n:ℝ))^2 < 1/16 := by nlinarith
  refine ⟨r,?_,mul_lt_mul_of_pos_left ((geomPartial_lt (pow_pos u 2) (by linarith) _).trans ?_)
    (by unfold mon; positivity)⟩
  · have B (i : ℕ) (_ : n ≤ i) : |s^i*mon (2*i) x| ≤ mon (2*i) A := by
      rw [abs_mul,abs_pow,hs,one_pow,one_mul]; exact monBound q _
    have step (i : ℕ) (hi : n ≤ i) :
        mon (2*(i+1)) A ≤ mon (2*i) A*(A/(2*n:ℝ))^2 := by
      have z : (n:ℝ) ≤ i := by exact_mod_cast hi
      rw [show 2*(i+1) = 2*i+1+1 by omega,monStep,monStep (2*i),mul_assoc,sq]
      apply mul_le_mul_of_nonneg_left _ (by unfold mon; positivity)
      push_cast
      exact mul_le_mul (div_le_div_of_nonneg_left p.le (by positivity) (by linarith))
        (div_le_div_of_nonneg_left p.le (by positivity) (by linarith)) (by positivity) u.le
    simpa only [EvenSection,p259_l30,show n + (m-n) = m by omega] using
      geometricTail (u := fun i => s^i*mon (2*i) x) (v := fun i => mon (2*i) A)
        n (m-n) (sq_nonneg (A/(2*n:ℝ))) B step
  rw [inv_eq_one_div,div_lt_iff₀ (by linarith)]; linarith
abbrev EvenSectionsGeometricTail := @p259_l41

lemma evenDiff (hs : |s| = 1) (p : 0 < A) (q : |x| ≤ A) (l : 2*A < n) (h : n < m) :
    |EvenSection s m x-EvenSection s n x| < mon (2*n) A * (16/15) :=
  (p259_l41 hs p q l h).2.1.trans_lt (p259_l41 hs p q l h).2.2

theorem p259_l74 (s : ℝ) (p : 1 ≤ n) (h : n ≤ m) (x : ℝ) :
    OddSection s m x-OddSection s n x =
      J (fun t => EvenSection s m t-EvenSection s n t) 0 x := by
  rw [(sectionIntegral s m (p.trans h) x).2.2.1,(sectionIntegral s n p x).2.2.1,
    J,J,J,intervalIntegral.integral_sub ((evenC s m).intervalIntegrable _ _)
    ((evenC s n).intervalIntegrable _ _)]
abbrev OddDifferenceAsIntegral := @p259_l74

theorem p260_l03 (hs : |s| = 1) (p : 0 < A) (q : |x| ≤ A) (l : 2*A < n) (h : n ≤ m) :
    |OddSection s m x-OddSection s n x| ≤ mon (2*n) A * (16/15) * A := by
  rcases h.eq_or_lt with rfl|h
  · rw [sub_self,abs_zero]; unfold mon; positivity
  have N : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  let f := fun t => EvenSection s m t-EvenSection s n t
  let M := mon (2*n) A * (16/15)
  have C : Continuous f := (evenC s m).sub (evenC s n)
  have B (a b : ℝ) (v : a < b) (j : Icc a b ⊆ Icc (-A) A) (w : b-a ≤ A) :
      |J f a b| ≤ M*A := by
    obtain ⟨_,u,r⟩ := theorem_7_3_15 v (theorem_7_2_6 v C.continuousOn)
    exact (u.trans (r M fun t ht => (evenDiff hs p (abs_le.mpr (j ht)) l h).le)).trans
      (mul_le_mul_of_nonneg_left w (by unfold M mon; positivity))
  rw [p259_l74 s N h.le]
  change |J f 0 x| ≤ M*A
  obtain ⟨a,b⟩ := abs_le.mp q
  rcases lt_trichotomy 0 x with z|z|z
  · exact B 0 x z (Icc_subset_Icc (by linarith) b) (by linarith)
  · subst x; rw [(definition_7_2_11 f 0 0).2,abs_zero]; unfold M mon; positivity
  rw [(definition_7_2_11 f x 0).1,abs_neg]
  exact B x 0 z (Icc_subset_Icc a p.le) (by linarith)
abbrev OddSectionsIntegratedTail := @p260_l03

lemma parityLimits {c d : ℝ → ℝ} (hs : |s| = 1) (p : 0 < A)
    (E : ∀ t, HasSum (fun i => s^i*mon (2*i) t) (c t))
    (O : ∀ t, HasSum (fun i => s^i*mon (2*i+1) t) (d t)) :
    UniformLimit (EvenSection s) c (Icc (-A) A) ∧ UniformLimit (OddSection s) d (Icc (-A) A) ∧
    Pointwise (EvenSection s) c univ ∧ Pointwise (OddSection s) d univ := by
  have u : Summable (fun i => mon (2*i) A) := (Real.hasSum_cosh A).summable
  have v : Summable (fun i => mon (2*i+1) A) := (Real.hasSum_sinh A).summable
  refine ⟨?_,?_,fun x _ => (E x).tendsto_sum_nat,fun x _ => (O x).tendsto_sum_nat⟩
  · have e := tendstoUniformlyOn_tsum_nat (f := fun i t => s^i*mon (2*i) t) u
      (s := Icc (-A) A) (fun i t ht => by
        rw [Real.norm_eq_abs,abs_mul,abs_pow,hs,one_pow,one_mul]; exact monBound (abs_le.mpr ht) _)
    simp_rw [fun t => (E t).tsum_eq] at e
    exact e
  have e := tendstoUniformlyOn_tsum_nat (f := fun i t => s^i*mon (2*i+1) t) v
    (s := Icc (-A) A) (fun i t ht => by
      rw [Real.norm_eq_abs,abs_mul,abs_pow,hs,one_pow,one_mul]; exact monBound (abs_le.mpr ht) _)
  simp_rw [fun t => (O t).tsum_eq] at e
  exact e

theorem p259_l54 (p : 0 < A) :
    Lim (fun n => mon (2*n) A) 0 ∧ UniformLimit Cn cos (Icc (-A) A) ∧
    Pointwise Cn cos univ ∧ Continuous cos ∧ cos 0 = 1 := by
  have t := parityLimits (s := -1) (c := cos) (d := sin) (by norm_num) p
    (fun x => by simpa only [mon,← mul_div_assoc] using Real.hasSum_cos x)
    (fun x => by simpa only [mon,← mul_div_assoc] using Real.hasSum_sin x)
  exact ⟨(Real.hasSum_cosh A).summable.tendsto_atTop_zero,t.1,t.2.2.1,continuous_cos,cos_zero⟩
abbrev CosineLimitAndInitialValue := @p259_l54

theorem p260_l07 (p : 0 < A) : UniformLimit Sn sin (Icc (-A) A) ∧
    Pointwise Sn sin univ ∧ Continuous sin ∧ sin 0 = 0 := by
  have t := parityLimits (s := -1) (c := cos) (d := sin) (by norm_num) p
    (fun x => by simpa only [mon,← mul_div_assoc] using Real.hasSum_cos x)
    (fun x => by simpa only [mon,← mul_div_assoc] using Real.hasSum_sin x)
  exact ⟨t.2.1,t.2.2.2,continuous_sin,sin_zero⟩
abbrev SineLimitAndInitialValue := @p260_l07

theorem p260_l16 (p : 0 < A) :
    UniformLimit (fun n => deriv (Cn n)) (fun x => -sin x) (Icc (-A) A) ∧
    UniformLimit (fun n => deriv (Sn n)) cos (Icc (-A) A) := by
  constructor
  · apply p241_l60.mpr
    intro ε t
    obtain ⟨k,q,r⟩ := p241_l60.mp (p260_l07 p).1 ε t
    refine ⟨k+1,by omega,fun n h x hx => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [Cn,(p259_l28 (-1) n x).2.deriv,neg_one_mul,neg_sub_neg,abs_sub_comm]
      exact r n (by omega) x hx
  have e : (fun n => deriv (Sn n)) = Cn :=
    funext fun n => funext fun t => (p259_l28 (-1) n t).1.deriv
  rw [e]; exact (p259_l54 p).2.1
abbrev CircularDerivativeLimits := @p260_l16

end
end Bartle.RealAnalysis.Chapter08
