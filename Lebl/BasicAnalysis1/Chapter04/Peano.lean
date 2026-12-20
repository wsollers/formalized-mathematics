import Lebl.BasicAnalysis1.Chapter04.Taylor

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology
variable {I : Set ℝ} {f : ℝ → ℝ} {a b c x L : ℝ} {n k : ℕ}

theorem coefficientLimit (ord : I.OrdConnected) (hc : c ∈ I)
    (d : TimesDifferentiable (n+1) f I) :
    Limit I (fun x => Remainder f n I c x / (x-c)^(n+1)) c
      (iteratedDerivWithin (n+1) f I c / (n+1).factorial) := by
  induction n generalizing f with
  | zero =>
    simpa [Remainder,p172_l19] using
      (definition_4_1_1.mp ((firstD d) c hc).hasDerivWithinAt)
  | succ n ih =>
    have h := (ih (shiftD d)).div_const ((n:ℝ)+2)
    rw [iteratedDerivWithin_succ' (n := n+1),Nat.factorial_succ (n+1)]
    convert transferLimit h (fun _ m => lowerRatio n ord (firstD d) hc m) using 1
    push_cast
    field_simp
    ring

theorem p174_l49 (ord : I.OrdConnected) (hc : c ∈ I)
    (d : TimesDifferentiable (n+1) f I) :
    Limit I (fun x => Remainder f (n+1) I c x / (x-c)^(n+1)) c 0 := by
  let u := iteratedDerivWithin (n+1) f I c / ((n+1).factorial:ℝ)
  have h := (coefficientLimit ord hc d).sub (tendsto_const_nhds (x := u))
  rw [show iteratedDerivWithin (n+1) f I c / ((n+1).factorial:ℝ) - u = 0 by exact sub_self _] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x m
  have ne := sub_ne_zero.mpr (show x ≠ c from m.2)
  unfold Remainder p172_l19 u
  rw [taylorStep]
  field_simp
  ring
abbrev PeanoWithoutHighestContinuity := @p174_l49

theorem exercise_4_3_5 (ab : a < b) (hc : c ∈ Icc a b)
    (h : ContDiffOn ℝ (n+1 : ℕ) f (Icc a b)) :
    Limit (Icc a b) (fun x => Remainder f n (Icc a b) c x / (x-c)^n) c 0 := by
  have d := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (uniqueDiffOn_Icc ab)).mp h).2
  cases n with
  | zero =>
    simpa [Remainder,p172_l19] using
      (punctContinuous.mp (h.continuousOn c hc)).sub (tendsto_const_nhds (x := f c))
  | succ n => exact p174_l49 ordConnected_Icc hc (fun k hk => d k (by omega))
abbrev ClosedIntervalTaylorError := @exercise_4_3_5

theorem p171_l25 (h : |x-c| < 1) : Tendsto (fun n : ℕ => (x-c)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one h
abbrev HighPowersShrinkLocally := @p171_l25

theorem vanishingTaylor (h : ∀ k ≤ n, iteratedDerivWithin k f I c = 0) (x : ℝ) :
    taylorWithinEval f n I c x = 0 := by
  rw [definition_4_3_1]
  exact Finset.sum_eq_zero fun i m => by simp [h i (Nat.le_of_lt_succ (Finset.mem_range.mp m))]

theorem smallQuotient (t : Limit I (fun x => f x/(x-c)^(n+1)) c L) (hk : k ≤ n) :
    Limit I (fun x => f x/(x-c)^k) c 0 := by
  have u : Limit I (fun x => x-c) c 0 := by
    simpa using (show Limit I id c c from tendsto_id.mono_left nhdsWithin_le_nhds).sub
      (tendsto_const_nhds (x := c))
  have v := t.mul (u.pow (n+1-k))
  rw [zero_pow (by omega : n+1-k ≠ 0),mul_zero] at v
  refine v.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ne := sub_ne_zero.mpr (show x ≠ c from hx.2)
  rw [show (x-c)^(n+1) = (x-c)^k * (x-c)^(n+1-k) by rw [← pow_add]; congr 1; omega]
  field_simp

theorem exercise_4_3_6 (hc : c ∈ Ioo a b)
    (h : ContDiffOn ℝ (n+1 : ℕ) f (Icc a b)) :
    (∀ k ≤ n, iteratedDerivWithin k f (Icc a b) c = 0) ↔
    ∃ L, Limit (Icc a b) (fun x => f x / (x-c)^(n+1)) c L := by
  have ab := hc.1.trans hc.2
  have m := Ioo_subset_Icc_self hc
  have cl := clusterMono Ioo_subset_Icc_self (clusterIoo ab m)
  have d := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (uniqueDiffOn_Icc ab)).mp h).2
  constructor
  · intro z
    refine ⟨_, (coefficientLimit (n := n) ordConnected_Icc m d).congr'
      (Eventually.of_forall fun x => ?_)⟩
    simp only [Remainder,p172_l19,vanishingTaylor z,sub_zero]
  · rintro ⟨L,t⟩ k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have u := smallQuotient t hk
      cases k with
      | zero =>
        simp only [iteratedDerivWithin_zero]
        exact proposition_3_1_4 cl (punctContinuous.mp (h.continuousOn c m)) (by simpa using u)
      | succ k =>
        have z := vanishingTaylor (n := k) (f := f) (I := Icc a b) (c := c)
          (fun i hi => ih i (by omega) (by omega))
        have v := coefficientLimit (n := k) (f := f) ordConnected_Icc m
          (fun i hi => d i (by omega))
        have e := proposition_3_1_4 cl v (by simpa only [Remainder,p172_l19,z,sub_zero] using u)
        exact (div_eq_zero_iff.mp e).resolve_right (by positivity)
abbrev HighQuotientDetectsZeroJet := @exercise_4_3_6

open Polynomial in
theorem p171_l28 (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (c : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ x, p.eval x = taylorWithinEval f n I c x := by
  induction n with
  | zero => exact ⟨C (f c),by simp,fun x => by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,e⟩ := ih
    let r := iteratedDerivWithin (n+1) f I c / ((n+1).factorial:ℝ)
    refine ⟨p+C r*(X-C c)^(n+1), (natDegree_add_le ..).trans
      (max_le (by omega) ((natDegree_C_mul_le ..).trans (by simp [natDegree_pow]))),?_⟩
    intro x
    rw [taylorStep,← e]
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X,r]
abbrev TaylorPolynomialDegreeBound := p171_l28

theorem p171_l23_corrected (ord : I.OrdConnected) (hc : c ∈ I)
    (d : TimesDifferentiable (n+1) f I) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n+1 ∧
      Limit I (fun x => (f x - p.eval x)/(x-c)^(n+1)) c 0 := by
  obtain ⟨p,k,e⟩ := p171_l28 f (n+1) I c
  refine ⟨p,k,?_⟩
  simpa only [Remainder,p172_l19,e] using p174_l49 ord hc d
abbrev DegreeAtMostOrderApproximation := @p171_l23_corrected

open Polynomial in
private theorem positiveDegreeBounds (n : ℕ) (h : ContDiff ℝ (n+1 : ℕ) f) (c : ℝ) :
    ∃ P Q : Polynomial ℝ, P.natDegree = n+1 ∧ Q.natDegree = n+1 ∧
      ∃ ε > 0, (∀ x ∈ Icc c (c+ε), P.eval x ≤ f x ∧ f x ≤ Q.eval x) ∧
        ∃ coeff ≥ 0, ∀ x, Q.eval x - P.eval x = coeff * (x-c)^(n+1) := by
  obtain ⟨p,hp,e⟩ := p171_l28 f n univ c
  let D := iteratedDerivWithin (n+1) f univ c / ((n+1).factorial:ℝ)
  let B := |D|+1
  have pos : 0 < B := by unfold B; positivity
  let q := fun r => p+C r*(X-C c)^(n+1)
  have deg (r : ℝ) (hr : r ≠ 0) : (q r).natDegree = n+1 := by
    have t : (C r*(X-C c)^(n+1)).natDegree = n+1 := by rw [natDegree_C_mul hr]; simp
    exact (natDegree_add_eq_right_of_natDegree_lt (hp.trans_lt (by rw [t]; omega))).trans t
  have ev (r x : ℝ) : (q r).eval x = taylorWithinEval f n univ c x + r*(x-c)^(n+1) := by
    simp only [q,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X,e]
  have d := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    uniqueDiffOn_univ).mp h.contDiffOn).2
  have t := coefficientLimit (n := n) (f := f) ordConnected_univ (mem_univ c) d
  obtain ⟨δ,hδ,s⟩ := (definition_3_1_3 (clusterReal c)).mp t 1 zero_lt_one
  refine ⟨q (-B),q B,deg _ (neg_ne_zero.mpr pos.ne'),deg _ pos.ne',δ/2,half_pos hδ,?_,
    2*B,by positivity,fun x => by rw [ev,ev]; ring⟩
  intro x hx
  rw [ev,ev]
  rcases hx.1.eq_or_lt with eq|lt
  · subst x; simp
  have u := s (show x ∈ (univ : Set ℝ) \ {c} from ⟨mem_univ _,lt.ne'⟩)
    (by rw [abs_of_pos (sub_pos.mpr lt)]; linarith [hx.2])
  let w := Remainder f n univ c x / (x-c)^(n+1)
  have v : |w| ≤ B := by
    change |w-D| < 1 at u
    unfold B
    linarith [abs_sub_abs_le_abs_sub w D]
  have hpos := pow_pos (sub_pos.mpr lt) (n+1)
  obtain ⟨l,r⟩ := abs_le.mp v
  have low := (le_div_iff₀ hpos).mp l
  have high := (div_le_iff₀ hpos).mp r
  unfold Remainder p172_l19 at low high
  constructor <;> linarith

open Polynomial in
theorem exercise_4_3_4 (n : ℕ) (h : ContDiff ℝ n f) (c : ℝ) :
    ∃ P Q : Polynomial ℝ, P.degree = n ∧ Q.degree = n ∧
      ∃ ε > 0, (∀ x ∈ Icc c (c+ε), P.eval x ≤ f x ∧ f x ≤ Q.eval x) ∧
        ∃ coeff ≥ 0, ∀ x, Q.eval x - P.eval x = coeff * (x-c)^n := by
  cases n with
  | zero =>
    let B := |f c|+1
    have b : 0 < B := by unfold B; positivity
    obtain ⟨δ,p,k⟩ := Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := c))
      1 zero_lt_one
    refine ⟨C (-B),C B,by simpa using degree_C (neg_ne_zero.mpr b.ne'),
      by simpa using degree_C b.ne',δ/2,half_pos p,?_,2*B,by positivity,fun x => by simp; ring⟩
    intro x m
    have v := k (show dist x c < δ by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr m.1)]
      linarith [m.2])
    rw [Real.dist_eq] at v
    simp only [eval_C]
    exact abs_le.mp (show |f x| ≤ B by unfold B; linarith [abs_sub_abs_le_abs_sub (f x) (f c)])
  | succ n =>
    obtain ⟨P,Q,hP,hQ,r⟩ := positiveDegreeBounds n h c
    have deg (p : Polynomial ℝ) (hp : p.natDegree = n+1) : p.degree = ↑(n+1 : ℕ) := by
      rw [degree_eq_natDegree (show p ≠ 0 by intro e; simp [e] at hp),hp]
    exact ⟨P,Q,deg P hP,deg Q hQ,r⟩
abbrev EqualDegreeOneSidedPolynomialBounds := @exercise_4_3_4

end Lebl.BasicAnalysis1.Chapter04
