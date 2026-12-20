import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Singularities
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Bornology Chapter02
open scoped Topology ContDiff
variable {p : ℂ} {U : Set ℂ} {f g : ℂ → ℂ} {k : ℕ}

theorem p122_l17 (a : AnalyticAt ℂ f p) (hk : 0 < k) :
    ZeroOfOrder f p k ↔ IsGreatest {n : ℕ | BoundedNear (fun z => f z / (z-p)^n) p} k := by
  have b (j : ℕ) : BoundedNear (fun z => f z / (z-p)^j) p ↔ j ≤ analyticOrderAt f p := by
    have d : Isolated (fun z => f z / (z-p)^j) p := by
      filter_upwards [self_mem_nhdsWithin,a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
        with z hz u
      exact u.differentiableAt.div ((differentiableAt_fun_id.sub_const p).pow j)
        (pow_ne_zero _ (sub_ne_zero.mpr hz))
    rw [boundedExtension d,natCast_le_analyticOrderAt a]
    constructor
    · rintro ⟨g,t,e⟩
      have A := (a.sub (((analyticAt_id.sub (analyticAt_const (v := p))).pow j).mul t))
      refine ⟨g,t,?_⟩
      apply Eventually.mono (A.frequently_zero_iff_eventually_zero.mp ?_) fun z hz =>
        sub_eq_zero.mp hz
      apply Eventually.frequently
      filter_upwards [e,self_mem_nhdsWithin] with z hz n
      exact sub_eq_zero.mpr ((div_eq_iff (pow_ne_zero j (sub_ne_zero.mpr n))).mp hz |>.trans
        (mul_comm _ _))
    rintro ⟨g,t,e⟩
    refine ⟨g,t,?_⟩
    filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz n
    exact (div_eq_iff (pow_ne_zero j (sub_ne_zero.mpr n))).mpr (hz.trans (mul_comm _ _))
  constructor
  · intro v
    refine ⟨(b k).mpr v.2.2.ge,fun j hj => ?_⟩
    exact_mod_cast ((b j).mp hj).trans v.2.2.le
  intro v
  refine ⟨hk,a,le_antisymm ?_ ((b k).mp v.1)⟩
  by_contra! l
  have t : (↑(k+1) : ℕ∞) ≤ analyticOrderAt f p := by
    cases e : analyticOrderAt f p with
    | top => exact le_top
    | coe n => rw [e] at l; exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast l : k < n)
  exact (Nat.not_succ_le_self k) (v.2 ((b _).mpr t))
abbrev GreatestBoundedQuotient := @p122_l17

theorem exercise_5_1_1 (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U) (hk : 0 < k) :
    ZeroOfOrder f p k ↔ ∃ r > 0, ball p r ⊆ U ∧ ∃ A > (0:ℝ), ∃ B > (0:ℝ),
      ∀ z ∈ ball p r, A*‖z-p‖^k ≤ ‖f z‖ ∧ ‖f z‖ ≤ B*‖z-p‖^k := by
  rw [p122_l17 (analytic o d p hp) hk]
  constructor
  · intro h
    obtain ⟨g,a,n,e⟩ := (factorIff o d hp).mp
      (((p122_l17 (analytic o d p hp) hk).mpr h).2.2)
    have m := norm_pos_iff.mpr n
    have c := (a p hp).continuousAt.norm
    obtain ⟨r,l,t⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem hp).and
      ((c.eventually (lt_mem_nhds (half_lt_self m))).and (c.eventually (gt_mem_nhds (lt_add_one _)))))
    refine ⟨r,l,fun _ j => (t j).1,_,half_pos m,_,add_pos m one_pos,fun z hz => ?_⟩
    rw [e z (t hz).1,norm_mul,norm_pow,mul_comm _ ‖g z‖]
    exact ⟨mul_le_mul_of_nonneg_right (t hz).2.1.le (by positivity),
      mul_le_mul_of_nonneg_right (t hz).2.2.le (by positivity)⟩
  rintro ⟨r,l,_,A,u,B,_,e⟩
  have m := (eventually_mem_set.mpr (ball_mem_nhds p l)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
  refine ⟨⟨B,?_⟩,?_⟩
  · filter_upwards [m,self_mem_nhdsWithin] with z hz n
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr n)) _)]
    exact (e _ hz).2
  rintro j ⟨C,b⟩
  by_contra! v
  have t : Tendsto (fun z => C*‖z-p‖^(j-k)) (𝓝 p) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_pos_of_lt v).ne'] using
      (show Continuous (fun z : ℂ => C*‖z-p‖^(j-k)) by fun_prop).tendsto p
  obtain ⟨z,hz,n,hc,ha⟩ := (m.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (b.and ((t.eventually (gt_mem_nhds u)).filter_mono nhdsWithin_le_nhds)))).exists
  have w := norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ p from n))
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos w _)] at hc
  have D := (e z hz).1.trans hc
  rw [← Nat.sub_add_cancel v.le,pow_add,← mul_assoc] at D
  exact (not_lt_of_ge (le_of_mul_le_mul_right D (pow_pos w _))) ha
abbrev TwoSidedPowerBounds := @exercise_5_1_1

open Polynomial in
theorem exercise_5_1_6_a :
    let F := fun x : ℝ => if x = 0 then 0 else Real.exp (-1/x^2)
    ContDiff ℝ ∞ F ∧ (∀ x, F x = 0 ↔ x = 0) ∧ ∀ n, iteratedDeriv n F 0 = 0 := by
  intro F
  have e : F = fun x => expNegInvGlue (x^2) := by
    ext x
    by_cases h : x = 0
    · simp [F,h]
    simp [F,h,expNegInvGlue,not_le.mpr (sq_pos_of_ne_zero h),div_eq_mul_inv]
  have d : ContDiff ℝ ∞ F := by rw [e]; fun_prop
  refine ⟨d,fun x => by by_cases h : x = 0 <;> simp [F,h,Real.exp_ne_zero],?_⟩
  let G := fun (P : ℝ[X]) (x : ℝ) => P.eval (x^2)⁻¹ * expNegInvGlue (x^2)
  have flat (n : ℕ) (P : ℝ[X]) : iteratedDeriv n (G P) 0 = 0 := by
    induction n using Nat.strong_induction_on generalizing P with
    | h n ih =>
      cases n with
      | zero => simp [G]
      | succ m =>
        let Q : ℝ[X] := Polynomial.X^2*(P-derivative P)
        have b : deriv (G P) = (G Q) * (fun x => 2*x) := by
          ext x
          simpa only [G,Q,Function.comp_apply,Pi.mul_apply,Function.comp_def,Pi.pow_apply,Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one] using!
            ((expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul P (x^2)).comp x
              ((hasDerivAt_id' x).pow 2)).deriv
        have c : ContDiff ℝ m (G Q) :=
          (expNegInvGlue.contDiff_polynomial_eval_inv_mul Q).comp (by fun_prop)
        rw [iteratedDeriv_succ',b,iteratedDeriv_mul c.contDiffAt (by fun_prop)]
        exact Finset.sum_eq_zero fun i h => by simp [ih i (Finset.mem_range.mp h) Q]
  rw [e]
  simpa [G] using fun n => flat n 1
abbrev RealFlatIsolatedZero := exercise_5_1_6_a

lemma derivativeOrder (v : ZeroOfOrder f p k) :
    analyticOrderAt (deriv f) p = ↑(k-1) := by
  apply (analyticOrderAt_deriv_eq_iff v.2.1 (zeroValue v)).mp
  rw [← Nat.cast_add_one,Nat.sub_add_cancel v.1,v.2.2]

theorem exercise_5_1_7 (a : AnalyticAt ℂ f p) (b : AnalyticAt ℂ g p)
    (v : f p = 0) (w : g p = 0) (u : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0)
    (t : ∀ᶠ z in 𝓝[≠] p, g z ≠ 0) :
    (∃ c, Tendsto (f/g) (𝓝[≠] p) (𝓝 c) ∧ Tendsto (deriv f / deriv g) (𝓝[≠] p) (𝓝 c)) ∨
    (Tendsto (f/g) (𝓝[≠] p) (cobounded ℂ) ∧
      Tendsto (deriv f / deriv g) (𝓝[≠] p) (cobounded ℂ)) := by
  obtain ⟨i,I⟩ := isolatedOrder a v u
  obtain ⟨j,J⟩ := isolatedOrder b w t
  have d := a.meromorphicAt.div b.meromorphicAt
  have D := a.deriv.meromorphicAt.div b.deriv.meromorphicAt
  have H : meromorphicOrderAt (f/g) p = ((i:ℤ)-j : ℤ) := by
    rw [meromorphicOrderAt_div a.meromorphicAt b.meromorphicAt,zeroSigned I,zeroSigned J]
    simp
  have K : meromorphicOrderAt (deriv f / deriv g) p = ((i:ℤ)-j : ℤ) := by
    rw [meromorphicOrderAt_div a.deriv.meromorphicAt b.deriv.meromorphicAt,
      a.deriv.meromorphicOrderAt_eq,b.deriv.meromorphicOrderAt_eq,derivativeOrder I,derivativeOrder J]
    change (↑(↑(i-1:ℕ):ℤ) : WithTop ℤ) - ↑(↑(j-1:ℕ):ℤ) = _
    change (↑(↑(i-1:ℕ) - ↑(j-1:ℕ) : ℤ) : WithTop ℤ) = _
    apply congrArg (fun t : ℤ => (t : WithTop ℤ))
    have := I.1; have hj := J.1; omega
  rcases lt_or_ge i j with h|h
  · right
    rw [tendsto_cobounded_iff_meromorphicOrderAt_neg d,
      tendsto_cobounded_iff_meromorphicOrderAt_neg D,H,K]
    have h' : ((↑((i:ℤ)-j)) : WithTop ℤ) < 0 := WithTop.coe_lt_coe.mpr (show (i:ℤ)-j < 0 by omega)
    exact ⟨h',h'⟩
  have N : 0 ≤ meromorphicOrderAt (f/g) p := by rw [H]; exact WithTop.coe_le_coe.mpr (show 0 ≤ (i:ℤ)-j by omega)
  obtain ⟨F,A,E⟩ := d.meromorphicOrderAt_nonneg_iff.mp N
  have L : f =ᶠ[𝓝 p] F*g := by
    refine (eventually_nhdsWithin_iff.mp (E.and t)).mono ?_
    intro z hz
    by_cases e : z = p
    · simp [e,w,v]
    exact (div_eq_iff (hz e).2).mp (hz e).1
  have Z : Tendsto (g / deriv g) (𝓝[≠] p) (𝓝 0) := by
    apply tendsto_zero_of_meromorphicOrderAt_pos
    rw [meromorphicOrderAt_div b.meromorphicAt b.deriv.meromorphicAt,zeroSigned J,
      b.deriv.meromorphicOrderAt_eq,derivativeOrder J]
    change 0 < (↑(j:ℤ) : WithTop ℤ) - ↑(↑(j-1:ℕ):ℤ)
    exact WithTop.coe_lt_coe.mpr (show 0 < (j:ℤ)-↑(j-1:ℕ) by have := J.1; omega)
  obtain ⟨G,B,C,R⟩ := b.deriv.analyticOrderAt_eq_natCast.mp (derivativeOrder J)
  have P := A.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
  have Q := A.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
  refine .inl ⟨F p,Q.congr' E.symm,?_⟩
  have S := (P.mul Z).add Q
  rw [mul_zero,zero_add] at S
  apply S.congr'
  filter_upwards [L.deriv.filter_mono nhdsWithin_le_nhds,
    A.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    b.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    R.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (B.continuousAt.eventually (isOpen_ne.mem_nhds C)).filter_mono nhdsWithin_le_nhds]
    with z hz az bz rz nz gz
  have ne : deriv g z ≠ 0 := by
    rw [rz,smul_eq_mul]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr nz)) gz
  simp only [Pi.div_apply,hz,deriv_mul az.differentiableAt bz.differentiableAt]
  field_simp

abbrev HolomorphicLHopital := @exercise_5_1_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
