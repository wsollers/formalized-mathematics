import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-! A continuous function without a derivative anywhere. At the scale `2⁻ⁿ` the
slopes between neighbouring dyadic points are integers with the parity of `n`, so
they cannot converge. -/
namespace Trench.IntroductionToRealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Asymptotics

private def tooth (x : ℝ) := ‖(x : UnitAddCircle)‖
private def term (n : ℕ) (x : ℝ) := (1/2:ℝ)^n*tooth (2^n*x)
private def rough (x : ℝ) := ∑' n, term n x

private theorem termBound (n : ℕ) (x : ℝ) : ‖term n x‖ ≤ (1/2:ℝ)^n := by
  have h : tooth (2^n*x) ≤ 1 := by
    have := AddCircle.norm_le_half_period (1:ℝ) (x := ((2^n*x : ℝ) : UnitAddCircle)) one_ne_zero
    exact this.trans (by norm_num)
  rw [term,norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (show 0 ≤ tooth _ from norm_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) h

private theorem geometric : Summable (fun n : ℕ => (1/2:ℝ)^n) := summable_geometric_two

private theorem roughContinuous : Continuous rough :=
  continuous_tsum (fun _ => continuous_const.mul (continuous_norm.comp
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)))) geometric termBound

private theorem roughStep (x : ℝ) : rough x = tooth x+1/2*rough (2*x) := by
  rw [rough,(Summable.of_norm_bounded geometric fun n => termBound n x).tsum_eq_zero_add,
    rough,← tsum_mul_left]
  congr 1
  · simp [term]
  · exact tsum_congr fun n => by simp only [term,pow_succ,mul_assoc]; ring

private theorem parity (n : ℕ) (k : ℤ) : ∃ j : ℤ, 2^n*rough (k/2^n) = n*k+2*j := by
  induction n with
  | zero =>
    have z (n : ℕ) : term n k = 0 := by
      have : ((2^n*(k:ℝ) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨2^n*k,by simp⟩
      rw [term,tooth,this]; simp
    exact ⟨0,by simp [rough,z]⟩
  | succ n ih =>
    obtain ⟨j,e⟩ := ih
    have p : (0:ℝ) < 2^(n+1) := by positivity
    have t : 2^(n+1)*tooth (k/2^(n+1)) = |(k:ℝ)-2^(n+1)*round ((k:ℝ)/2^(n+1))| := by
      rw [tooth,UnitAddCircle.norm_eq]
      nth_rw 1 [← abs_of_pos p]
      rw [← abs_mul,mul_sub,mul_div_cancel₀ _ p.ne']
    have s : 2^(n+1)*rough (k/2^(n+1)) = 2^(n+1)*tooth (k/2^(n+1))+2^n*rough (k/2^n) := by
      rw [roughStep,show 2*((k:ℝ)/2^(n+1)) = k/2^n by field_simp; ring]; ring
    rw [s,t,e]
    rcases abs_choice ((k:ℝ)-2^(n+1)*round ((k:ℝ)/2^(n+1))) with h|h <;> rw [h]
    · exact ⟨j-2^n*round ((k:ℝ)/2^(n+1)),by push_cast; ring⟩
    · exact ⟨j-k+2^n*round ((k:ℝ)/2^(n+1)),by push_cast; ring⟩

theorem nowhereDifferentiable : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, ¬DifferentiableAt ℝ f x := by
  refine ⟨rough,roughContinuous,fun x h => ?_⟩
  have h := h.hasDerivAt.isLittleO
  generalize deriv rough x = d at h
  let w : ℕ → ℝ := fun n => (1/2)^n
  have p (n) : 0 < w n := by positivity
  have z : Tendsto w atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have near (u : ℕ → ℝ) (b : ∀ n, |u n-x| ≤ w n) :
      (fun n => rough (u n)-rough x-(u n-x)*d) =o[atTop] w := by
    have t : Tendsto u atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) b z)
    exact (h.comp_tendsto t).trans_isBigO (.of_bound 1 (Eventually.of_forall fun n => by
      simpa [abs_of_pos (p n)] using b n))
  let k : ℕ → ℤ := fun n => ⌊2^n*x⌋
  have c (n) : 2^n*w n = 1 := by simp [w]
  have q (n) (y : ℝ) : y/2^n = y*w n := by simp [w,div_eq_mul_inv]
  have l (n) := Int.floor_le (2^n*x)
  have r (n) := Int.lt_floor_add_one (2^n*x)
  have x' (n) : x = 2^n*x*w n := by linear_combination -x*c n
  have lo := near (fun n => (k n:ℝ)/2^n) fun n => by
    rw [q,abs_sub_comm,abs_of_nonneg] <;> nlinarith [l n,r n,p n,x' n]
  have hi := near (fun n => ((k n+1:ℤ):ℝ)/2^n) fun n => by
    rw [q,abs_of_nonneg] <;> push_cast <;> nlinarith [l n,r n,p n,x' n]
  have s := (hi.sub lo).tendsto_div_nhds_zero
  have D (n) : ∃ j : ℤ, (rough (((k n+1:ℤ):ℝ)/2^n)-rough x-(((k n+1:ℤ):ℝ)/2^n-x)*d-
      (rough (k n/2^n)-rough x-(k n/2^n-x)*d))/w n = n+2*j-d := by
    obtain ⟨i,a⟩ := parity n (k n)
    obtain ⟨j,b⟩ := parity n (k n+1)
    refine ⟨j-i,?_⟩
    rw [div_eq_iff (p n).ne',q,q]
    rw [q] at a b
    push_cast at a b ⊢
    linear_combination w n*b-w n*a-
      (rough (((k n:ℝ)+1)*w n)-rough (k n*w n))*c n
  choose j e using D
  have m := ((s.comp (tendsto_add_atTop_nat 1)).sub s).congr fun n => by
    simp only [Function.comp_apply]; rw [e,e]
  have v := (sub_zero (0:ℝ) ▸ m).abs
  obtain ⟨n,o⟩ := (v.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))).exists
  have i : |(1+2*(j (n+1)-j n):ℤ)| < 1 := by
    have q : ((1+2*(j (n+1)-j n) : ℤ) : ℝ) = (n+1:ℕ)+2*j (n+1)-d-(n+2*j n-d) := by push_cast; ring
    have : ((|(1+2*(j (n+1)-j n):ℤ)| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs,q]; exact o
    exact_mod_cast this
  have := Int.abs_lt_one_iff.mp i
  omega

end
end Trench.IntroductionToRealAnalysis.Chapter05
