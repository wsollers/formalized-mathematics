import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.CubicIteration

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Function

theorem exercise_5_24 {s : ℝ} (hs : 0 < s) :
    let f := fun t : ℝ => (t+s^2/t)/2
    let g := fun t : ℝ => (s^2+t)/(1+t)
    HasDerivAt f 0 s ∧ HasDerivAt g ((1-s)/(1+s)) s ∧
    |(1-s)/(1+s)| < 1 ∧
    (∀ x > 0, (f x = x ↔ x = s) ∧ (g x = x ↔ x = s) ∧
      f x-s = (x-s)^2/(2*x) ∧ g x-s = (1-s)/(1+x)*(x-s)) := by
  intro f g
  have I := hasDerivAt_id' s
  have C := hasDerivAt_const s (s^2)
  refine ⟨?_,?_,?_,fun t ht => ?_⟩
  · convert! (I.add (C.div I hs.ne')).div_const 2 using 1
    field_simp; ring
  · convert! ((I.const_add (s^2)).div (I.const_add 1) (by positivity)).congr_of_eventuallyEq
      (Filter.EventuallyEq.rfl) using 1
    field_simp; ring
  · rw [abs_div,abs_of_pos (by positivity : 0 < 1+s),div_lt_iff₀ (by positivity),abs_lt]
    constructor <;> linarith
  unfold f g
  refine ⟨⟨fun h => ?_,fun e => ?_⟩,⟨fun h => ?_,fun e => ?_⟩,?_,?_⟩
  · field_simp at h
    nlinarith
  · subst t; field_simp; ring
  · field_simp at h
    nlinarith
  · subst t; field_simp; ring
  · field_simp; ring
  field_simp; ring
noncomputable abbrev SquareRootFixedPointsAndLocalRates := @exercise_5_24

theorem exercise_5_24_convergence {s : ℝ} (hs : 0 < s) (hx : 0 < x) :
    let f := fun t : ℝ => (t+s^2/t)/2
    let g := fun t : ℝ => (s^2+t)/(1+t)
    let r := fun t : ℝ => (t-s)/(t+s)
    (∀ n : ℕ, r (f^[n] x) = (r x)^(2^n) ∧ r (g^[n] x) = ((1-s)/(1+s))^n*r x) ∧
      Tendsto (fun n => f^[n] x) atTop (𝓝 s) ∧ Tendsto (fun n => g^[n] x) atTop (𝓝 s) := by
  intro f g r
  have P (n : ℕ) : 0 < f^[n] x ∧ 0 < g^[n] x := by
    induction n with
    | zero => exact ⟨hx,hx⟩
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      obtain ⟨h,k⟩ := ih
      unfold f g at *
      constructor <;> positivity
  have E (n : ℕ) : r (f^[n] x) = (r x)^(2^n) ∧ r (g^[n] x) = ((1-s)/(1+s))^n*r x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',pow_succ 2,pow_mul,← ih.1,
        pow_succ' ((1-s)/(1+s)),mul_assoc,← ih.2]
      obtain ⟨h,k⟩ := P n
      constructor
      · generalize f^[n] x = y at h ⊢
        unfold r f
        field_simp
        ring
      generalize g^[n] x = y at k ⊢
      unfold r g
      field_simp
      ring
  have T (u : ℕ → ℝ) (p : ∀ n, 0 < u n) (L : Tendsto (fun n => r (u n)) atTop (𝓝 0)) :
      Tendsto u atTop (𝓝 s) := by
    have K := ((L.const_add 1).const_mul s).div (L.const_sub 1) (by norm_num)
    norm_num at K
    apply K.congr
    intro n
    have hp := p n
    unfold r
    simp only [Pi.div_apply]
    have h : 1-(u n-s)/(u n+s) ≠ 0 := by
      rw [sub_ne_zero,ne_eq,eq_div_iff (by positivity)]
      linarith
    field_simp
    ring_nf
    field_simp
  refine ⟨E,T _ (fun n => (P n).1) ?_,T _ (fun n => (P n).2) ?_⟩
  · have H : |r x| < 1 := by
      unfold r
      rw [abs_div,abs_of_pos (by positivity : 0 < x+s),
        div_lt_iff₀ (by positivity),abs_lt]
      constructor <;> linarith
    simp_rw [fun n => (E n).1]
    exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one H).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  simp_rw [fun n => (E n).2]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (exercise_5_24 hs).2.2.1).mul_const (r x)
noncomputable abbrev QuadraticAndGeometricSquareRootConvergence := @exercise_5_24_convergence

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
