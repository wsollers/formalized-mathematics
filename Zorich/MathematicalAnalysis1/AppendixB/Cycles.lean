import Zorich.MathematicalAnalysis1.AppendixB.Residual
import Zorich.MathematicalAnalysis1.AppendixB.Iteration
import Zorich.MathematicalAnalysis1.AppendixB.Tangents

namespace Zorich.MathematicalAnalysis1.AppendixB
noncomputable section
open Function Filter Topology Set
open scoped NNReal

theorem p589_l27 (f : ℝ → ℝ) (x : ℝ) (hd : deriv f x ≠ 0) :
    NewtonStep f = ResidualStep f (fun y => 1 / deriv f y) ∧
      (f x = 0 ↔ IsFixedPt (NewtonStep f) x) := by
  have e : NewtonStep f = ResidualStep f (fun y => 1 / deriv f y) := by
    funext y
    simp [NewtonStep, p588_l45, ResidualStep, p587_l07, div_eq_mul_inv, mul_comm]
  exact ⟨e, by rw [e]; exact p587_l09 _ _ _ (one_div_ne_zero hd)⟩
abbrev NewtonIsInverseSlopeResidual := @p589_l27

private theorem swapPrecludesContraction {g : ℝ → ℝ}
    (hm : MapsTo g (Icc (-1) 1) (Icc (-1) 1)) (a : g (-1) = 1) (b : g 1 = -1) :
    ¬ ∃ q : ℝ≥0, ContractingWith q (hm.restrict g _ _) := by
  rw [p587_l12]
  rintro ⟨q, _, hq, bound⟩
  have h := bound ⟨-1, by norm_num⟩ ⟨1, by norm_num⟩
  change |g (-1) - g 1| ≤ q * |(-1:ℝ) - 1| at h
  rw [a,b] at h
  norm_num at h
  <;> linarith

theorem p589_l33 :
    let g := ResidualStep (fun t : ℝ => t) (fun _ => 2)
    ∃ hm : MapsTo g (Icc (-1) 1) (Icc (-1) 1),
      ¬ ∃ q : ℝ≥0, ContractingWith q (hm.restrict g _ _) := by
  intro g
  have e (t) : g t = -t := by change t - 2*t = -t; ring
  have hm : MapsTo g (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    rw [e]
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨hm, swapPrecludesContraction hm (by rw [e]; norm_num) (e 1)⟩
abbrev ResidualReflectionIsNotContracting := @p589_l33

-- No pole or loss of domain is needed to defeat Newton convergence.
theorem p589_l35 :
    let f := fun t : ℝ => t - t^3/5
    let g := NewtonStep f
    Differentiable ℝ f ∧ f 0 = 0 ∧ (∀ t ∈ Icc (-1:ℝ) 1, 0 < deriv f t) ∧
      g (-1) = 1 ∧ g 1 = -1 ∧
      ∃ hm : MapsTo g (Icc (-1) 1) (Icc (-1) 1),
        ¬ ∃ q : ℝ≥0, ContractingWith q (hm.restrict g _ _) := by
  intro f g
  have d (t) : HasDerivAt f (1 - 3*t^2/5) t := by
    simpa [f, Pi.sub_def] using (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 5)
  have bound (t) (ht : t ∈ Icc (-1:ℝ) 1) : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have den (t) (ht : t ∈ Icc (-1:ℝ) 1) : 2 ≤ 5 - 3*t^2 := by linarith [bound t ht]
  have pos (t) (ht : t ∈ Icc (-1:ℝ) 1) : 0 < deriv f t := by
    rw [(d t).deriv]
    linarith [den t ht]
  have step (t) (ht : t ∈ Icc (-1:ℝ) 1) : g t = -(2*t^3)/(5-3*t^2) := by
    have h : 0 < 5-3*t^2 := by linarith [den t ht]
    have h' : 0 < 1-3*t^2/5 := by linarith
    change t - f t / deriv f t = _
    rw [(d t).deriv]
    dsimp only [f]
    apply (eq_div_iff h.ne').mpr
    rw [sub_mul,show 5-3*t^2 = (1-3*t^2/5)*5 by ring,
      ← mul_assoc ((t - t^3/5)/(1-3*t^2/5)), div_mul_cancel₀ _ h'.ne']
    ring
  have a : g (-1) = 1 := by rw [step (-1) (by norm_num)]; norm_num
  have b : g 1 = -1 := by rw [step 1 (by norm_num)]; norm_num
  have hm : MapsTo g (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    have h : 0 < 5-3*t^2 := by linarith [den t ht]
    have h3 : |t|^3 ≤ 1 := pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht)
    change -1 ≤ g t ∧ g t ≤ 1
    apply abs_le.mp
    rw [step t ht, abs_div, abs_neg, abs_mul, abs_pow, abs_of_pos h,
      abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ h]
    linarith [den t ht]
  exact ⟨fun t => (d t).differentiableAt, by norm_num [f], pos, a, b,
    hm, swapPrecludesContraction hm a b⟩
abbrev RegularNewtonTwoCycle := @p589_l35

theorem p589_l37 :
    let g := NewtonStep (fun t : ℝ => t - t^3/5)
    ¬ ∃ y, Tendsto (fun n : ℕ => g^[n] 1) atTop (𝓝 y) := by
  intro g
  obtain ⟨_, _, _, a, b, _⟩ := p589_l35
  change g (-1) = 1 at a
  change g 1 = -1 at b
  let u := fun n : ℕ => g^[n] 1
  have recu (n : ℕ) : u (n+1) = g (u n) := iterate_succ_apply' _ _ _
  have alt (n : ℕ) : u n = 1 ∨ u n = -1 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [recu]
      rcases ih with h | h
      · exact Or.inr (by rw [h,b])
      · exact Or.inl (by rw [h,a])
  have gap (n : ℕ) : dist (u n) (u (n+1)) = 2 := by
    rw [recu, Real.dist_eq]
    rcases alt n with h | h
    · rw [h,b]; norm_num
    · rw [h,a]; norm_num
  rintro ⟨y, t⟩
  change Tendsto u atTop (𝓝 y) at t
  have lim := t.dist ((tendsto_add_atTop_iff_nat (f := u) 1).mpr t)
  simp only [gap, dist_self] at lim
  exact (by norm_num : (2:ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds lim)
abbrev NewtonOrbitCanDiverge := @p589_l37

end
end Zorich.MathematicalAnalysis1.AppendixB
