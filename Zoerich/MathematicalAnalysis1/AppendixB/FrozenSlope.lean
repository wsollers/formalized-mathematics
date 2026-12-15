import Zoerich.MathematicalAnalysis1.AppendixB.Residual
import Zoerich.MathematicalAnalysis1.AppendixB.Iteration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Zoerich.MathematicalAnalysis1.AppendixB
noncomputable section
open Function Filter Topology Set
open scoped NNReal

variable {f : ℝ → ℝ} {a b c q : ℝ}

-- B.3. The derivative bound controls distances; invariance is a separate premise.
theorem p589_l39 {g d : ℝ → ℝ} {S : Set ℝ} (hs : Convex ℝ S) (hm : MapsTo g S S)
    (h₀ : 0 ≤ q) (h₁ : q < 1) (hd : ∀ x ∈ S, HasDerivWithinAt g (d x) S x)
    (bound : ∀ x ∈ S, |d x| ≤ q) :
    ContractingWith ⟨q,h₀⟩ (hm.restrict g S S) := by
  refine ⟨h₁, lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  change dist (g x) (g y) ≤ q * dist (x:ℝ) (y:ℝ)
  have h (t) (ht : t ∈ S) : ‖d t‖ ≤ q := by rw [Real.norm_eq_abs]; exact bound t ht
  simpa only [dist_eq_norm] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd h y.property x.property
abbrev DerivativeBoundContractsInvariantInterval := @p589_l39

def p589_l42 (f : ℝ → ℝ) (c x : ℝ) := x - f x / deriv f c
abbrev FrozenStep := @p589_l42

theorem p589_l44 (hc : deriv f c ≠ 0) :
    FrozenStep f c = ResidualStep f (fun _ => 1 / deriv f c) ∧
      ∀ x, f x = 0 ↔ IsFixedPt (FrozenStep f c) x := by
  have e : FrozenStep f c = ResidualStep f (fun _ => 1 / deriv f c) := by
    funext x
    simp [FrozenStep, p589_l42, ResidualStep, p587_l07, div_eq_mul_inv, mul_comm]
  exact ⟨e, fun x => by rw [e]; exact p587_l09 _ _ x (one_div_ne_zero hc)⟩
abbrev FrozenInverseSlopeResidual := @p589_l44

theorem p589_l46 (hc : deriv f c ≠ 0) {x : ℝ} (hx : DifferentiableAt ℝ f x) :
    HasDerivAt (FrozenStep f c) (1 - deriv f x / deriv f c) x := by
  rw [(p589_l44 hc).1]
  simpa [ResidualStep, p587_l07, div_eq_mul_inv, mul_comm] using
    (hasDerivAt_id' x).sub (hx.hasDerivAt.div_const (deriv f c))
abbrev FrozenStepDerivative := @p589_l46

theorem p589_l47 (hc : deriv f c ≠ 0) (h : ContinuousAt (deriv f) c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (c-δ) (c+δ),
      HasDerivAt (FrozenStep f c) (1 - deriv f x / deriv f c) x ∧
        |1 - deriv f x / deriv f c| ≤ 1/2 := by
  have t : Tendsto (fun x => |1 - deriv f x / deriv f c|) (𝓝 c) (𝓝 0) := by
    simpa [div_self hc] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (h.tendsto.div_const (deriv f c))).abs
  have small : ∀ᶠ x in 𝓝 c, |1 - deriv f x / deriv f c| < 1/2 :=
    t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨ε/2, half_pos pos, ?_⟩
  intro x hx
  have bound : |1 - deriv f x / deriv f c| < 1/2 := sub (show x ∈ Metric.ball c ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2])
  have ne : deriv f x ≠ 0 := by
    intro e
    norm_num [e] at bound
  exact ⟨p589_l46 hc (differentiableAt_of_deriv_ne_zero ne), bound.le⟩
abbrev LocalFrozenSlopeBound := @p589_l47

theorem p589_l50 :
    let g := fun x : ℝ => x - 2
    ContinuousAt (deriv g) 0 ∧ deriv g 0 ≠ 0 ∧
      (∀ x, HasDerivAt (FrozenStep g 0) 0 x) ∧
      ¬ MapsTo (FrozenStep g 0) (Icc (-1) 1) (Icc (-1) 1) := by
  intro g
  have d (x) : HasDerivAt g 1 x := (hasDerivAt_id' x).sub_const 2
  have e : deriv g = fun _ => 1 := funext fun x => (d x).deriv
  have ne : deriv g 0 ≠ 0 := by rw [e]; norm_num
  refine ⟨by rw [e]; exact continuousAt_const, ne, fun x => ?_, ?_⟩
  · simpa [e] using p589_l46 ne (d x).differentiableAt
  · intro m
    have h := m (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
    unfold FrozenStep p589_l42 at h
    rw [e] at h
    norm_num [g] at h
abbrev ZeroSlopeNeedNotPreserveNeighbourhood := @p589_l50

-- An open interval can lose the only fixed point at its endpoint.
theorem p589_l51_obstruction :
    let g := fun x : ℝ => x + x^2
    let S := Ioo (0:ℝ) 2
    S ∈ 𝓝 (1:ℝ) ∧ ContinuousAt (deriv g) 1 ∧ deriv g 1 = 3 ∧
      MapsTo (FrozenStep g 1) S S ∧
      (∀ x ∈ S, HasDerivAt (FrozenStep g 1) (1 - deriv g x / deriv g 1) x ∧
        |1 - deriv g x / deriv g 1| ≤ 2/3) ∧ (2/3:ℝ) < 1 ∧
      ∀ x ∈ S, g x ≠ 0 ∧ ¬ IsFixedPt (FrozenStep g 1) x := by
  intro g S
  have d (x) : HasDerivAt g (1+2*x) x := by
    simpa [g] using (hasDerivAt_id' x).add (hasDerivAt_pow 2 x)
  have e : deriv g = fun x => 1+2*x := funext fun x => (d x).deriv
  have h1 : deriv g 1 = 3 := by rw [e]; norm_num
  have ne : deriv g 1 ≠ 0 := by rw [h1]; norm_num
  refine ⟨Ioo_mem_nhds (by norm_num) (by norm_num), by rw [e]; fun_prop, h1,
    ?_, ?_, by norm_num, ?_⟩
  · intro x hx
    have hx' : 0 < x ∧ x < 2 := hx
    unfold FrozenStep p589_l42
    rw [h1]
    dsimp only [g]
    constructor
    · nlinarith [mul_pos hx'.1 (sub_pos.mpr hx'.2)]
    · nlinarith [sq_nonneg (x-1)]
  · intro x hx
    refine ⟨p589_l46 ne (d x).differentiableAt, ?_⟩
    rw [h1, e, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx
    have nz : g x ≠ 0 := (add_pos_of_pos_of_nonneg hx.1 (sq_nonneg x)).ne'
    exact ⟨nz, fun p => nz (((p589_l44 ne).2 x).mpr p)⟩
abbrev InvariantOpenIntervalLosesRoot := @p589_l51_obstruction

theorem p589_l51_corrected (hc : deriv f c ≠ 0) (hab : a ≤ b)
    (hm : MapsTo (FrozenStep f c) (Icc a b) (Icc a b)) (h₀ : 0 ≤ q) (h₁ : q < 1)
    (hd : ∀ x ∈ Icc a b, HasDerivAt (FrozenStep f c) (1 - deriv f x / deriv f c) x ∧
      |1 - deriv f x / deriv f c| ≤ q) :
    ∃ p ∈ Icc a b, f p = 0 ∧ IsFixedPt (FrozenStep f c) p ∧
      (∀ y ∈ Icc a b, f y = 0 → y = p) ∧
      ∀ y ∈ Icc a b, Tendsto (fun n : ℕ => (FrozenStep f c)^[n] y) atTop (𝓝 p) := by
  let g := hm.restrict (FrozenStep f c) (Icc a b) (Icc a b)
  have h : ContractingWith ⟨q,h₀⟩ g := p589_l39 (d := fun x => 1 - deriv f x / deriv f c)
    (convex_Icc _ _) hm h₀ h₁ (fun x hx => (hd x hx).1.hasDerivWithinAt)
      (fun x hx => (hd x hx).2)
  obtain ⟨p, ⟨hp, _⟩, _⟩ := p587_l20 h ⟨a, le_rfl, hab⟩
  have fixed : IsFixedPt (FrozenStep f c) (p:ℝ) := congrArg Subtype.val hp.eq
  have roots := (p589_l44 hc).2
  refine ⟨p, p.property, (roots p).mpr fixed, fixed, ?_, ?_⟩
  · intro y hy zero
    have fy : IsFixedPt g ⟨y,hy⟩ := Subtype.ext ((roots y).mp zero)
    exact congrArg Subtype.val (h.fixedPoint_unique' fy hp)
  · intro y hy
    obtain ⟨z, ⟨hz, t⟩, _⟩ := p587_l20 h ⟨y,hy⟩
    rw [h.fixedPoint_unique' hz hp] at t
    simpa only [g, Function.comp_def, MapsTo.iterate_restrict, MapsTo.val_restrict_apply] using
      (continuous_subtype_val.tendsto p).comp t
abbrev FrozenIterationOnClosedInterval := @p589_l51_corrected

theorem p589_l53 (hc : deriv f c ≠ 0) (h : ContinuousAt (deriv f) c) :
    ∃ δ : ℝ, 0 < δ ∧
      let S := Icc (c-δ) (c+δ)
      MapsTo (FrozenStep f c) S S →
        ∃ p ∈ S, f p = 0 ∧ IsFixedPt (FrozenStep f c) p ∧
          (∀ y ∈ S, f y = 0 → y = p) ∧
          ∀ y ∈ S, Tendsto (fun n : ℕ => (FrozenStep f c)^[n] y) atTop (𝓝 p) := by
  obtain ⟨δ, hδ, bound⟩ := p589_l47 hc h
  refine ⟨δ, hδ, ?_⟩
  intro S hm
  exact p589_l51_corrected hc (by linarith : c-δ ≤ c+δ) hm
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) bound
abbrev LocalFrozenSlopeRoot := @p589_l53

end
end Zoerich.MathematicalAnalysis1.AppendixB
