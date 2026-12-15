import Zorich.MathematicalAnalysis1.Chapter06.Semicircle
import Mathlib.Topology.Order.Monotone

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Real MeasureTheory intervalIntegral
variable {a b R : ℝ} {f : ℝ → ℝ}

-- 403:37-48 definition EllipticSecond | Incomplete and complete Legendre integrals, with the modulus rather than its square as argument.
def p403_l37 (k φ : ℝ) := ∫ t in (0:ℝ)..φ, √(1-k^2*sin t^2)
def ellipticE (k : ℝ) := p403_l37 k (π/2)

lemma four_quarters (g : ℝ → ℝ) (c : Continuous g)
    (u : ∀ t, g (π-t) = g t) (v : ∀ t, g (π+t) = g t) :
    (∫ t in (0:ℝ)..2*π, g t) = 4*∫ t in (0:ℝ)..(π/2), g t := by
  have p := integral_comp_sub_left (a := 0) (b := π/2) g π
  have q := integral_comp_add_left (a := 0) (b := π) g π
  simp only [u,sub_zero,show π-π/2 = π/2 by ring] at p
  simp only [v,add_zero,← two_mul] at q
  linarith [integral_add_adjacent_intervals (c.intervalIntegrable (μ := volume) 0 (π/2))
    (c.intervalIntegrable (μ := volume) (π/2) π),integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := volume) 0 π) (c.intervalIntegrable (μ := volume) π (2*π))]

-- 403:5-48 example EllipsePerimeter | (6.56) x=a sin t, y=b cos t; the eccentricity is nonnegative.
theorem example_6_4_4 (hb : 0 < b) (h : b ≤ a) :
    (∀ t, (a*sin t)^2/a^2+(b*cos t)^2/b^2 = 1) ∧
    planeLength (fun t => a*cos t) (fun t => -b*sin t) 0 (2*π) =
      4*a*ellipticE (√(1-b^2/a^2)) := by
  have ha := hb.trans_le h
  have n : 0 ≤ 1-b^2/a^2 := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  constructor
  · intro t; rw [mul_pow,mul_pow,mul_div_cancel_left₀ _ (by positivity),
      mul_div_cancel_left₀ _ (by positivity),sin_sq_add_cos_sq]
  let g := fun t => √(1-(1-b^2/a^2)*sin t^2)
  have E (t : ℝ) : √((a*cos t)^2+(-b*sin t)^2) = a*g t := by
    unfold g
    have E : (a*cos t)^2+(-b*sin t)^2 = a^2*(1-(1-b^2/a^2)*sin t^2) := by
      rw [mul_pow,show cos t^2 = 1-sin t^2 by linarith [sin_sq_add_cos_sq t]]
      field_simp <;> ring
    rw [E,sqrt_mul (sq_nonneg _),sqrt_sq ha.le]
  unfold planeLength ellipticE p403_l37
  simp only [E,sq_sqrt n,intervalIntegral.integral_const_mul]
  rw [four_quarters g (by unfold g; fun_prop) (by intro t; simp [g,sin_pi_sub])
    (by intro t; simp [g,sin_add])]
  unfold g; ring

-- 403:43-45 open p403_l43 | Non-elementarity for generic elliptic modulus needs a differential-algebraic proof. The circle k=0 is an elementary specialization, not covered by that reading.
-- 403:43-45 claim CircularModulus | The elementary specialization.
theorem p403_l43_circle (φ : ℝ) : p403_l37 0 φ = φ := by simp [p403_l37]

-- 403:49-57 definition CurvilinearRegion | Figure 6.2: include both vertical sides and the graph.
def p403_l49 (f : ℝ → ℝ) (a b : ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc 0 (f p.1)}

-- 404:4-19 claim TrapezoidArea | (6.57) Area is determined by additivity and the two enclosing rectangles.
theorem p404_l04 (h : Proper f a b) (u : ∀ x ∈ Icc a b, 0 ≤ f x)
    {S : ℝ → ℝ → ℝ} (k : definition_6_2_1 S a b) (w : Between S f a b) :
    S a b = ∫ t in a..b, f t ∧ ∀ x ∈ Icc a b, (x,0) ∈ p403_l49 f a b :=
  ⟨proposition_6_4_1 h k w,fun x hx => ⟨hx,le_rfl,u x hx⟩⟩

-- 404:20-49 example EllipseArea | Scale the quarter disk; a=b gives πR².
theorem example_6_4_5 (hb : 0 < b) (h : b ≤ a) :
    4*(∫ x in (0:ℝ)..a, √(b^2*(1-x^2/a^2))) = π*a*b := by
  have ha := hb.trans_le h
  have D := smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun x => √(b^2*(1-x^2/a^2))) a
  have E (t : ℝ) : √(b^2*(1-(a*t)^2/a^2)) = b*√(1-t^2) := by
    rw [mul_pow,mul_div_cancel_left₀ _ (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq hb.le]
  simp only [mul_zero,mul_one,smul_eq_mul,E,intervalIntegral.integral_const_mul] at D
  rw [← D,disk_segment (by norm_num) le_rfl zero_le_one]
  simp; ring

-- 404:40-46 open p404_l40 | The minus sign in the double-angle integrand is not a pointwise identity for cosine squared. Both integrals happen to coincide on this quadrant.
-- 404:40-46 counterexample DoubleAngleAtZero | Correct the sign before applying the primitive.
theorem p404_l40_obstruction : 2*cos 0^2 ≠ 1-cos (2*0) ∧
    ∀ x, 2*cos x^2 = 1+cos (2*x) := by
  refine ⟨by norm_num,fun x => ?_⟩; rw [cos_two_mul]; ring

-- 404:50-55 remark AlgebraicArea | Express positive and negative heights through |f| so both are proper without finiteness of the zero set.
theorem p404_l50 (h : Proper f a b) :
    (∫ x in a..b, f x) =
      (∫ x in a..b, max (f x) 0)-(∫ x in a..b, max (-f x) 0) := by
  have H := (bridge h).1
  have J := (bridge (proposition_6_1_4_c h)).1
  have p : (fun x => max (f x) 0) = fun x => (|f x|+f x)/2 := by
    ext x; rcases le_total 0 (f x) with k|k <;> simp [abs_of_nonneg,abs_of_nonpos,k,max_eq_left,
      max_eq_right] <;> linarith
  have q : (fun x => max (-f x) 0) = fun x => (|f x|-f x)/2 := by
    ext x; by_cases k : 0 ≤ f x
    · rw [abs_of_nonneg k,max_eq_right (neg_nonpos.mpr k)]; ring
    · rw [abs_of_nonpos (le_of_not_ge k),max_eq_left (by linarith)]; ring
  rw [p,q,intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_add J H,intervalIntegral.integral_sub J H]; ring

-- 404:57-405:28 claim RevolutionVolume | (6.58) Move πr² through the infimum and supremum using nonnegative radii.
theorem p404_l57 (h : Proper f a b) (u : ∀ x ∈ Icc a b, 0 ≤ f x)
    {V : ℝ → ℝ → ℝ} (k : definition_6_2_1 V a b)
    (w : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      V x y ∈ Icc (π*sInf (f '' Icc x y)^2*(y-x)) (π*sSup (f '' Icc x y)^2*(y-x))) :
    V a b = π*∫ t in a..b, f t^2 := by
  rw [← intervalIntegral.integral_const_mul]
  have P : Proper (fun t => π*f t^2) a b := by
    simpa [sq,Pi.smul_def,Pi.mul_def,smul_eq_mul] using proposition_6_1_4_b (proposition_6_1_4_e h h) π
  apply proposition_6_4_1 P k
  intro x hx y hy e
  let A := f '' Icc x y
  let G := fun r : ℝ => π*r^2
  obtain ⟨C,c⟩ := proposition_6_1_1 h
  have N : A.Nonempty := (nonempty_Icc.mpr e).image f
  have U : BddAbove A := ⟨C,by
    rintro _ ⟨t,ht,rfl⟩; exact (le_abs_self _).trans (c _ (Icc_subset_Icc hx.1 hy.2 ht))⟩
  have L : 0 ∈ lowerBounds A := by
    rintro _ ⟨t,ht,rfl⟩; exact u _ (Icc_subset_Icc hx.1 hy.2 ht)
  have M : MonotoneOn G A := fun r hr s _ le =>
    mul_le_mul_of_nonneg_left (by nlinarith [L hr]) pi_pos.le
  have H := w x hx y hy e
  change V x y ∈ Icc (G (sInf A)*(y-x)) (G (sSup A)*(y-x)) at H
  have D : Continuous G := by unfold G; fun_prop
  rw [M.map_csInf_of_continuousWithinAt D.continuousAt.continuousWithinAt N ⟨0,L⟩,
    M.map_csSup_of_continuousWithinAt D.continuousAt.continuousWithinAt N U] at H
  simpa only [A,image_image,G] using H

-- 405:29-41 example BallByRevolution | Square the profile only inside its diameter.
theorem example_6_4_6 (h : 0 ≤ R) :
    π*(∫ x in -R..R, (√(R^2-x^2))^2) = 4/3*π*R^3 := by
  have E : EqOn (fun x => (√(R^2-x^2))^2) (fun x => R^2-x^2) (uIcc (-R) R) := by
    rw [uIcc_of_le (neg_le_self h)]
    intro x hx
    exact sq_sqrt (by nlinarith [hx.1,hx.2])
  rw [integral_congr E,intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,
    integral_pow,smul_eq_mul]; norm_num; ring
abbrev EllipticSecond := @p403_l37
abbrev EllipsePerimeter := @example_6_4_4
abbrev CircularModulus := @p403_l43_circle
abbrev CurvilinearRegion := @p403_l49
abbrev TrapezoidArea := @p404_l04
abbrev EllipseArea := @example_6_4_5
abbrev DoubleAngleAtZero := @p404_l40_obstruction
abbrev AlgebraicArea := @p404_l50
abbrev RevolutionVolume := @p404_l57
abbrev BallByRevolution := @example_6_4_6
end
end Zorich.MathematicalAnalysis1.Chapter06
