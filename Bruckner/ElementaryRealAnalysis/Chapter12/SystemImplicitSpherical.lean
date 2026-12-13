import Bruckner.ElementaryRealAnalysis.Chapter12.SystemImplicitExamples
import Mathlib.Tactic.Positivity

/-! Exercise 12.6.8. The image really does put `z` on the left twice
and omit `sin φ` in the second equation. The printed problem still has
solutions: it ignores `x`. Below `p = (ρ, φ, θ)` in that order. We solve
both problems and give the uniqueness conditions for each choice of
principal angles. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Real Set

abbrev sysPrintedSpherical (_x y z : ℝ) (p : Rn 3) : Prop :=
  p 0 * sin (p 1) * cos (p 2) = z ∧ p 0 * sin (p 2) = y ∧ p 0 * cos (p 1) = z

abbrev sysSpherical (x y z : ℝ) (p : Rn 3) : Prop :=
  p 0 * sin (p 1) * cos (p 2) = x ∧ p 0 * sin (p 1) * sin (p 2) = y ∧
  p 0 * cos (p 1) = z

abbrev sysPrincipal (p : Rn 3) : Prop :=
  0 < p 0 ∧ 0 < p 0 * sin (p 1) ∧ p 1 ∈ Ioc (-π) π ∧ p 2 ∈ Ioc (-π) π

abbrev SphericalEquationsAsPrinted := sysPrintedSpherical
abbrev OrdinarySphericalEquations := sysSpherical
abbrev PrincipalSphericalParameters := sysPrincipal

theorem p789_l86_counterexample :
    sysSpherical 1 0 0 !₂[1, π / 2, 0] ∧ ¬ sysPrintedSpherical 1 0 0 !₂[1, π / 2, 0] ∧
    sysSpherical 0 0 1 !₂[1, 0, π / 2] ∧ (1 : ℝ) * sin (π / 2) ≠ 0 := by
  simp [sysSpherical, sysPrintedSpherical]

abbrev PrintedFirstCoordinateIsNotTheSphericalAbscissa := p789_l86_counterexample

private theorem principalArg (a b : ℝ) : Complex.arg ⟨a, b⟩ ∈ Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private theorem angleRecovery {r θ a b : ℝ} (hr : 0 < r) (ht : θ ∈ Ioc (-π) π)
    (ha : r * cos θ = a) (hb : r * sin θ = b) :
    √(a ^ 2 + b ^ 2) = r ∧ Complex.arg ⟨a, b⟩ = θ := by
  rw [← ha, ← hb]
  exact p781_l30 hr ht

private abbrev printedD (y z : ℝ) := √((y ^ 2 + √(y ^ 4 + 4 * z ^ 4)) / 2)

private theorem printedPolynomial (y z : ℝ) :
    printedD y z ^ 2 * (printedD y z ^ 2 - y ^ 2) = z ^ 4 := by
  have h := Real.sq_sqrt (show 0 ≤ y ^ 4 + 4 * z ^ 4 by positivity)
  unfold printedD
  rw [Real.sq_sqrt (show 0 ≤ (y ^ 2 + √(y ^ 4 + 4 * z ^ 4)) / 2 by positivity)]
  linear_combination h / 4

private theorem printedD_unique {y z d : ℝ} (hd : 0 < d)
    (he : d ^ 2 * (d ^ 2 - y ^ 2) = z ^ 4) : printedD y z = d := by
  have hn : 0 ≤ d ^ 2 - y ^ 2 :=
    nonneg_of_mul_nonneg_right (by rw [he]; positivity) (by positivity : 0 < d ^ 2)
  have hs : √(y ^ 4 + 4 * z ^ 4) = 2 * d ^ 2 - y ^ 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (show 0 ≤ y ^ 4 + 4 * z ^ 4 by positivity)
      (show 0 ≤ 2 * d ^ 2 - y ^ 2 by linarith [sq_nonneg d])).mpr
    linear_combination -4 * he
  unfold printedD
  rw [hs, show (y ^ 2 + (2 * d ^ 2 - y ^ 2)) / 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]

private theorem printedD_of_solution {x y z : ℝ} {p : Rn 3}
    (h : sysPrintedSpherical x y z p) (hp : sysPrincipal p) : printedD y z = p 0 * sin (p 1) := by
  let d := p 0 * sin (p 1)
  have he : p 0 ^ 2 = z ^ 2 + d ^ 2 := by
    rw [← h.2.2]
    unfold d
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have haux : d ^ 2 * (p 0 ^ 2 - y ^ 2) = z ^ 2 * p 0 ^ 2 := by
    rw [← h.2.1, ← h.1]
    change d ^ 2 * (p 0 ^ 2 - (p 0 * sin (p 2)) ^ 2) = (d * cos (p 2)) ^ 2 * p 0 ^ 2
    linear_combination -(d ^ 2 * p 0 ^ 2) * Real.sin_sq_add_cos_sq (p 2)
  apply printedD_unique hp.2.1
  change d ^ 2 * (d ^ 2 - y ^ 2) = z ^ 4
  linear_combination haux + (z ^ 2 - d ^ 2) * he

/-- `d = ρ sin φ` is found first. Then `(z,d)` and `(ρz/d,y)`
have the same radius, so their principal arguments supply the two angles. -/
theorem exercise_12_6_8_principal (x y z : ℝ) (hne : y ≠ 0 ∨ z ≠ 0) :
    ∃! p : Rn 3, sysPrintedSpherical x y z p ∧ sysPrincipal p := by
  let d := printedD y z
  let r := √(z ^ 2 + d ^ 2)
  let q := r * z / d
  have hd : 0 < d := by
    unfold d printedD
    rcases hne with h | h <;> positivity
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = z ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hq : q ^ 2 + y ^ 2 = r ^ 2 := by
    have hpoly : d ^ 2 * (d ^ 2 - y ^ 2) = z ^ 4 := printedPolynomial y z
    unfold q
    rw [div_pow, mul_pow, hr2]
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')]
    linear_combination -hpoly
  have hφ := example_12_46 z d
  have hθ := example_12_46 q y
  rw [hq, Real.sqrt_sq hr.le] at hθ
  let φ := Complex.arg ⟨z, d⟩
  let θ := Complex.arg ⟨q, y⟩
  have hs : r * sin φ = d := hφ.2
  have hcos : r * cos θ = q := hθ.1
  have hz : d * cos θ = z := by
    have ht := (eq_div_iff hd.ne').mp hcos
    apply mul_left_cancel₀ hr.ne'
    linear_combination ht
  refine ⟨!₂[r, φ, θ], ⟨⟨?_, hθ.2, hφ.1⟩, hr, ?_, principalArg _ _, principalArg _ _⟩, ?_⟩
  · change r * sin φ * cos θ = z
    rwa [hs]
  · change 0 < r * sin φ
    rwa [hs]
  rintro p ⟨h, hp⟩
  have hpd : d = p 0 * sin (p 1) := printedD_of_solution h hp
  have hpr := angleRecovery hp.1 hp.2.2.1 h.2.2 hpd.symm
  have hpr' : r = p 0 := hpr.1
  have hpq : p 0 * cos (p 2) = q := by
    unfold q
    rw [hpr', eq_div_iff hd.ne', hpd, ← h.1]
    ring
  have hpt := angleRecovery hp.1 hp.2.2.2 hpq h.2.1
  ext i
  fin_cases i
  · exact hpr.1.symm
  · exact hpr.2.symm
  · exact hpt.2.symm

abbrev UniquePrincipalBranchForThePrintedEquations := exercise_12_6_8_principal

theorem exercise_12_6_8 (x y z : ℝ) :
    (∃ p : Rn 3, sysPrintedSpherical x y z p) ∧
    (∀ p : Rn 3, sysPrintedSpherical x y z p →
      ∃ q : Rn 3, q ≠ p ∧ ∀ x' : ℝ, sysPrintedSpherical x' y z q) := by
  constructor
  · by_cases h : y ≠ 0 ∨ z ≠ 0
    · obtain ⟨p, hp, _⟩ := exercise_12_6_8_principal x y z h
      exact ⟨p, hp.1⟩
    push Not at h
    exact ⟨!₂[0, 0, 0], by simp [sysPrintedSpherical, h.1, h.2]⟩
  · intro p hp
    refine ⟨!₂[p 0, p 1, p 2 + 2 * π], ?_, fun _ => ?_⟩
    · intro h
      have he : p 2 + 2 * π = p 2 := congrArg (fun q : Rn 3 => q 2) h
      linarith [Real.two_pi_pos]
    · simpa [sysPrintedSpherical, Real.cos_add_two_pi, Real.sin_add_two_pi] using hp

abbrev PrintedSphericalSystemIsSolvableButNotGloballyUnique := exercise_12_6_8

theorem exercise_12_6_8_corrected (x y z : ℝ) :
    let d := √(x ^ 2 + y ^ 2)
    let p : Rn 3 := !₂[√(z ^ 2 + d ^ 2), Complex.arg ⟨z, d⟩, Complex.arg ⟨x, y⟩]
    sysSpherical x y z p ∧
      (x ≠ 0 ∨ y ≠ 0 → sysPrincipal p ∧
        ∀ q, sysSpherical x y z q → sysPrincipal q → q = p) ∧
      (x = 0 → y = 0 → ∀ θ, sysSpherical x y z !₂[p 0, p 1, θ]) := by
  let d := √(x ^ 2 + y ^ 2)
  let r := √(z ^ 2 + d ^ 2)
  let φ := Complex.arg ⟨z, d⟩
  let θ := Complex.arg ⟨x, y⟩
  have hφ := example_12_46 z d
  have hθ := example_12_46 x y
  have hd : r * sin φ = d := hφ.2
  refine ⟨⟨?_, ?_, hφ.1⟩, ?_, ?_⟩
  · change r * sin φ * cos θ = x
    rw [hd]
    exact hθ.1
  · change r * sin φ * sin θ = y
    rw [hd]
    exact hθ.2
  · intro hne
    have hdp : 0 < d := by
      unfold d
      rcases hne with h | h <;> positivity
    have hr : 0 < r := by unfold r; positivity
    refine ⟨⟨hr, hdp.trans_eq hd.symm, principalArg _ _, principalArg _ _⟩, ?_⟩
    intro q hq hqp
    have ha := angleRecovery hqp.2.1 hqp.2.2.2 hq.1 hq.2.1
    have hb := angleRecovery hqp.1 hqp.2.2.1 hq.2.2 ha.1.symm
    ext i
    fin_cases i
    · exact hb.1.symm
    · exact hb.2.symm
    · exact ha.2.symm
  · intro hx hy t
    have hd0 : d = 0 := by simp [d, hx, hy]
    refine ⟨?_, ?_, hφ.1⟩
    · change r * sin φ * cos t = x
      simp only [hd, hd0, zero_mul, hx]
    · change r * sin φ * sin t = y
      simp only [hd, hd0, zero_mul, hy]

abbrev StandardSphericalInverseAndPolarAxisAmbiguity := exercise_12_6_8_corrected

end Bruckner.ElementaryRealAnalysis.Chapter12
