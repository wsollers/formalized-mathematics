import Lebl.BasicAnalysis1.Chapter01.RealExercises
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IsLUB

/-! Exercise 1.2.17. Identify both of the source constructions with real
powers before transferring inequalities to them. -/

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

def p035_l32 (x : ℝ) (p : ℤ) (q : ℕ) := (x ^ (q : ℝ)⁻¹) ^ p
abbrev PowerByFraction := p035_l32

variable {x y z : ℝ}

theorem p035_l35 (hx : 0 < x) (p : ℤ) (q : ℕ) :
    PowerByFraction x p q = x ^ (((p : ℚ) / q : ℚ) : ℝ) := by
  rw [PowerByFraction, p035_l32, ← Real.rpow_mul_intCast hx.le, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv, mul_comm]
abbrev FractionPowerBridge := @p035_l35

theorem exercise_1_2_17_a (hx : 0 < x) (p m : ℤ) {q k : ℕ} (_hq : 0 < q) (_hk : 0 < k)
    (h : (p : ℚ) / q = (m : ℚ) / k) :
    PowerByFraction x p q = PowerByFraction x m k := by
  rw [p035_l35 hx, p035_l35 hx, h]
abbrev FractionPowerIndependent := @exercise_1_2_17_a

theorem exercise_1_2_17_b (hx : 0 < x) (hy : 0 < y) (r : ℚ) :
    (0 < r → (x < y ↔ x ^ (r : ℝ) < y ^ (r : ℝ))) ∧
    (r < 0 → (x < y ↔ y ^ (r : ℝ) < x ^ (r : ℝ))) :=
  ⟨fun hr => (Real.rpow_lt_rpow_iff hx.le hy.le (by exact_mod_cast hr : (0 : ℝ) < r)).symm,
    fun hr => (Real.rpow_lt_rpow_iff_of_neg hy hx (by exact_mod_cast hr : (r : ℝ) < 0)).symm⟩
abbrev RationalPowerBaseOrder := @exercise_1_2_17_b

theorem p035_l43 (r s : ℚ) :
    ∃ (p m : ℤ) (q : ℕ), 0 < q ∧ r = (p : ℚ) / q ∧ s = (m : ℚ) / q := by
  have hr := r.den_pos
  have hs := s.den_pos
  refine ⟨r.num * s.den, s.num * r.den, r.den * s.den, by positivity, ?_, ?_⟩
  · calc
      r = (r.num : ℚ) / r.den := (Rat.num_div_den _).symm
      _ = _ := by push_cast; field_simp
  · calc
      s = (s.num : ℚ) / s.den := (Rat.num_div_den _).symm
      _ = _ := by push_cast; field_simp
abbrev CommonExponentDenominator := p035_l43

theorem exercise_1_2_17_c {r s : ℚ} (hrs : r < s) (x : ℝ) :
    (1 < x → x ^ (r : ℝ) < x ^ (s : ℝ)) ∧
    (0 < x → x < 1 → x ^ (s : ℝ) < x ^ (r : ℝ)) := by
  obtain ⟨p, m, q, hq, rfl, rfl⟩ := p035_l43 r s
  have hpm := (div_lt_div_iff_of_pos_right (show (0 : ℚ) < q by positivity)).mp hrs
  have h : (((p : ℚ) / q : ℚ) : ℝ) < (((m : ℚ) / q : ℚ) : ℝ) := by
    exact_mod_cast div_lt_div_of_pos_right hpm (show (0 : ℚ) < q by positivity)
  exact ⟨fun h₁ => Real.rpow_lt_rpow_of_exponent_lt h₁ h,
    fun h₀ h₁ => Real.rpow_lt_rpow_of_exponent_gt h₀ h₁ h⟩
abbrev RationalPowerExponentOrder := @exercise_1_2_17_c

def exponentSection (z : ℝ) := (Rat.cast : ℚ → ℝ) '' {q : ℚ | (q : ℝ) ≤ z}
def powerSection (x z : ℝ) := (fun t : ℝ => x ^ t) '' exponentSection z

def p035_l44 (x z : ℝ) :=
  if 1 < x then sSup (powerSection x z) else if x = 1 then 1 else sInf (powerSection x z)
abbrev PowerByRationalCut := p035_l44

theorem p035_l45 (hx : 0 < x) (z : ℝ) :
    (1 < x → IsLUB (powerSection x z) (x ^ z)) ∧
    (x < 1 → IsGLB (powerSection x z) (x ^ z)) ∧ PowerByRationalCut x z = x ^ z := by
  have h : IsLUB (exponentSection z) z := by
    constructor
    · rintro _ ⟨q, hq, rfl⟩
      exact hq
    · intro b hb
      apply (exercise_1_2_15_a z).2
      rintro _ ⟨q, hq, rfl⟩
      exact hb ⟨q, (show (q : ℝ) < z from hq).le, rfl⟩
  have hn : (powerSection x z).Nonempty := h.nonempty.image _
  have cl : x ^ z ∈ closure (powerSection x z) :=
    image_closure_subset_closure_image (Real.continuous_const_rpow hx.ne')
      ⟨z, h.mem_closure h.nonempty, rfl⟩
  have hu (hx' : 1 < x) : IsLUB (powerSection x z) (x ^ z) := by
    apply isLUB_of_mem_closure _ cl
    rintro _ ⟨t, ht, rfl⟩
    exact Real.rpow_le_rpow_of_exponent_le hx'.le (h.1 ht)
  have hl (hx' : x < 1) : IsGLB (powerSection x z) (x ^ z) := by
    apply isGLB_of_mem_closure _ cl
    rintro _ ⟨t, ht, rfl⟩
    exact Real.rpow_le_rpow_of_exponent_ge hx hx'.le (h.1 ht)
  refine ⟨hu, hl, ?_⟩
  rcases lt_trichotomy x 1 with h₁ | rfl | h₁
  · simpa [PowerByRationalCut, p035_l44, h₁.not_gt, h₁.ne] using (hl h₁).csInf_eq hn
  · simp [PowerByRationalCut, p035_l44]
  · simpa [PowerByRationalCut, p035_l44, h₁] using (hu h₁).csSup_eq hn
abbrev CutPowerBridge := @p035_l45

theorem exercise_1_2_17_d (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    (0 < z → (x < y ↔ PowerByRationalCut x z < PowerByRationalCut y z)) ∧
    (z < 0 → (x < y ↔ PowerByRationalCut y z < PowerByRationalCut x z)) := by
  rw [(p035_l45 hx z).2.2, (p035_l45 hy z).2.2]
  exact ⟨fun hz => (Real.rpow_lt_rpow_iff hx.le hy.le hz).symm,
    fun hz => (Real.rpow_lt_rpow_iff_of_neg hy hx hz).symm⟩
abbrev CutPowerBaseOrder := @exercise_1_2_17_d

theorem p035_l51 (hx : 0 < x) (z : ℝ) :
    PowerByRationalCut x z = Real.exp (z * Real.log x) := by
  rw [(p035_l45 hx z).2.2, Real.rpow_def_of_pos hx, mul_comm]
abbrev PowerExponentialFormula := @p035_l51

end Lebl.BasicAnalysis1.Chapter01
