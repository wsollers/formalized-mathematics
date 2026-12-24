import Tao.Analysis2.Chapter05.PeriodicNormLaws

/-! Exercise 5.2.3 (PDF 112–113). Use nonnegative triangular functions
of selectable width to realize arbitrarily small mean relative to the
maximum. Their four affine pieces have elementary Riemann integrals. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter04 Tao.Analysis1.Chapter11

structure TentFits (z r : ℝ) : Prop where
  positive : 0 < r
  left : r ≤ z
  right : z + r ≤ 1

variable {z r : ℝ}

def tent (z r x : ℝ) := max 0 (1 - |x-z|/r)

theorem tentBounds (h : TentFits z r) (x : ℝ) : 0 ≤ tent z r x ∧ tent z r x ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) h.positive.le))⟩

theorem tentPeak (z r : ℝ) : tent z r z = 1 := by simp [tent]

theorem tentOutside (h : TentFits z r) {x : ℝ} (hx : x ≤ z-r ∨ z+r ≤ x) :
    tent z r x = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  rw [le_div_iff₀ h.positive,one_mul]
  exact le_abs.mpr (by rcases hx with h|h <;> first | left; linarith | right; linarith)

theorem tentEndpoints (h : TentFits z r) : tent z r 0 = 0 ∧ tent z r 1 = 0 :=
  ⟨tentOutside h (.inl (sub_nonneg.mpr h.left)),tentOutside h (.inr h.right)⟩

private theorem affineArea (a b c d : ℝ) (h : a ≤ b) :
    RI (Icc a b) (fun t => c+d*t) (c*(b-a)+d*(b^2/2-a^2/2)) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y^2/2) x x := by
    simpa using ((hasDerivAt_pow 2 x).div_const 2)
  exact (RIcc h c).add ((primitiveIntegral h continuousOn_id (fun x _ => hd x)).scale d)

theorem tentArea (h : TentFits z r) : RI (Icc (0:ℝ) 1) (tent z r) r := by
  have hr := h.positive
  have ha := sub_nonneg.mpr h.left
  have hb := sub_le_self z hr.le
  have hc := le_add_of_nonneg_right (a := z) hr.le
  have hd := h.right
  have h₁ : RI (Icc 0 (z-r)) (tent z r) 0 := by
    have hu := RIcc ha 0
    rw [zero_mul] at hu
    exact hu.congr fun _ hx => (tentOutside h (.inl hx.2)).symm
  have h₂ : RI (Icc (z-r) z) (tent z r) (r/2) := by
    have hu := affineArea _ _ (1-z/r) (1/r) hb
    rw [show (1-z/r)*(z-(z-r))+(1/r)*(z^2/2-(z-r)^2/2) = r/2 by field_simp; ring] at hu
    apply hu.congr
    rintro x ⟨hl,hu⟩
    rw [tent,abs_of_nonpos (sub_nonpos.mpr hu),
      max_eq_right (sub_nonneg.mpr ((div_le_one hr).mpr (by linarith)))]
    ring
  have h₃ : RI (Icc z (z+r)) (tent z r) (r/2) := by
    have hu := affineArea _ _ (1+z/r) (-1/r) hc
    rw [show (1+z/r)*(z+r-z)+(-1/r)*((z+r)^2/2-z^2/2) = r/2 by field_simp; ring] at hu
    apply hu.congr
    rintro x ⟨hl,hu⟩
    rw [tent,abs_of_nonneg (sub_nonneg.mpr hl),
      max_eq_right (sub_nonneg.mpr ((div_le_one hr).mpr (by linarith)))]
    ring
  have h₄ : RI (Icc (z+r) 1) (tent z r) 0 := by
    have hu := RIcc hd 0
    rw [zero_mul] at hu
    exact hu.congr fun _ hx => (tentOutside h (.inr hx.1)).symm
  simpa only [zero_add,add_zero,add_halves] using
    (((h₁.append h₂ ha hb).append h₃ (ha.trans hb) hc).append h₄ ((ha.trans hb).trans hc) hd)

end

end Tao.Analysis2.Chapter05
