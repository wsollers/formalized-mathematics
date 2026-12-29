import Tao.Analysis2.Chapter05.RootMeanSquare
import Tao.Analysis2.Chapter04.PowerSeriesIntegral
import Tao.Analysis2.Chapter05.TentParameters

/-! Exercise 5.2.3 (PDF 112–113). Use nonnegative triangular functions
of selectable width to realize arbitrarily small mean relative to the
maximum. Their four affine pieces have elementary Riemann integrals. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter03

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

private theorem affineArea (a b c d : ℝ) (ordered : a ≤ b) :
    RiemannArea (fun t => c + d * t) a b (c * (b-a) + d * (b^2/2-a^2/2)) := by
  have slope (x : ℝ) : HasDerivAt (fun y : ℝ => y^2/2) x x := by
    simpa using ((hasDerivAt_pow 2 x).div_const 2)
  have linear := Chapter04.areaByPrimitive ordered continuousOn_id (fun x _ => slope x)
  exact (RiemannArea.constant ordered c).add (linear.scale d)

/-- The two sloping sides each contribute half the radius. The
endpoints of the support may coincide with zero or one. -/
theorem tentArea (fits : TentFits z r) : RiemannArea (tent z r) 0 1 r := by
  have positive := fits.positive
  have left := sub_nonneg.mpr fits.left
  have rising := sub_le_self z positive.le
  have falling := le_add_of_nonneg_right (a := z) positive.le
  have right := fits.right
  have before : RiemannArea (tent z r) 0 (z-r) 0 :=
    (RiemannArea.zero left).congr fun _ hx => (tentOutside fits (.inl hx.2)).symm
  have ascent : RiemannArea (tent z r) (z-r) z (r/2) := by
    have area := affineArea _ _ (1-z/r) (1/r) rising
    rw [show (1-z/r)*(z-(z-r))+(1/r)*(z^2/2-(z-r)^2/2) = r/2 by field_simp; ring] at area
    apply area.congr
    rintro x ⟨lower, upper⟩
    rw [tent, abs_of_nonpos (sub_nonpos.mpr upper),
      max_eq_right (sub_nonneg.mpr ((div_le_one positive).mpr (by linarith)))]
    ring
  have descent : RiemannArea (tent z r) z (z+r) (r/2) := by
    have area := affineArea _ _ (1+z/r) (-1/r) falling
    rw [show (1+z/r)*(z+r-z)+(-1/r)*((z+r)^2/2-z^2/2) = r/2 by field_simp; ring] at area
    apply area.congr
    rintro x ⟨lower, upper⟩
    rw [tent, abs_of_nonneg (sub_nonneg.mpr lower),
      max_eq_right (sub_nonneg.mpr ((div_le_one positive).mpr (by linarith)))]
    ring
  have after : RiemannArea (tent z r) (z+r) 1 0 :=
    (RiemannArea.zero right).congr fun _ hx => (tentOutside fits (.inr hx.1)).symm
  have continuous : Continuous (tent z r) := by unfold tent; fun_prop
  have first := continuousComponentArea (left.trans rising) continuous
  have last := continuousComponentArea (falling.trans right) continuous
  have whole := continuousComponentArea zero_le_one continuous
  rw [← whole.sumAtCut first last, ← first.sumAtCut before ascent, ← last.sumAtCut descent after,
    zero_add, add_zero, add_halves] at whole
  exact whole

end

end Tao.Analysis2.Chapter05
