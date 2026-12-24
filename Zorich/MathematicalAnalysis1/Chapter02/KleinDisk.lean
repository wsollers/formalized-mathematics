import Zorich.MathematicalAnalysis1.Chapter02.NeutralGeometry
import Mathlib.Analysis.Real.Sqrt

namespace Zorich.MathematicalAnalysis1.Chapter02.Tarski
noncomputable section
open Set

-- Klein coordinates on the open unit disk. Congruence is equality
-- of the normalized Lorentz products (coshes of hyperbolic distances).
def margin (x : Point) := 1 - x.1^2 - x.2^2
def scale (x : Point) := Real.sqrt (margin x)
def pairing (x y : Point) := 1 - x.1*y.1 - x.2*y.2
def hyperbolic (x y : Point) := pairing x y / (scale x * scale y)

def disk : Plane := ⟨{x | 0 < margin x}, hyperbolic⟩

namespace Disk

variable {a b c d : Point}

theorem scalePos (ha : a ∈ disk.points) : 0 < scale a := Real.sqrt_pos.mpr ha

theorem scaleSquare (ha : a ∈ disk.points) : scale a ^ 2 = margin a :=
  Real.sq_sqrt (le_of_lt (show 0 < margin a from ha))

theorem symmetric (a b : Point) : hyperbolic a b = hyperbolic b a := by
  have same : pairing a b = pairing b a := by unfold pairing; ring
  rw [hyperbolic, hyperbolic, same, mul_comm (scale a)]

theorem self (ha : a ∈ disk.points) : hyperbolic a a = 1 := by
  have same : pairing a a = margin a := by unfold pairing margin; ring
  rw [hyperbolic, same, ← sq, scaleSquare ha]
  exact div_self (show 0 < margin a from ha).ne'

theorem pairingIdentity (a b : Point) :
    2 * pairing a b = margin a + margin b + separation a b := by
  unfold pairing margin separation
  ring

theorem strict (ha : a ∈ disk.points) (hb : b ∈ disk.points) (different : a ≠ b) :
    1 < hyperbolic a b := by
  rw [hyperbolic, lt_div_iff₀ (mul_pos (scalePos ha) (scalePos hb))]
  nlinarith only [scaleSquare ha, scaleSquare hb, pairingIdentity a b,
    separation_pos different, sq_nonneg (scale a - scale b)]

theorem lower (ha : a ∈ disk.points) (hb : b ∈ disk.points) : 1 ≤ hyperbolic a b := by
  by_cases same : a = b
  · subst b
    exact (self ha).ge
  exact (strict ha hb same).le

theorem marginMix (a b : Point) (t : ℝ) : margin (mix a b t) =
    (1-t)*margin a + t*margin b + t*(1-t)*separation a b := by
  simp only [margin, mix, separation]
  ring

theorem convex : ConvexDomain disk.points := by
  intro x hx y hy t bounds
  change 0 < margin x at hx
  change 0 < margin y at hy
  change 0 < margin (mix x y t)
  rcases bounds.1.eq_or_lt with rfl | pos
  · rwa [mix_zero]
  rw [marginMix]
  have part := sub_nonneg.mpr bounds.2
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg part hx.le)
    (mul_pos pos hy)) (mul_nonneg (mul_nonneg pos.le part) (separation_nonneg x y))

-- A perpendicular bisector in Klein coordinates is affine.
theorem upper : UpperDimension disk := by
  intro x hx y hy z hz p hp q hq first second third different
  let u := q.1*scale p - p.1*scale q
  let v := q.2*scale p - p.2*scale q
  let w := scale q - scale p
  have equation (a : Point) (ha : a ∈ disk.points) :
      u*a.1 + v*a.2 + w = scale a * scale p * scale q * (hyperbolic a p - hyperbolic a q) := by
    simp only [hyperbolic, pairing, u, v, w]
    field_simp [(scalePos ha).ne', (scalePos hp).ne', (scalePos hq).ne']
    ring
  simp only [disk] at first second third
  apply bisector u v w
  · refine ⟨p, ?_⟩
    rw [equation p hp, self hp]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (scalePos hp).ne' (scalePos hp).ne')
      (scalePos hq).ne') (sub_ne_zero.mpr (strict hp hq different).ne)
  · rw [equation x hx, first, sub_self, mul_zero]
  · rw [equation y hy, second, sub_self, mul_zero]
  · rw [equation z hz, third, sub_self, mul_zero]

-- Along the ray AB the margin starts positive and becomes negative.
-- Stop exactly at the boundary rather than assuming the ray is unbounded.
private theorem boundary (ha : a ∈ disk.points) (hb : b ∈ disk.points) (different : a ≠ b) :
    ∃ s : ℝ, 0 < s ∧ margin (beyond a b s) = 0 := by
  have pos := separation_pos different
  change 0 < margin a at ha
  change 0 < margin b at hb
  let s := margin b / separation a b
  have positive : 0 < s := div_pos hb pos
  have equation : s * separation a b = margin b := div_mul_cancel₀ _ pos.ne'
  have negative : margin (beyond a b s) < 0 := by
    rw [beyond, marginMix]
    have identity : (1-(1+s))*margin a + (1+s)*margin b +
        (1+s)*(1-(1+s))*separation a b = -(s*margin a) := by
      linear_combination -(1+s)*equation
    rw [identity]
    exact neg_neg_of_pos (mul_pos positive ha)
  let f := fun t => -margin (beyond a b t)
  have continuous : Continuous f := by unfold f margin beyond mix; fun_prop
  have initial : f 0 < 0 := by simpa [f, beyond] using hb
  obtain ⟨t, bounds, hit⟩ := intermediate_value_Icc positive.le continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f s) from ⟨initial.le, neg_nonneg.mpr negative.le⟩)
  refine ⟨t, lt_of_le_of_ne bounds.1 ?_, neg_eq_zero.mp hit⟩
  rintro rfl
  exact initial.ne hit

-- The normalized reading tends to infinity at the boundary. Clear
-- the denominator and use the intermediate value theorem on a closed
-- segment, where the numerator stays positive at the far endpoint.
private theorem layOff (ha : a ∈ disk.points) (hb : b ∈ disk.points) (different : a ≠ b)
    {k : ℝ} (large : 1 ≤ k) :
    ∃ e ∈ disk.points, Bet a b e ∧ hyperbolic b e = k := by
  obtain ⟨s, positive, edge⟩ := boundary ha hb different
  let z := beyond a b s
  let f := fun t => pairing b (mix b z t) - k * (scale b * scale (mix b z t))
  have continuous : Continuous f := by unfold f pairing scale margin mix; fun_prop
  have start : f 0 ≤ 0 := by
    simp only [f, mix_zero]
    have same : pairing b b = margin b := by unfold pairing margin; ring
    rw [same, ← sq, scaleSquare hb]
    nlinarith [show 0 < margin b from hb]
  have finish : 0 < f 1 := by
    have vanishes : scale z = 0 := by rw [scale, show margin z = 0 from edge, Real.sqrt_zero]
    simp only [f, mix_one, vanishes, mul_zero, sub_zero]
    linarith [pairingIdentity b z, show margin z = 0 from edge,
      show 0 < margin b from hb, separation_nonneg b z]
  obtain ⟨t, bounds, hit⟩ := intermediate_value_Icc zero_le_one continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f 1) from ⟨start, finish.le⟩)
  have less : t < 1 := lt_of_le_of_ne bounds.2 (fun same => finish.ne' (same ▸ hit))
  have inside : mix b z t ∈ disk.points := by
    change 0 < margin (mix b z t)
    rw [marginMix, show margin z = 0 from edge, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr less) hb)
      (mul_nonneg (mul_nonneg bounds.1 (sub_nonneg.mpr bounds.2)) (separation_nonneg b z))
  refine ⟨_, inside, ?_, (div_eq_iff (mul_pos (scalePos hb) (scalePos inside)).ne').mpr
    (sub_eq_zero.mp hit)⟩
  have onRay : mix b z t = beyond a b (t*s) := by
    ext <;> simp only [z, mix, beyond] <;> ring
  rw [onRay]
  exact extendBet _ _ (mul_nonneg bounds.1 positive.le)

theorem construction : SegmentConstruction disk := by
  intro a ha b hb c hc d hd
  by_cases same : a = b
  · subst a
    have another : ∃ p ∈ disk.points, p ≠ b := by
      by_cases origin : (0, 0) = b
      · exact ⟨(1/2, 0), by norm_num [disk, margin], by rw [← origin]; norm_num⟩
      exact ⟨(0, 0), by norm_num [disk, margin], origin⟩
    obtain ⟨p, hp, different⟩ := another
    obtain ⟨e, he, _, congruent⟩ := layOff hp hb different (lower hc hd)
    exact ⟨e, he, ⟨0, left_mem_Icc.mpr zero_le_one, (mix_zero _ _).symm⟩, congruent⟩
  exact layOff ha hb same (lower hc hd)

end Disk
end
end Zorich.MathematicalAnalysis1.Chapter02.Tarski
