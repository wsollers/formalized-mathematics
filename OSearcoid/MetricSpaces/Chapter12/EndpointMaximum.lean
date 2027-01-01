import OSearcoid.MetricSpaces.Chapter12.PowerNorms

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set
variable {n : ℕ} {x y : Fin n → ℝ} {p w : ℝ}

def chordSum (p : ℝ) (x y : Fin n → ℝ) (t : ℝ) :=
  ∑ i, |t * x i + (1-t) * y i| ^ p

def changedCoordinates (x y : Fin n → ℝ) := {i | x i ≠ y i}
def survivingCoordinates (x y : Fin n → ℝ) (w : ℝ) := {i | w*x i + (1-w)*y i ≠ 0}

theorem strictChord (exponent : 1 < p) (interior : w ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (different : a ≠ b) :
    |w*a + (1-w)*b| ^ p < w*|a|^p + (1-w)*|b|^p := by
  have positive := sub_pos.mpr interior.2
  have first := interior.1
  by_cases same : |a| = |b|
  · have opposite := (abs_eq_abs.mp same).resolve_left different
    have nonzero : b ≠ 0 := by intro zero; simp [opposite, zero] at different
    rw [same, opposite, show w * -b + (1-w)*b = (1-2*w)*b by ring,
      abs_mul, show w*|b|^p+(1-w)*|b|^p = |b|^p by ring]
    exact Real.rpow_lt_rpow (by positivity)
      (mul_lt_of_lt_one_left (abs_pos.mpr nonzero)
        (abs_lt.mpr ⟨by linarith [interior.2], by linarith⟩)) (by linarith)
  have strict := (strictConvexOn_rpow exponent).2 (abs_nonneg a) (abs_nonneg b)
    same first positive (by ring : w + (1-w) = 1)
  simp only [smul_eq_mul] at strict
  refine lt_of_le_of_lt (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith : 0 ≤ p)) strict
  simpa [abs_mul, abs_of_pos first, abs_of_pos positive] using abs_add_le (w*a) ((1-w)*b)

-- `I` is not empty because of Errata OSearcoid-057.
theorem p238_l39 (different : x ≠ y) : (changedCoordinates x y).Nonempty :=
  not_forall.mp (mt funext different)
abbrev DistinctTuplesHaveAChangedCoordinate := @p238_l39

-- Weights that are not maximal are in `Ioo 0 1` because of Errata OSearcoid-038.
theorem theorem_12_11_1 (different : x ≠ y) (exponent : 1 < p) :
    IsGreatest (chordSum p x y '' Icc (0 : ℝ) 1)
      (max (chordSum p x y 0) (chordSum p x y 1)) ∧
    ∀ w ∈ Ioo (0 : ℝ) 1, chordSum p x y w < max (chordSum p x y 0) (chordSum p x y 1) := by
  have strict (w : ℝ) (interior : w ∈ Ioo (0 : ℝ) 1) :
      chordSum p x y w < max (chordSum p x y 0) (chordSum p x y 1) := by
    obtain ⟨j, changed⟩ := p238_l39 different
    have bound : chordSum p x y w < w * chordSum p x y 1 + (1-w) * chordSum p x y 0 := by
      simp only [chordSum, one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, strictChord exponent interior changed⟩
      by_cases unequal : x i ≠ y i
      · exact (strictChord exponent interior unequal).le
      rw [not_ne_iff.mp unequal, show w*y i+(1-w)*y i = y i by ring]
      exact le_of_eq (by ring)
    refine bound.trans_le ?_
    have weighted := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right (chordSum p x y 0) (chordSum p x y 1)) interior.1.le)
      (mul_le_mul_of_nonneg_left (le_max_left (chordSum p x y 0) (chordSum p x y 1))
        (sub_nonneg.mpr interior.2.le))
    exact weighted.trans_eq (by ring)
  refine ⟨⟨?_, ?_⟩, strict⟩
  · rcases le_total (chordSum p x y 0) (chordSum p x y 1) with order | order
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, (max_eq_right order).symm⟩
    exact ⟨0, left_mem_Icc.mpr zero_le_one, (max_eq_left order).symm⟩
  rintro _ ⟨t, ⟨lower, upper⟩, rfl⟩
  rcases lower.eq_or_lt with equal | positive
  · subst t; exact le_max_left _ _
  rcases upper.eq_or_lt with equal | below
  · subst t; exact le_max_right _ _
  exact (strict t ⟨positive, below⟩).le
abbrev OnlyEndpointsCanMaximizeAnAbsolutePowerSumAlongANonconstantChord := @theorem_12_11_1

theorem p239_l38_counterexample (different : x ≠ y) (exponent : 1 < p) :
    ∃ w ∈ Icc (0 : ℝ) 1, IsMaxOn (chordSum p x y) (Icc (0 : ℝ) 1) w := by
  obtain ⟨⟨w, member, value⟩, upper⟩ := (theorem_12_11_1 different exponent).1
  exact ⟨w, member, isMaxOn_iff.mpr fun t inside =>
    (upper (mem_image_of_mem _ inside)).trans_eq value.symm⟩
abbrev AClosedChordAlwaysHasAMaximizingWeight := @p239_l38_counterexample

theorem p306_l52 (disjoint : Disjoint (changedCoordinates x y) (survivingCoordinates x y w))
    (i : Fin n) : x i = y i ∨ w*x i+(1-w)*y i = 0 := by
  by_cases same : x i = y i
  · exact .inl same
  exact .inr (Classical.byContradiction fun survives => Set.disjoint_left.mp disjoint same survives)
abbrev DisjointChangedAndSurvivingCoordinatesGiveADichotomy := @p306_l52

-- The sum is over `J`, not its complement, because of Errata OSearcoid-057.
theorem p306_l53_corrected (positive : 0 < p)
    (disjoint : Disjoint (changedCoordinates x y) (survivingCoordinates x y w)) :
    chordSum p x y w = ∑ i ∈ Finset.univ.filter (fun i => w*x i+(1-w)*y i ≠ 0), |x i|^p ∧
    chordSum p x y w = ∑ i ∈ Finset.univ.filter (fun i => w*x i+(1-w)*y i ≠ 0), |y i|^p := by
  constructor <;> rw [Finset.sum_filter] <;> apply Finset.sum_congr rfl <;> intro i _
  all_goals
    by_cases zero : w*x i + (1-w)*y i = 0
    · simp [zero, Real.zero_rpow positive.ne']
    rw [if_pos zero, (p306_l52 disjoint i).resolve_right zero,
      show w*y i + (1-w)*y i = y i by ring]
abbrev RestrictTheSumToSurvivingRatherThanVanishingCoordinates := @p306_l53_corrected

theorem p306_l55 (x y : Fin n → ℝ) (p : ℝ) :
    chordSum p x y 0 = ∑ i, |y i|^p ∧ chordSum p x y 1 = ∑ i, |x i|^p := by
  simp [chordSum]
abbrev EndpointPowerSumsRecoverTheOriginalTuplesInReverseOrder := @p306_l55

theorem p306_l53_counterexample :
    let x : Fin 1 → ℝ := fun _ => 1
    let y : Fin 1 → ℝ := fun _ => -1
    x ≠ y ∧ changedCoordinates x y = univ ∧ survivingCoordinates x y (1/2) = ∅ ∧
      chordSum 2 x y (1/2) ≠
        ∑ i ∈ Finset.univ.filter (fun i => (1/2 : ℝ)*x i+(1-1/2)*y i = 0), |x i|^(2 : ℝ) := by
  norm_num [funext_iff, changedCoordinates, survivingCoordinates, chordSum, Set.ext_iff]
abbrev OppositeSingletonsCanCancelEveryChangedCoordinate := p306_l53_counterexample

-- The chosen coordinate is outside `J` because of Errata OSearcoid-057.
theorem p306_l58_corrected (different : x ≠ y)
    (disjoint : Disjoint (changedCoordinates x y) (survivingCoordinates x y w)) :
    ∃ i, i ∉ survivingCoordinates x y w ∧ (x i ≠ 0 ∨ y i ≠ 0) := by
  obtain ⟨i, changed⟩ := p238_l39 different
  refine ⟨i, Set.disjoint_left.mp disjoint changed, ?_⟩
  by_contra! both
  exact changed (both.1.trans both.2.symm)
abbrev SomeVanishingCoordinateHasANonzeroEndpoint := @p306_l58_corrected

theorem p306_l59 {i : Fin n} (survives : i ∈ survivingCoordinates x y w) :
    x i ≠ 0 ∨ y i ≠ 0 := by
  by_contra! both
  exact survives (by simp [both.1, both.2])
abbrev ASurvivingCoordinateHasANonzeroEndpoint := @p306_l59

theorem exercise_12_24 (different : x ≠ y) (exponent : 1 < p)
    (interior : w ∈ Ioo (0 : ℝ) 1)
    (_disjoint : Disjoint (changedCoordinates x y) (survivingCoordinates x y w)) :
    ¬ IsMaxOn (chordSum p x y) (Icc (0 : ℝ) 1) w := by
  intro maximal
  exact ((theorem_12_11_1 different exponent).2 w interior).not_ge
    (max_le (isMaxOn_iff.mp maximal 0 (left_mem_Icc.mpr zero_le_one))
      (isMaxOn_iff.mp maximal 1 (right_mem_Icc.mpr zero_le_one)))
abbrev AnInteriorCancellationCannotGiveTheMaximum := @exercise_12_24

end OSearcoid.MetricSpaces.Chapter12
