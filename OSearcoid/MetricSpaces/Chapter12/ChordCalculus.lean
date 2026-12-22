import OSearcoid.MetricSpaces.Chapter12.EndpointMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter
open scoped Topology
variable {n : ℕ} {x y : Fin n → ℝ} {w u v p : ℝ}

def breakpoints (x y : Fin n → ℝ) :=
  insert 0 (insert 1 ((fun i => y i / (y i-x i)) '' changedCoordinates x y))

theorem p238_l42 (x y : Fin n → ℝ) (interior : w ∈ Ioo (0 : ℝ) 1) :
    ∃ u v, IsGreatest (breakpoints x y ∩ Ico 0 w) u ∧
      IsLeast (breakpoints x y ∩ Ioc w 1) v := by
  have finite : (breakpoints x y).Finite :=
    (((changedCoordinates x y).toFinite.image _).insert 1).insert 0
  obtain ⟨u, left⟩ := (finite.inter_of_left (Ico 0 w)).isCompact.exists_isGreatest
    ⟨0, mem_insert _ _, le_rfl, interior.1⟩
  obtain ⟨v, right⟩ := (finite.inter_of_left (Ioc w 1)).isCompact.exists_isLeast
    ⟨1, Or.inr (mem_insert _ _), interior.2, le_rfl⟩
  exact ⟨u, v, left, right⟩
abbrev AdjacentBreakpointsExistOnBothSidesOfAnInteriorWeight := @p238_l42

def affineTerm (a b t : ℝ) := t*a+(1-t)*b

theorem p239_l06 (left : IsGreatest (breakpoints x y ∩ Ico 0 w) u)
    (right : IsLeast (breakpoints x y ∩ Ioc w 1) v)
    {i : Fin n} (survives : i ∈ survivingCoordinates x y w) :
    ∀ t ∈ Ioo u v, affineTerm (x i) (y i) t ≠ 0 := by
  intro t member zero
  unfold affineTerm at zero
  by_cases same : x i = y i
  · apply survives
    rw [same] at zero ⊢
    linear_combination zero
  have point : t ∈ breakpoints x y := by
    refine Or.inr (Or.inr ⟨i, same, (div_eq_iff (sub_ne_zero.mpr (Ne.symm same))).mpr ?_⟩)
    linear_combination zero
  rcases lt_trichotomy t w with earlier | equal | later
  · exact member.1.not_ge (left.2 ⟨point, left.1.2.1.trans member.1.le, earlier⟩)
  · subst t; exact survives zero
  exact member.2.not_ge (right.2 ⟨point, later, member.2.le.trans right.1.2.2⟩)
abbrev SurvivingCoordinatesDoNotCrossZeroBetweenAdjacentBreakpoints := @p239_l06

theorem p239_l12 {a b : ℝ} (inside : w ∈ Ioo u v)
    (nonzero : ∀ t ∈ Ioo u v, affineTerm a b t ≠ 0) :
    ∃ sign : ℝ, sign ^ 2 = 1 ∧
      ∀ t ∈ Ioo u v, 0 < sign * affineTerm a b t ∧ sign * affineTerm a b t = |affineTerm a b t| := by
  have regular : Continuous (affineTerm a b) := by unfold affineTerm; fun_prop
  have ordered {t s} (first : t ∈ Ioo u v) (last : s ∈ Ioo u v)
      (neg : affineTerm a b t ≤ 0) (pos : 0 ≤ affineTerm a b s) : False := by
    obtain ⟨z, member, zero⟩ := isPreconnected_Ioo.intermediate_value first last
      regular.continuousOn (show 0 ∈ Icc _ _ from ⟨neg, pos⟩)
    exact nonzero z member zero
  rcases lt_or_gt_of_ne (nonzero w inside) with negative | positive
  · refine ⟨-1, by norm_num, fun t member => ?_⟩
    have below := lt_of_not_ge (ordered inside member negative.le)
    simp [abs_of_neg below, below]
  refine ⟨1, by norm_num, fun t member => ?_⟩
  have above := lt_of_not_ge (fun neg => ordered member inside neg positive.le)
  simp [abs_of_pos above, above]
abbrev AContinuousNonzeroAffineCoordinateHasOneSignThroughoutTheGap := @p239_l12

def signedTerm (a b sign : ℝ) (t : ℝ) := sign * affineTerm a b t

theorem signedSlope (a b sign t : ℝ) :
    HasDerivAt (signedTerm a b sign) (sign*(a-b)) t := by
  unfold signedTerm affineTerm
  have slope := (((hasDerivAt_id' t).mul_const a).add
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const b)).const_mul sign
  refine slope.congr_deriv ?_
  ring

theorem p239_l22 (J : Finset (Fin n)) (sign : Fin n → ℝ) (t : ℝ)
    (positive : ∀ i ∈ J, 0 < signedTerm (x i) (y i) (sign i) t) (p : ℝ) :
    HasDerivAt (fun z => ∑ i ∈ J, signedTerm (x i) (y i) (sign i) z ^ p)
      (∑ i ∈ J, sign i * (x i-y i) * p * signedTerm (x i) (y i) (sign i) t ^ (p-1)) t :=
  HasDerivAt.fun_sum fun i member => (signedSlope _ _ _ _).rpow_const
    (.inl (positive i member).ne')
abbrev DifferentiateTheSignedPowerSumOnTheZeroFreeGap := @p239_l22

theorem p239_l28 (J : Finset (Fin n)) (sign : Fin n → ℝ) (t : ℝ)
    (positive : ∀ i ∈ J, 0 < signedTerm (x i) (y i) (sign i) t)
    (unit : ∀ i ∈ J, sign i ^ 2 = 1) (p : ℝ) :
    HasDerivAt (fun z => ∑ i ∈ J, sign i * (x i-y i) * p *
      signedTerm (x i) (y i) (sign i) z ^ (p-1))
      (∑ i ∈ J, p * (p-1) * signedTerm (x i) (y i) (sign i) t ^ (p-2) * (x i-y i)^2) t := by
  apply HasDerivAt.fun_sum
  intro i member
  have second := ((signedSlope (x i) (y i) (sign i) t).rpow_const
    (p := p-1) (.inl (positive i member).ne')).const_mul (sign i * (x i-y i) * p)
  rw [show p-1-1 = p-2 by ring] at second
  refine second.congr_deriv ?_
  linear_combination (p * (p-1) * signedTerm (x i) (y i) (sign i) t ^ (p-2) * (x i-y i)^2)
    * unit i member
abbrev TwiceDifferentiatingThePowerSumRemovesTheCoordinateSigns := @p239_l28

theorem p239_l33 (J : Finset (Fin n)) (sign : Fin n → ℝ) (t : ℝ)
    (positive : ∀ i ∈ J, 0 < signedTerm (x i) (y i) (sign i) t)
    (changed : ∃ i ∈ J, x i ≠ y i) (exponent : 1 < p) :
    0 < ∑ i ∈ J, p * (p-1) * signedTerm (x i) (y i) (sign i) t ^ (p-2) * (x i-y i)^2 := by
  obtain ⟨j, member, different⟩ := changed
  have factor := sub_pos.mpr exponent
  have first : 0 < p := by linarith
  refine Finset.sum_pos' (fun i chosen => ?_) ⟨j, member, ?_⟩
  · have := positive i chosen
    positivity
  have base := positive j member
  have slope := sub_ne_zero.mpr different
  positivity
abbrev AChangingSurvivingCoordinateMakesTheSecondDerivativePositive := @p239_l33

def restrictedSum (J : Finset (Fin n)) (p : ℝ) (x y : Fin n → ℝ) (t : ℝ) :=
  ∑ i ∈ J, |affineTerm (x i) (y i) t|^p

theorem p239_l34 (J : Finset (Fin n)) (changed : ∃ i ∈ J, x i ≠ y i)
    (exponent : 1 < p) (middle : w ∈ Ioo u v) :
    restrictedSum J p x y w < max (restrictedSum J p x y u) (restrictedSum J p x y v) := by
  let a := (w-u)/(v-u)
  have gap : 0 < v-u := sub_pos.mpr (middle.1.trans middle.2)
  have weight : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr middle.1) gap, (div_lt_one gap).mpr (sub_lt_sub_right middle.2 u)⟩
  let z (i : Fin n) := affineTerm (x i) (y i)
  have barycenter (i) : z i w = a*z i v+(1-a)*z i u := by
    unfold z affineTerm a; field_simp; ring
  have bound : restrictedSum J p x y w <
      a * restrictedSum J p x y v + (1-a) * restrictedSum J p x y u := by
    unfold restrictedSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    obtain ⟨j, member, distinct⟩ := changed
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, member, ?_⟩
    · change |z i w|^p ≤ _
      rw [barycenter]
      by_cases equal : z i v = z i u
      · change _ ≤ a * |z i v|^p + (1-a) * |z i u|^p
        rw [equal, show a*z i u + (1-a)*z i u = z i u by ring]
        exact le_of_eq (by ring)
      exact (strictChord exponent weight equal).le
    change |z j w|^p < _
    rw [barycenter]
    apply strictChord exponent weight
    intro equal
    have zero : (v-u)*(x j-y j) = 0 := by
      unfold z affineTerm at equal
      linear_combination equal
    exact mul_ne_zero gap.ne' (sub_ne_zero.mpr distinct) zero
  apply bound.trans_le
  have estimate := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right (restrictedSum J p x y u)
      (restrictedSum J p x y v)) weight.1.le)
    (mul_le_mul_of_nonneg_left (le_max_left (restrictedSum J p x y u)
      (restrictedSum J p x y v)) (sub_nonneg.mpr weight.2.le))
  exact estimate.trans_eq (by ring)
abbrev TheRestrictedPowerSumIsStrictlyBelowAnEndpointInsideTheGap := @p239_l34

theorem p239_l36 (positive : 0 < p) (w : ℝ) (x y : Fin n → ℝ) :
    let J := Finset.univ.filter (fun i => w*x i+(1-w)*y i ≠ 0)
    restrictedSum J p x y w = chordSum p x y w ∧
      ∀ t, restrictedSum J p x y t ≤ chordSum p x y t := by
  intro J
  constructor
  · exact Finset.sum_subset (Finset.subset_univ J) (by
      intro i _ missed
      simp [J] at missed
      simp [affineTerm, missed, Real.zero_rpow positive.ne'])
  intro t
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _ => by positivity)
abbrev DroppingVanishingCoordinatesPreservesTheMiddleAndOnlyLowersOtherValues := @p239_l36

end OSearcoid.MetricSpaces.Chapter12
