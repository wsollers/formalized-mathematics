import OSearcoid.MetricSpaces.Chapter08.Radii

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Metric Filter Chapter01
open scoped Topology

def dyadic (n : ℕ) := (1 / 2 : ℝ) ^ n
def slope (n : ℕ) := ((2 : ℝ) ^ n + 1) / 2
def hinge (n : ℕ) := 1 / slope n
def stairBand (n : ℕ) (x : ℝ) := dyadic n + max 0 (slope n * x - 1)

theorem dyadicPositive (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity
theorem slopePositive (n : ℕ) : 0 < slope n := by unfold slope; positivity
theorem dyadicHalf (n : ℕ) : dyadic (n+1) = dyadic n / 2 := by
  simp [dyadic, pow_succ, div_eq_mul_inv]
theorem slopeScale (n : ℕ) : slope n * dyadic n = (1 + dyadic n) / 2 := by
  unfold dyadic slope
  rw [div_pow, one_pow]
  field_simp
  <;> ring
theorem dyadicDecreases : StrictAnti dyadic :=
  strictAnti_nat_of_succ_lt fun n => by rw [dyadicHalf]; linarith [dyadicPositive n]

theorem bandEndpoints (n : ℕ) :
    stairBand n (dyadic n) = dyadic n ∧ stairBand n (2 * dyadic n) = 2 * dyadic n := by
  have bound : dyadic n ≤ 1 := dyadicDecreases.antitone (Nat.zero_le n)
    |>.trans_eq (by simp [dyadic])
  unfold stairBand
  rw [mul_left_comm (slope n), slopeScale, max_eq_left (by linarith : (1 + dyadic n) / 2 - 1 ≤ 0),
    max_eq_right (by linarith [dyadicPositive n] : 0 ≤ 2 * ((1 + dyadic n) / 2) - 1)]
  constructor <;> ring

theorem findBand {x : ℝ} (positive : 0 < x) (bound : x ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ x ∈ Icc (dyadic n) (2 * dyadic n) := by
  have reaches : ∃ k : ℕ, dyadic (k+1) ≤ x := by
    obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one positive (show (1:ℝ)/2 < 1 by norm_num)
    exact ⟨n, (dyadicDecreases (Nat.lt_succ_self n)).le.trans small.le⟩
  refine ⟨Nat.find reaches + 1, by omega, Nat.find_spec reaches, ?_⟩
  rw [dyadicHalf, show ∀ t : ℝ, 2 * (t / 2) = t by intro t; ring]
  cases index : Nat.find reaches with
  | zero => simpa [dyadic] using bound
  | succ k => exact (lt_of_not_ge (Nat.find_min reaches (show k < Nat.find reaches by omega))).le

open Classical in
def p145_l20 (x : ℝ) : ℝ :=
  if member : x ∈ Ioc (0 : ℝ) 1 then
    stairBand (findBand member.1 member.2).choose x else 0
abbrev Staircase := p145_l20

theorem bandAgreement {n m : ℕ} {x : ℝ} (order : n ≤ m)
    (first : x ∈ Icc (dyadic n) (2 * dyadic n))
    (second : x ∈ Icc (dyadic m) (2 * dyadic m)) :
    stairBand n x = stairBand m x := by
  rcases order.eq_or_lt with rfl | strict
  · rfl
  have smaller := dyadicDecreases.antitone (show n + 1 ≤ m by omega)
  rw [dyadicHalf] at smaller
  have left : x = dyadic n := by linarith [first.1, second.2]
  have right : x = 2 * dyadic m := by linarith [first.1, second.2]
  calc
    _ = x := by rw [left, (bandEndpoints _).1]
    _ = _ := by rw [right, (bandEndpoints _).2]

theorem p145_l35 {n : ℕ} (index : 0 < n) {x : ℝ}
    (inside : x ∈ Icc (dyadic n) (2 * dyadic n)) : Staircase x = stairBand n x := by
  have first : dyadic n ≤ dyadic 1 := dyadicDecreases.antitone index
  have member : x ∈ Ioc (0:ℝ) 1 := ⟨(dyadicPositive _).trans_le inside.1,
    by norm_num [dyadic] at first; unfold dyadic at inside; linarith [inside.2]⟩
  rw [Staircase, p145_l20, dif_pos member]
  have chosen := (findBand member.1 member.2).choose_spec.2
  rcases le_total (findBand member.1 member.2).choose n with order | order
  · exact bandAgreement order chosen inside
  · exact (bandAgreement order inside chosen).symm
abbrev StaircaseAgreesOnOverlappingClosedDyadicBands := @p145_l35

theorem p145_l43 {n : ℕ} (index : 0 < n) {x : ℝ}
    (inside : x ∈ Icc (hinge n) (2 * dyadic n)) :
    Staircase x = slope n * x - (2 ^ n - 1) / 2 ^ n := by
  have rising := (div_le_iff₀ (slopePositive n)).mp inside.1
  have cap : dyadic n ≤ 1 := (dyadicDecreases.antitone (Nat.zero_le n)).trans_eq
    (by simp [dyadic])
  have lower : dyadic n ≤ x := by
    apply le_of_mul_le_mul_left _ (slopePositive n)
    rw [slopeScale]; linarith
  rw [p145_l35 index ⟨lower, inside.2⟩, stairBand, max_eq_right (by linarith)]
  unfold dyadic
  rw [div_pow, one_pow]
  field_simp
  <;> ring
abbrev StaircaseRisingPiece := @p145_l43

theorem p145_l51 {n : ℕ} (index : 0 < n) {x : ℝ}
    (inside : x ∈ Icc (dyadic n) (hinge n)) : Staircase x = dyadic n := by
  have flat := (le_div_iff₀ (slopePositive n)).mp inside.2
  have upper : x ≤ 2 * dyadic n := by
    apply le_of_mul_le_mul_left _ (slopePositive n)
    rw [mul_left_comm, slopeScale]; linarith [dyadicPositive n]
  rw [p145_l35 index ⟨inside.1, upper⟩, stairBand, max_eq_left (by linarith), add_zero]
abbrev StaircaseFlatPiece := @p145_l51

theorem stairZero : Staircase 0 = 0 := by simp [Staircase, p145_l20]

theorem stairBounds {x : ℝ} (member : x ∈ Segment) : x / 2 ≤ Staircase x ∧ Staircase x ≤ x := by
  rcases member.1.eq_or_lt with zero | positive
  · rw [← zero, stairZero]; norm_num
  obtain ⟨n, index, inside⟩ := findBand positive member.2
  have steep : 1 ≤ slope n := by
    unfold slope; linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]
  rw [p145_l35 index inside, stairBand]
  constructor
  · linarith [inside.2, le_max_left (0:ℝ) (slope n * x - 1)]
  rw [add_max]
  exact max_le (by linarith [inside.1])
    (by nlinarith [slopeScale n, mul_le_mul_of_nonneg_left inside.2 (sub_nonneg.mpr steep)])

theorem continuousBand {n : ℕ} (index : 0 < n) :
    ContinuousOn Staircase (Icc (dyadic n) (2 * dyadic n)) :=
  (show Continuous (stairBand n) by unfold stairBand; fun_prop).continuousOn.congr
    (fun _ inside => p145_l35 index inside)

theorem p145_l56 : ContinuousOn Staircase Segment := by
  intro x member
  rcases member.1.eq_or_lt with zero | positive
  · subst x
    apply Metric.continuousWithinAt_iff.mpr
    intro ε pos
    exact ⟨ε, pos, fun y inside close => by
      rw [stairZero, Real.dist_eq, sub_zero, abs_of_nonneg
        ((div_nonneg inside.1 zero_le_two).trans (stairBounds inside).1)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg inside.1] at close
      exact (stairBounds inside).2.trans_lt close⟩
  obtain ⟨n, index, inside⟩ := findBand positive member.2
  have joined := (continuousBand (n := n+1) (by omega)).union_of_isClosed
    (continuousBand index) isClosed_Icc isClosed_Icc
  have lower : dyadic (n+1) < x := (dyadicDecreases (Nat.lt_succ_self n)).trans_le inside.1
  have cover : Ioc (dyadic (n+1)) (2 * dyadic n) ⊆
      Icc (dyadic (n+1)) (2 * dyadic (n+1)) ∪ Icc (dyadic n) (2 * dyadic n) := by
    intro y hy
    rw [dyadicHalf] at hy ⊢
    exact (le_total y (dyadic n)).imp (fun h => ⟨hy.1.le, by linarith⟩) (fun h => ⟨h, hy.2⟩)
  have localBand := joined.mono cover
  rcases inside.2.eq_or_lt with endpoint | interior
  · rcases n with _ | k
    · omega
    rw [dyadicHalf] at endpoint
    have atK : x = dyadic k := by linarith
    by_cases first : k = 0
    · have one : x = 1 := by simpa [first, dyadic] using atK
      apply (localBand x ⟨lower, inside.2⟩).mono_of_mem_nhdsWithin
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lower))
        (mem_of_superset self_mem_nhdsWithin fun _ hy => hy.2.trans (by linarith [inside.2]))
    have next := (continuousBand (n := k+1) (by omega)).union_of_isClosed
      (continuousBand (n := k) (by omega)) isClosed_Icc isClosed_Icc
    have upper : x < 2 * dyadic k := by linarith [dyadicPositive k]
    have near : Icc (dyadic (k+1)) (2 * dyadic (k+1)) ∪ Icc (dyadic k) (2 * dyadic k) ∈ 𝓝 x := by
      refine mem_of_superset (Ioo_mem_nhds ((dyadicDecreases (Nat.lt_succ_self k)).trans_eq
        atK.symm) upper) ?_
      intro y hy
      exact (le_total y x).imp (fun h => ⟨hy.1.le, by rw [dyadicHalf]; linarith⟩)
        (fun h => ⟨atK.symm.trans_le h, hy.2.le⟩)
    exact (next.continuousAt near).continuousWithinAt
  exact (localBand.continuousAt (mem_of_superset (Ioo_mem_nhds lower interior)
    Ioo_subset_Ioc_self)).continuousWithinAt
abbrev StaircaseContinuousOnTheEntireInterval := p145_l56

theorem p145_l57 {x : ℝ} (member : x ∈ Segment) (nonzero : x ≠ 0)
    (offDyadics : ∀ n : ℕ, 0 < n → x ≠ dyadic n)
    (offHinges : ∀ n : ℕ, 0 < n → x ≠ hinge n) :
    DifferentiableWithinAt ℝ Staircase Segment x := by
  obtain ⟨n, index, inside⟩ := findBand (member.1.lt_of_ne nonzero.symm) member.2
  have band : Icc (dyadic n) (2 * dyadic n) ∈ 𝓝[Segment] x := by
    have lower := inside.1.lt_of_ne (offDyadics n index).symm
    refine inter_mem (mem_nhdsWithin_of_mem_nhds (le_mem_nhds lower)) ?_
    rcases n with _ | k
    · omega
    rw [dyadicHalf, show 2 * (dyadic k / 2) = dyadic k by ring] at inside ⊢
    by_cases first : k = 0
    · refine mem_of_superset self_mem_nhdsWithin fun y hy => ?_
      change y ≤ dyadic k
      simpa [first, dyadic] using hy.2
    exact mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (inside.2.lt_of_ne (offDyadics k (by omega))))
  rcases lt_or_gt_of_ne (offHinges n index) with before | after
  · apply (differentiableWithinAt_const (c := dyadic n)).congr_of_eventuallyEq
    · filter_upwards [band, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds before)] with y hy bound
      exact p145_l51 index ⟨hy.1, bound⟩
    exact p145_l51 index ⟨inside.1, before.le⟩
  have linear : Differentiable ℝ (fun y : ℝ => slope n * y - (2 ^ n - 1) / 2 ^ n) := by fun_prop
  apply (linear x).differentiableWithinAt.congr_of_eventuallyEq
  · filter_upwards [band, mem_nhdsWithin_of_mem_nhds (le_mem_nhds after)] with y hy bound
    exact p145_l43 index ⟨bound, hy.2⟩
  exact p145_l43 index ⟨after.le, inside.2⟩
abbrev StaircaseDifferentiableAwayFromJunctionsAndZero := @p145_l57

def stairMap (x : Segment) := Staircase x
def stairOrigin : Segment := ⟨0, le_rfl, zero_le_one⟩

theorem p145_l60 {ε : ℝ} (positive : 0 < ε) (small : ε ≤ 1 / 2) :
    radiusRatio stairMap stairOrigin ε ∈ Icc (1/2 : ℝ) 1 := by
  have gap (x : Segment) : dist (stairMap x) (stairMap stairOrigin) = Staircase x := by
    change dist (Staircase x) (Staircase 0) = _
    rw [stairZero, Real.dist_eq, sub_zero, abs_of_nonneg
      ((div_nonneg x.property.1 zero_le_two).trans (stairBounds x.property).1)]
  have good : ε ∈ GoodRadii stairMap stairOrigin ε := by
    refine ⟨positive, fun x near => ?_⟩
    change dist x.val (0:ℝ) < ε at near
    rw [Real.dist_eq, sub_zero, abs_of_nonneg x.property.1] at near
    rw [gap]
    exact (stairBounds x.property).2.trans_lt near
  let other : Segment := ⟨2 * ε, by constructor <;> linarith⟩
  have large : ε ≤ dist (stairMap other) (stairMap stairOrigin) := by
    rw [gap]; exact le_trans (by change ε ≤ 2 * ε / 2; linarith) (stairBounds other.property).1
  have upper := radiusUpper large
  rw [show dist other stairOrigin = 2 * ε by
    change dist (2 * ε) (0:ℝ) = _; simp [Real.dist_eq, abs_of_pos positive]] at upper
  have finite : BddAbove (GoodRadii stairMap stairOrigin ε) := ⟨_, upper⟩
  have lower := le_csSup finite good
  rw [radiusRatio, if_pos finite, mem_Icc, le_div_iff₀ (positive.trans_le lower),
    div_le_iff₀ (positive.trans_le lower)]
  constructor <;> linarith [csSup_le ⟨ε, good⟩ upper]
abbrev OriginStaircaseRatiosStayBetweenHalfAndOne := @p145_l60

theorem stairKnot (n : ℕ) (index : 0 < n) : dyadic n ∈ Segment :=
  ⟨(dyadicPositive _).le, (dyadicDecreases.antitone (Nat.zero_le n)).trans_eq
    (by simp [dyadic])⟩

theorem p145_l60_sharp {η : ℝ} (positive : 0 < η) :
    ∃ ε ∈ Ioo (0:ℝ) η, ∃ μ ∈ Ioo (0:ℝ) η,
      radiusRatio stairMap stairOrigin ε = 1 ∧
      radiusRatio stairMap stairOrigin μ ∈ Icc (1/2) (1/2 + η) := by
  obtain ⟨k, tiny⟩ := exists_pow_lt_of_lt_one (lt_min (half_pos positive)
    (show (0:ℝ) < 1/4 by norm_num)) (show (1:ℝ)/2 < 1 by norm_num)
  let n := k+1
  have index : 0 < n := Nat.succ_pos _
  have small := (dyadicDecreases (Nat.lt_succ_self k)).trans tiny
  have bounds : dyadic n < η/2 ∧ dyadic n < 1/4 := lt_min_iff.mp small
  have pos := dyadicPositive n
  let μ := dyadic n * (1 + dyadic n)
  have above : dyadic n < μ := by unfold μ; nlinarith
  have cap : μ < 2 * dyadic n := by unfold μ; nlinarith [bounds.2]
  have gap (x : Segment) : dist (stairMap x) (stairMap stairOrigin) = Staircase x := by
    change dist (Staircase x) (Staircase 0) = _
    rw [stairZero, Real.dist_eq, sub_zero, abs_of_nonneg
      ((div_nonneg x.property.1 zero_le_two).trans (stairBounds x.property).1)]
  have horizontal (x : Segment) : dist x stairOrigin = x.val :=
    by change dist x.val 0 = _; simp [Real.dist_eq, abs_of_nonneg x.property.1]
  have greatest : IsGreatest (GoodRadii stairMap stairOrigin (dyadic n)) (dyadic n) := by
    refine ⟨⟨pos, fun x near => ?_⟩, ?_⟩
    · rw [gap]; rw [horizontal] at near; exact (stairBounds x.property).2.trans_lt near
    let knot : Segment := ⟨dyadic n, stairKnot n index⟩
    have fails : dyadic n ≤ dist (stairMap knot) (stairMap stairOrigin) := by
      rw [gap, p145_l35 index (show knot.val ∈ Icc (dyadic n) (2*dyadic n) from
        ⟨le_rfl, by change dyadic n ≤ _; linarith⟩)]
      exact (bandEndpoints n).1.ge
    have upper := radiusUpper fails
    rw [horizontal] at upper
    exact upper
  refine ⟨dyadic n, ⟨pos, by linarith [bounds.1]⟩, μ,
    ⟨pos.trans above, by linarith [bounds.1]⟩, ?_, ?_⟩
  · rw [radiusRatio, if_pos (show BddAbove _ from ⟨_, greatest.2⟩), greatest.csSup_eq,
      div_self pos.ne']
  have good : hinge n ∈ GoodRadii stairMap stairOrigin μ := by
    refine ⟨one_div_pos.mpr (slopePositive n), fun x near => ?_⟩
    rw [horizontal] at near
    rw [gap]
    rcases le_total x.val (dyadic n) with early | later
    · exact ((stairBounds x.property).2.trans early).trans_lt above
    exact (p145_l51 index ⟨later, near.le⟩).trans_lt above
  have bound := p145_l60 (pos.trans above) (by linarith [bounds.2])
  refine ⟨bound.1, ?_⟩
  unfold radiusRatio
  split
  · next finite =>
    apply (div_le_div_of_nonneg_left (pos.trans above).le good.1 (le_csSup finite good)).trans
    rw [hinge, one_div, div_inv_eq_mul, show μ * slope n = (1+dyadic n)^2/2 by
      unfold μ; rw [mul_right_comm, mul_comm (dyadic n), slopeScale]; ring]
    nlinarith [bounds.1, bounds.2]
  exact by positivity
abbrev BothBoundsOnTheOriginRatioAreSharpAtArbitrarilySmallTolerances :=
  @p145_l60_sharp

-- `positive` added because of Errata OSearcoid-018.
theorem p145_l67 (n : ℕ) (index : 0 < n) {ε : ℝ} (positive : 0 < ε)
    (small : ε ≤ dyadic (n+1)) :
    radiusRatio stairMap ⟨dyadic n, stairKnot n index⟩ ε = (2 : ℝ) ^ n + 1 / 2 := by
  let z : Segment := ⟨dyadic n, stairKnot n index⟩
  let r := ε / slope (n+1)
  have pos : 0 < r := div_pos positive (slopePositive _)
  have scale : slope (n+1) * r = ε := mul_div_cancel₀ _ (slopePositive _).ne'
  have steep : 1 ≤ slope (n+1) := by
    unfold slope; linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n+1)]
  have short : r ≤ dyadic (n+1) := by nlinarith
  have half := dyadicHalf n
  have cap : dyadic n ≤ 1 / 2 := (dyadicDecreases.antitone (show 1 ≤ n from index)).trans_eq
    (by norm_num [dyadic])
  have base := slopeScale n
  have next := slopeScale (n+1)
  have relation : slope (n+1) = 2 * slope n - 1 / 2 := by unfold slope; rw [pow_succ]; ring
  have left (x : ℝ) (within : dyadic n - r ≤ x) (before : x ≤ dyadic n) :
      Staircase x = dyadic n - slope (n+1) * (dyadic n - x) := by
    have bound : 1 ≤ slope (n+1) * x := by
      nlinarith [mul_le_mul_of_nonneg_left within (slopePositive (n+1)).le,
        congrArg (fun t => slope (n+1) * t) half]
    rw [p145_l35 (n := n+1) (by omega) ⟨by linarith, by linarith⟩, stairBand,
      max_eq_right (sub_nonneg.mpr bound)]
    nlinarith [congrArg (fun t => slope (n+1) * t) half]
  have right (x : ℝ) (after : dyadic n ≤ x) (within : x ≤ dyadic n + r) :
      Staircase x = dyadic n := by
    apply p145_l51 index ⟨after, ?_⟩
    apply (le_div_iff₀ (slopePositive n)).mpr
    have atLeastOne : 1 ≤ slope n := by
      unfold slope; linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]
    have factor : 3 * slope n ≤ 2 * slope (n+1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left within (slopePositive n).le,
      mul_le_mul_of_nonneg_right factor pos.le]
  have value : stairMap z = dyadic n := right _ le_rfl (by linarith)
  have good : r ∈ GoodRadii stairMap z ε := by
    refine ⟨pos, fun x near => ?_⟩
    change dist x.val (dyadic n) < r at near
    rw [Real.dist_eq, abs_lt] at near
    rw [value, stairMap, Real.dist_eq]
    rcases le_total x.val (dyadic n) with before | after
    · rw [left _ (by linarith [near.1]) before, abs_lt]
      constructor <;> nlinarith [mul_lt_mul_of_pos_left near.1 (slopePositive (n+1)),
        mul_le_mul_of_nonneg_left before (slopePositive (n+1)).le]
    rw [right _ after (by linarith [near.2]), sub_self, abs_zero]
    exact positive
  let boundary : Segment := ⟨dyadic n - r,
    by constructor <;> linarith [dyadicPositive (n+1)]⟩
  have sharp : ε ≤ dist (stairMap boundary) (stairMap z) := by
    rw [value, Real.dist_eq]
    change ε ≤ |Staircase (dyadic n - r) - dyadic n|
    rw [left _ le_rfl (by linarith), le_abs]
    right; linarith
  have upper := radiusUpper sharp
  rw [show dist boundary z = r by
    change dist (dyadic n - r) (dyadic n) = _
    rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos pos]] at upper
  have greatest : IsGreatest (GoodRadii stairMap z ε) r := ⟨good, upper⟩
  change radiusRatio stairMap z ε = _
  rw [radiusRatio, if_pos (show BddAbove _ from ⟨r, upper⟩), greatest.csSup_eq,
    div_eq_iff pos.ne', ← scale]
  congr 1
  unfold slope; rw [pow_succ]; ring
abbrev PositiveToleranceRatioAtDyadicKnot := p145_l67

theorem p145_l61_counterexample (n : ℕ) (index : 0 < n) :
    GoodRadii stairMap ⟨dyadic n, stairKnot n index⟩ 0 = ∅ ∧
      radiusRatio stairMap ⟨dyadic n, stairKnot n index⟩ 0 ≠ (2:ℝ)^n + 1/2 := by
  refine ⟨eq_empty_of_forall_notMem fun _ good => ?_, ?_⟩
  · have impossible := good.2 _ ((dist_self _).trans_lt good.1)
    exact dist_nonneg.not_gt impossible
  simp only [radiusRatio, zero_div, ite_self]
  exact ne_of_lt (by positivity)
abbrev ZeroToleranceDoesNotDefineAnAdmissibleRadius := p145_l61_counterexample

end OSearcoid.MetricSpaces.Chapter08
