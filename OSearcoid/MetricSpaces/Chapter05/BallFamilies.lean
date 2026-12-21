import OSearcoid.MetricSpaces.Chapter05.Balls
import OSearcoid.MetricSpaces.Chapter01.Questions
import Mathlib.Order.Interval.Set.OrderIso

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01

private theorem bendStrict : StrictMono bend := by
  intro x y before
  unfold bend
  split_ifs <;> nlinarith [sq_nonneg x, sq_nonneg y]

private theorem bendOnto : Function.Surjective bend := by
  intro x
  rcases lt_or_ge x 0 with negative | nonnegative
  · exact ⟨x, by simp [bend, negative]⟩
  exact ⟨√x, by rw [bend, if_neg (not_lt.mpr (Real.sqrt_nonneg _)), Real.sq_sqrt nonnegative]⟩

private def bendOrder : ℝ ≃o ℝ :=
  { Equiv.ofBijective bend ⟨p296_l08, bendOnto⟩ with map_rel_iff' := bendStrict.le_iff_le }

theorem p099_l48 (a b : ℝ) :
    (letI := exercise_1_15.toSpace; dist a b) = dist (bend a) (bend b) := by
  change (if a < 0 then if b < 0 then |b-a| else b^2-a
    else if b < 0 then a^2-b else |b^2-a^2|) = |bend a-bend b|
  unfold bend
  split_ifs
  · exact abs_sub_comm _ _
  · rw [abs_of_neg (by nlinarith [sq_nonneg b] : a-b^2 < 0)]; ring
  · rw [abs_of_nonneg (by nlinarith [sq_nonneg a] : 0 ≤ a^2-b)]
  exact abs_sub_comm _ _
abbrev StretchingDistanceIsPulledBackAlongBend := p099_l48

private theorem realFamily (e : ℝ ≃o ℝ) :
    ballFamily (fun x y => dist (e x) (e y)) =
      {B | ∃ a b : ℝ, a < b ∧ B = Ioo a b} := by
  have formula (x r : ℝ) :
      {y | dist (e x) (e y) < r} = e ⁻¹' ball (e x) r := by
    ext y
    rw [mem_setOf_eq, mem_preimage, mem_ball, dist_comm]
  apply Subset.antisymm
  · rintro _ ⟨x, r, positive, rfl⟩
    rw [formula, Real.ball_eq_Ioo, e.preimage_Ioo]
    exact ⟨_, _, e.symm.strictMono (by linarith), rfl⟩
  rintro _ ⟨a, b, order, rfl⟩
  obtain ⟨positive, midpoint⟩ := example_5_1_2_open (e.strictMono order)
  refine ⟨e.symm ((e a + e b)/2), _, positive, ?_⟩
  rw [formula, e.apply_symm_apply, ← midpoint, e.preimage_Ioo, e.symm_apply_apply,
    e.symm_apply_apply]

theorem exercise_5_12 :
    (letI := exercise_1_15.toSpace; ballFamily (dist : ℝ → ℝ → ℝ)) =
      ballFamily (dist : ℝ → ℝ → ℝ) := by
  have formula : (letI := exercise_1_15.toSpace; (dist : ℝ → ℝ → ℝ)) =
      (fun a b => dist (bendOrder a) (bendOrder b)) :=
    funext fun a => funext (p099_l48 a)
  exact (congrArg ballFamily formula).trans
    ((realFamily bendOrder).trans (realFamily (OrderIso.refl ℝ)).symm)
abbrev HalfQuadraticStretchGivesExactlyTheUsualRealBalls := exercise_5_12

theorem p092_l20 :
    Function.Injective bend ∧ (fun x y => dist (bend x) (bend y)) ≠ (dist : ℝ → ℝ → ℝ) ∧
    ballFamily (fun x y => dist (bend x) (bend y)) = ballFamily (dist : ℝ → ℝ → ℝ) := by
  refine ⟨p296_l08, ?_, (realFamily bendOrder).trans (realFamily (OrderIso.refl ℝ)).symm⟩
  intro equal
  have test := congrFun (congrFun equal 0) 2
  norm_num [bend, Real.dist_eq] at test
abbrev InjectivePullbackCanPreserveTheUnlabelledFamily := p092_l20

private abbrev Four := Bool × Bool
private def oppositeGap (mate : Four → Four) (x y : Four) : ℝ :=
  if x = y then 0 else if mate x = y then 2 else 1

private theorem oppositeMetric (mate : Four → Four) (twice : Function.Involutive mate) :
    IsMetric (oppositeGap mate) := by
  constructor
  · intro x y; unfold oppositeGap; split_ifs <;> norm_num
  · intro x y; unfold oppositeGap; split_ifs <;> simp_all
  · intro x y
    have exchange : mate x = y ↔ mate y = x := by
      constructor <;> rintro rfl <;> exact twice _
    simp only [oppositeGap, exchange, eq_comm (a := x) (b := y)]
  intro x y z
  by_cases first : x = y
  · subst y; simp [oppositeGap]
  by_cases second : y = z
  · subst z; simp [oppositeGap]
  unfold oppositeGap
  split_ifs <;> norm_num

private theorem allCenters (mate : Four → Four) (twice : Function.Involutive mate)
    (moves : ∀ x, mate x ≠ x) (r : ℝ) (positive : 0 < r) :
    range (fun x => {y | oppositeGap mate x y < r}) =
      if r ≤ 1 then range (fun x : Four => ({x} : Set Four))
      else if r ≤ 2 then range (fun x : Four => ({x} : Set Four)ᶜ)
      else {univ} := by
  have form (x : Four) : {y | oppositeGap mate x y < r} =
      if r ≤ 1 then {x} else if r ≤ 2 then ({mate x} : Set Four)ᶜ else univ := by
    ext y
    by_cases same : x = y
    · subst y; split_ifs <;> simp [oppositeGap, positive, (moves x).symm]
    by_cases paired : mate x = y <;> split_ifs <;>
      simp [oppositeGap, same, same.symm, paired, eq_comm] <;> grind
  simp_rw [form]
  split_ifs
  · rfl
  · ext B
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨mate x, rfl⟩
    rintro ⟨x, rfl⟩; exact ⟨mate x, by rw [twice x]⟩
  simp

theorem p092_l20_radii :
    ∃ (d : (Bool × Bool) → (Bool × Bool) → ℝ) (f : Bool × Bool → Bool × Bool),
      IsMetric d ∧ Function.Injective f ∧ IsMetric (fun a b => d (f a) (f b)) ∧
      d ≠ (fun a b => d (f a) (f b)) ∧
      ∀ r > 0, range (fun x => {y | d x y < r}) =
        range (fun x => {y | d (f x) (f y) < r}) := by
  let across (x : Four) := (!x.1, x.2)
  let upward (x : Four) := (x.1, !x.2)
  have involutive : Function.Involutive across := by intro x; simp [across]
  have other : Function.Involutive upward := by intro x; simp [upward]
  have swap : (fun a b => oppositeGap across (Prod.swap a) (Prod.swap b)) =
      oppositeGap upward := by
    funext a b
    have mate : across (Prod.swap a) = Prod.swap (upward a) := rfl
    simp only [oppositeGap, mate, Prod.swap_injective.eq_iff]
  have metric := oppositeMetric across involutive
  refine ⟨oppositeGap across, Prod.swap, metric, Prod.swap_injective,
    pullMetric metric _ Prod.swap_injective, ?_, ?_⟩
  · intro equal
    have test := congrFun (congrFun equal (false,false)) (true,false)
    norm_num [oppositeGap, across] at test
  intro r positive
  have fixedAcross (x : Four) : across x ≠ x := by
    rintro equal
    have same := congrArg Prod.fst equal
    cases x with | mk a b => cases a <;> simp [across] at same
  have fixedUp (x : Four) : upward x ≠ x := by
    rintro equal
    have same := congrArg Prod.snd equal
    cases x with | mk a b => cases b <;> simp [upward] at same
  have point (x y : Four) := congrFun (congrFun swap x) y
  simp only [point, allCenters across involutive fixedAcross r positive,
    allCenters upward other fixedUp r positive]
abbrev RadiusLabelsAloneStillDoNotDetermineTheMetric := p092_l20_radii

end OSearcoid.MetricSpaces.Chapter05
