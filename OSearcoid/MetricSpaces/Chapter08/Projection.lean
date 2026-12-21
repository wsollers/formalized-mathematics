import OSearcoid.MetricSpaces.Chapter08.Limits
import OSearcoid.MetricSpaces.Chapter02.Nearest

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric Chapter01 Chapter02 Chapter03
open scoped Topology

theorem exercise_8_15 {S A : Set ℝ} (inhabited : S.Nonempty) (closed : IsClosed S)
    (f : A → S) (nearest : ∀ a, Nearest a.val S (f a).val)
    (unique : ∀ a : A, ∀ b, Nearest a.val S b → b = (f a).val) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro a ε positive
  let far := S \ ball (f a).val ε
  have outside : (f a).val ∉ far := fun member => member.2 (mem_ball_self positive)
  have minimal (x : A) (s : ℝ) (member : s ∈ S) : dist x.val (f x).val ≤ dist x.val s :=
    (isMinOn_iff.mp ((p050_l10 _ _ _).mp (nearest x)).2) s member
  rcases far.eq_empty_or_nonempty with empty | candidates
  · refine ⟨1, zero_lt_one, fun b _ => ?_⟩
    by_contra separated
    have member : (f b).val ∈ far := ⟨(f b).property, separated⟩
    rw [empty] at member
    exact member
  obtain ⟨s, member, attains⟩ := (closed.sdiff isOpen_ball).exists_infDist_eq_dist candidates a.val
  have gap : dist a.val (f a).val < dist a.val s := by
    apply (minimal a s member.1).lt_of_ne
    intro equality
    have also : Nearest a.val S s := (p050_l10 _ _ _).mpr
      ⟨member.1, isMinOn_iff.mpr fun y inside => equality.symm.trans_le (minimal a y inside)⟩
    exact outside (unique a s also ▸ member)
  refine ⟨(dist a.val s - dist a.val (f a).val)/2, half_pos (sub_pos.mpr gap), fun b near => ?_⟩
  by_contra separated
  have farB : (f b).val ∈ far := ⟨(f b).property, separated⟩
  have lower := infDist_le_dist_of_mem (x := a.val) farB
  rw [attains] at lower
  change dist b.val a.val < _ at near
  linarith [dist_triangle a.val b.val (f b).val, dist_comm a.val b.val,
    minimal b _ (f a).property, dist_triangle b.val a.val (f a).val]
abbrev UniqueNearestSelectionToAClosedRealSetIsContinuous := @exercise_8_15

def targetRays : Set Plane := {p | (p 0 = -1 ∧ p 1 = 0) ∨ (p 0 = 1 ∧ 0 < p 1)}
def sourceRay : Set Plane := {p | p 0 = 0 ∧ 0 ≤ p 1}
def chosenPoint (a : sourceRay) : targetRays :=
  if zero : a.val 1 = 0 then ⟨!₂[-1,0], Or.inl ⟨rfl, rfl⟩⟩
  else ⟨!₂[1,a.val 1], Or.inr ⟨rfl, lt_of_le_of_ne a.property.2 (Ne.symm zero)⟩⟩

theorem unitGap (a : sourceRay) (p : Plane) (member : p ∈ targetRays) :
    1 ≤ dist a.val p ∧ (dist a.val p = 1 ↔ p = (chosenPoint a).val) := by
  have squared : dist a.val p ^ 2 = 1 + (p 1 - a.val 1)^2 := by
    rw [example_1_1_8.1, Real.sq_sqrt (by positivity), a.property.1]
    rcases member with left | right
    · rw [left.1]; ring
    rw [right.1]; ring
  have lower : 1 ≤ dist a.val p := by nlinarith [dist_nonneg (x := a.val) (y := p),
    sq_nonneg (p 1 - a.val 1)]
  refine ⟨lower, ?_⟩
  have equalHeight : dist a.val p = 1 ↔ p 1 = a.val 1 := by
    constructor
    · intro equality
      have vanish : (p 1 - a.val 1)^2 = 0 := by rw [equality] at squared; linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp vanish)
    intro equality; rw [equality, sub_self] at squared; nlinarith
  rw [equalHeight]
  constructor
  · intro height
    rcases member with left | right
    · rw [chosenPoint, dif_pos (height.symm.trans left.2)]
      ext i; fin_cases i
      · exact left.1
      exact left.2
    rw [chosenPoint, dif_neg (ne_of_gt (right.2.trans_eq height))]
    ext i; fin_cases i
    · exact right.1
    exact height
  rintro rfl
  unfold chosenPoint; split
  · next zero => exact zero.symm
  rfl

theorem exercise_8_16 : sourceRay.Nonempty ∧ targetRays.Nonempty ∧
    (∀ a : sourceRay, Nearest a.val targetRays (chosenPoint a).val ∧
      ∀ p, Nearest a.val targetRays p → p = (chosenPoint a).val) ∧ ¬ Continuous chosenPoint := by
  let origin : sourceRay := ⟨0, by simp [sourceRay]⟩
  refine ⟨⟨_, origin.property⟩, ⟨_, (chosenPoint origin).property⟩, fun a => ?_, ?_⟩
  · have one := ((unitGap a _ (chosenPoint a).property).2.mpr rfl)
    refine ⟨(p050_l10 _ _ _).mpr ⟨(chosenPoint a).property,
      isMinOn_iff.mpr fun y member => one.trans_le (unitGap a y member).1⟩, fun p near => ?_⟩
    have upper : dist a.val p ≤ dist a.val (chosenPoint a).val :=
      isMinOn_iff.mp ((p050_l10 _ _ _).mp near).2 _ (chosenPoint a).property
    exact (unitGap a p near.1).2.mp (le_antisymm (upper.trans_eq one) (unitGap a p near.1).1)
  intro continuous
  obtain ⟨δ, pos, maps⟩ := Metric.continuousAt_iff.mp (continuous.continuousAt (x := origin))
    1 zero_lt_one
  let a : sourceRay := ⟨!₂[0,δ/2], ⟨rfl, (half_pos pos).le⟩⟩
  have close : dist a origin < δ := by
    change dist (!₂[0,δ/2] : Plane) 0 < δ
    rw [example_1_1_8.1]
    simpa [Real.sqrt_sq_eq_abs, abs_of_pos (half_pos pos)] using half_lt_self pos
  have conflict := (planeGaps (chosenPoint a).val (chosenPoint origin).val).1.trans_lt (maps close)
  norm_num [chosenPoint, a, origin, (half_pos pos).ne'] at conflict
abbrev UniqueNearestProjectionCanJumpForANonclosedPlanarSet := exercise_8_16

end OSearcoid.MetricSpaces.Chapter08
