import Laures.ABasicCourseInTopology.Chapter07.Link
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Set ContinuousMap
open scoped unitInterval

namespace Bridge

private abbrev base : Circle := 1
private abbrev D := Link base base
private abbrev W := CircleWedge base base
private def mark (_ : Unit) : Circle := base

-- Run in along the interval, around the second circle, and back out.
private def clip (s : ℝ) : I := projIcc 0 1 zero_le_one s

private lemma clip_val (s : I) : clip s.val = s :=
  projIcc_of_mem _ s.property

private def walk : C(ℝ,D) := by
  have clipContinuous : Continuous clip := continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))
  let a : C(ℝ,D) := ⟨fun u => edge base base (clip (1 + u)),
    (edge base base).continuous.comp (clipContinuous.comp (continuous_const.add continuous_id))⟩
  let b : C(ℝ,D) := ⟨fun u => right base base (turn (clip u)),
    (right base base).continuous.comp (turn_identification.continuous.comp clipContinuous)⟩
  let c : C(ℝ,D) := ⟨fun u => edge base base (clip (2 - u)),
    (edge base base).continuous.comp (clipContinuous.comp (continuous_const.sub continuous_id))⟩
  have leftEnd : clip 0 = 0 := clip_val 0
  have rightEnd : clip 1 = 1 := clip_val 1
  refine ⟨fun u => if u ≤ 0 then a u else if u ≤ 1 then b u else c u,
    Continuous.if_le a.continuous (Continuous.if_le b.continuous c.continuous
      continuous_id continuous_const ?_) continuous_id continuous_const ?_⟩
  · intro u h
    change u = 1 at h
    change right base base (turn (clip u)) = edge base base (clip (2 - u))
    rw [h,show (2 : ℝ) - 1 = 1 by norm_num,rightEnd,p041_l30.2]
    exact finish base base
  · intro u h
    change u = 0 at h
    change a u = if u ≤ 1 then b u else c u
    rw [h,if_pos zero_le_one]
    change edge base base (clip (1 + 0)) = right base base (turn (clip 0))
    rw [add_zero,rightEnd,leftEnd,p041_l30.1]
    exact (finish base base).symm

private lemma readWalk (u : ℝ) : walk u =
    if u ≤ 0 then edge base base (clip (1 + u)) else
    if u ≤ 1 then right base base (turn (clip u)) else edge base base (clip (2 - u)) := rfl

private lemma middle (s : I) : walk s.val = right base base (turn s) := by
  rw [readWalk,if_pos s.property.2,clip_val]
  split
  · have h : s = 0 := Subtype.ext (le_antisymm (by assumption) s.property.1)
    rw [h,Set.Icc.coe_zero,add_zero,show clip 1 = 1 from clip_val 1,p041_l30.1]
    exact (finish base base).symm
  · rfl

-- At time t the two trips along the interval start and end at edge(t).
-- At t = 1 there is no trip left, so the parametrization is the identity.
private theorem slide :
    ∃ R : C(Circle,Paths D), (∀ t, R base t = edge base base t) ∧
      ∀ z, R z 1 = right base base z := by
  let H : C(I × I,D) := ⟨fun z =>
    walk ((3 - 2 * z.1.val) * z.2.val + (z.1.val - 1)),by fun_prop⟩
  have startAt (t : I) : H (t,0) = edge base base t := by
    change walk ((3 - 2 * t.val) * (0 : I).val + (t.val - 1)) = _
    rw [Set.Icc.coe_zero,mul_zero,zero_add,readWalk,if_pos (sub_nonpos.mpr t.property.2),
      show 1 + (t.val - 1) = t.val by ring,clip_val]
  have endAt (t : I) : H (t,1) = edge base base t := by
    change walk ((3 - 2 * t.val) * (1 : I).val + (t.val - 1)) = _
    rw [Set.Icc.coe_one,mul_one,show 3 - 2 * t.val + (t.val - 1) = 2 - t.val by ring]
    rcases t.property.2.eq_or_lt with h|h
    · have eq : t = 1 := Subtype.ext h
      rw [eq,Set.Icc.coe_one,show (2 : ℝ) - 1 = (1 : I).val by norm_num,middle,p041_l30.2]
      exact finish base base
    · rw [readWalk,if_neg (by linarith : ¬ 2 - t.val ≤ 0),
        if_neg (by linarith : ¬ 2 - t.val ≤ 1),sub_sub_cancel,clip_val]
  obtain ⟨loops,reads,_⟩ := descendCircle H.curry fun t => (startAt t).trans (endAt t).symm
  let R : C(Circle,Paths D) :=
    (⟨fun z : Circle × I => loops z.2 z.1,loops.uncurry.continuous.comp continuous_swap⟩ :
      C(Circle × I,D)).curry
  refine ⟨R,?_,?_⟩
  · intro t
    change loops t 1 = _
    rw [← p041_l30.1,reads]
    exact startAt t
  · intro z
    obtain ⟨s,rfl⟩ := turn_identification.surjective z
    change loops 1 (turn s) = _
    rw [reads]
    change walk ((3 - 2 * (1 : I).val) * s.val + ((1 : I).val - 1)) = _
    rw [Set.Icc.coe_one,show (3 - 2 * (1 : ℝ)) * s.val + (1 - 1) = s.val by ring,middle]

private theorem shrink : Nonempty (D ≃ₕ W) := by
  obtain ⟨R,atBase,atOne⟩ := slide
  let L := left base base
  let E := edge base base
  let i := pushLeft mark mark
  let j := pushRight mark mark
  have meet : i base = j base := pushCommutes mark mark ()
  let collapse : C(D,W) := desc base base i j (.const I (i base)) rfl meet.symm
  let expand : C(W,D) := pushDesc mark mark L
    ⟨fun z => R z 0,(continuous_eval_const 0).comp R.continuous⟩
    (funext fun _ => (start base base).trans (atBase 0).symm)
  let along : C(I,Paths D) :=
    (⟨fun z : I × I => E (z.1 * z.2),by fun_prop⟩ : C(I × I,D)).curry
  let H : C(D,Paths D) := desc base base (p110_l09.comp L) R along
    (ContinuousMap.ext fun t => by
      change L base = E (0 * t)
      rw [zero_mul]
      exact start base base)
    (ContinuousMap.ext fun t => by
      change R base t = E (1 * t)
      rw [one_mul]
      exact atBase t)
  -- After the interval is collapsed the same motion agrees at the wedge point.
  let K : C(W,Paths W) := pushDesc mark mark (p110_l09.comp i)
    (⟨fun z : Circle × I => collapse (R z.1 z.2),by fun_prop⟩ : C(Circle × I,W)).curry
    (funext fun _ => ContinuousMap.ext fun t => congrArg collapse (atBase t).symm)
  refine ⟨{ toFun := collapse, invFun := expand
            left_inv := ⟨{
              toFun := fun z => H z.2 z.1
              continuous_toFun := H.uncurry.continuous.comp continuous_swap
              map_zero_left := ?_
              map_one_left := ?_ }⟩
            right_inv := ⟨{
              toFun := fun z => K z.2 z.1
              continuous_toFun := K.uncurry.continuous.comp continuous_swap
              map_zero_left := ?_
              map_one_left := ?_ }⟩ }⟩
  · exact casesLink base base (fun z => H z 0 = expand (collapse z))
      (fun _ => rfl) (fun _ => rfl) (fun s => by
        change E (s * 0) = L base
        rw [mul_zero]
        exact (start base base).symm)
  · exact casesLink base base (fun z => H z 1 = z) (fun _ => rfl) atOne
      (fun s => by change E (s * 1) = E s; rw [mul_one])
  · intro z
    induction z using Quot.ind with
    | _ z => cases z <;> rfl
  · intro z
    induction z using Quot.ind with
    | _ z =>
      cases z with
      | inl _ => rfl
      | inr z => exact congrArg collapse (atOne z)

end Bridge

-- Supplied proof, §7.3, printed p. 148 (PDF 155:15–17).
def p155_l16 : Axes 1 1 ≃ₕ Bridge.Link (1 : Circle) (1 : Circle) :=
  (axesHomeo 1 1).symm.toHomotopyEquiv.trans (Classical.choice Bridge.shrink).symm
abbrev TorusAxesLinkedCircles := p155_l16

end Laures.ABasicCourseInTopology.Chapter07
