import Laures.ABasicCourseInTopology.Chapter09.BundleLifting
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Metric Topology
open scoped unitInterval Classical

variable {n : ℕ} {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

-- Clamping the coordinates lets us pose a lifting problem on the whole
-- standard cube without changing the parameters in the smaller box.
private lemma clipBox (c : Box n) {r : ℝ} (hr : 0 < r) :
    ∃ q : C(Box n,Box n), (∀ z, dist (q z) c ≤ r) ∧ ∀ z, dist z c ≤ r → q z = z := by
  let clip (z : Box n) (i : Fin n) : I :=
    ⟨max ((c i).val - r) (min ((c i).val + r) (z i).val),
      (le_min (add_nonneg (c i).property.1 hr.le) (z i).property.1).trans (le_max_right _ _),
      max_le ((sub_le_self _ hr.le).trans (c i).property.2)
        ((min_le_right _ _).trans (z i).property.2)⟩
  have hc : Continuous clip := continuous_pi fun i =>
    (continuous_const.max (continuous_const.min (continuous_apply i).subtype_val)).subtype_mk _
  refine ⟨⟨clip,hc⟩,?_,?_⟩
  · intro z
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    change dist (clip z i) (c i) ≤ r
    rw [Subtype.dist_eq,Real.dist_eq,abs_le]
    have low : (c i).val - r ≤ (clip z i).val := le_max_left _ _
    have high : (clip z i).val ≤ (c i).val + r :=
      max_le (by linarith) (min_le_left _ _)
    constructor <;> linarith
  · intro z inside
    funext i
    have bound := (dist_pi_le_iff hr.le).mp inside i
    rw [Subtype.dist_eq,Real.dist_eq,abs_le] at bound
    apply Subtype.ext
    change max ((c i).val - r) (min ((c i).val + r) (z i).val) = (z i).val
    rw [min_eq_right (by linarith : (z i).val ≤ (c i).val + r),
      max_eq_right (by linarith : (c i).val - r ≤ (z i).val)]

private def throughFront (p : X → B) (motion : C(I × Box n,B)) (initial : C(Box n,X))
    (front : C(Box n,I)) :=
  ∃ F : C(I × Box n,X), (∀ z, F (0,z) = initial z) ∧
    ∀ t z, t ≤ front z → p (F (t,z)) = motion (t,z)

private lemma localAdvance {p : X → B} {U : Set B} (localLift : SerreFibration (U.restrictPreimage p))
    {motion : C(I × Box n,B)} {initial : C(Box n,X)} {front next : C(Box n,I)}
    (c : Box n) {r : ℝ} (hr : 0 < r) (reached : throughFront p motion initial front)
    (increasing : ∀ z, front z ≤ next z)
    (inside : ∀ z, dist z c ≤ r → ∀ t ∈ Icc (front z) (next z), motion (t,z) ∈ U)
    (outside : ∀ z ∉ ball c r, next z = front z) :
    throughFront p motion initial next := by
  obtain ⟨F,start,over⟩ := reached
  obtain ⟨q,nearby,fixed⟩ := clipBox c hr
  let seed : C(Box n,X) :=
    ⟨fun z => F (front z,z),F.continuous.comp (front.continuous.prodMk continuous_id)⟩
  have seedOver (z) : p (seed z) = motion (front z,z) := over _ z le_rfl
  let localSeed : C(Box n,↥(p ⁻¹' U)) :=
    ⟨fun z => ⟨seed (q z),show p (seed (q z)) ∈ U by
      rw [seedOver]
      exact inside _ (nearby z) _ ⟨le_rfl,increasing _⟩⟩,
      (seed.continuous.comp q.continuous).subtype_mk _⟩
  let clock (s : I) (z : Box n) : I :=
    ⟨min (next z).val ((front z).val + s.val),
      le_min (next z).property.1 (add_nonneg (front z).property.1 s.property.1),
      (min_le_left _ _).trans (next z).property.2⟩
  have between (s z) : clock s z ∈ Icc (front z) (next z) := by
    change min (next z).val ((front z).val + s.val) ∈ Icc (front z).val (next z).val
    exact ⟨le_min (show (front z).val ≤ (next z).val from increasing z)
      (le_add_of_nonneg_right s.property.1),min_le_left _ _⟩
  have clockZero (z) : clock 0 z = front z := by
    apply Subtype.ext
    change min (next z).val ((front z).val + 0) = (front z).val
    rw [add_zero,min_eq_right (show (front z).val ≤ (next z).val from increasing z)]
  have hq : Continuous (fun w : I × Box n => q w.2) := q.continuous.comp continuous_snd
  have hclock : Continuous (fun w : I × Box n => clock w.1 (q w.2)) :=
    ((next.continuous.comp hq).subtype_val.min
      ((front.continuous.comp hq).subtype_val.add continuous_fst.subtype_val)).subtype_mk _
  let localMotion : C(I × Box n,↥U) :=
    ⟨fun w => ⟨motion (clock w.1 (q w.2),q w.2),inside _ (nearby w.2) _ (between _ _)⟩,
      (motion.continuous.comp (hclock.prodMk hq)).subtype_mk _⟩
  obtain ⟨lift,projects,starts⟩ := localLift.2 n localSeed localMotion (by
    intro z
    apply Subtype.ext
    change motion (clock 0 (q z),q z) = p (seed (q z))
    rw [clockZero,seedOver])
  -- Read the local lift at elapsed time, not at the end of a constant
  -- trajectory. When the fronts agree even an arbitrary lift reads its seed.
  let elapsed : C(I × Box n,I) :=
    ⟨fun w => projIcc 0 1 zero_le_one (min w.1.val (next w.2).val - (front w.2).val),
      continuous_projIcc.comp ((continuous_fst.subtype_val.min
        (next.continuous.comp continuous_snd).subtype_val).sub
          (front.continuous.comp continuous_snd).subtype_val)⟩
  let update : C(I × Box n,X) := ⟨fun w => (lift (elapsed w,w.2)).val,
    (lift.continuous.comp (elapsed.continuous.prodMk continuous_snd)).subtype_val⟩
  have noMove (t : I) (z : Box n) (near : dist z c ≤ r)
      (early : min t.val (next z).val ≤ (front z).val) : update (t,z) = seed z := by
    have zero : elapsed (t,z) = 0 := projIcc_of_le_left zero_le_one (sub_nonpos.mpr early)
    change (lift (elapsed (t,z),z)).val = seed z
    rw [zero,starts]
    exact congrArg seed (fixed z near)
  let patch : C(I × Box n,X) :=
    ⟨fun w => if dist w.2 c ≤ r then update w else seed w.2,
      Continuous.if_le update.continuous (seed.continuous.comp continuous_snd)
        (continuous_snd.dist continuous_const) continuous_const (by
          rintro ⟨t,z⟩ h
          change dist z c = r at h
          apply noMove t z h.le
          rw [outside z (fun member => (mem_ball.mp member).ne h)]
          exact min_le_right _ _)⟩
  have seam (w : I × Box n) (h : w.1 = front w.2) : F w = patch w := by
    rcases w with ⟨t,z⟩
    change t = front z at h
    subst t
    change seed z = if dist z c ≤ r then update (front z,z) else seed z
    split
    · exact (noMove (front z) z (by assumption) (min_le_left _ _)).symm
    · rfl
  refine ⟨⟨fun w => if w.1 ≤ front w.2 then F w else patch w,
    Continuous.if_le F.continuous patch.continuous continuous_fst
      (front.continuous.comp continuous_snd) seam⟩,?_,?_⟩
  · intro z
    exact (if_pos (show (0 : I) ≤ front z from bot_le)).trans (start z)
  · intro t z before
    change p (if t ≤ front z then F (t,z) else patch (t,z)) = motion (t,z)
    by_cases early : t ≤ front z
    · rw [if_pos early,over t z early]
    have near : dist z c ≤ r := by
      by_contra! far
      rw [outside z (fun member => far.not_ge (mem_ball.mp member).le)] at before
      exact early before
    have advanced : clock (elapsed (t,z)) z = t := by
      have gap : t.val - (front z).val ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (show (front z).val ≤ t.val from (lt_of_not_ge early).le),
          (sub_le_self _ (front z).property.1).trans t.property.2⟩
      apply Subtype.ext
      change min (next z).val ((front z).val +
        (projIcc 0 1 zero_le_one (min t.val (next z).val - (front z).val)).val) = t.val
      have le : t.val ≤ (next z).val := before
      rw [min_eq_left le,projIcc_of_mem _ gap]
      change min (next z).val ((front z).val + (t.val - (front z).val)) = t.val
      rw [show (front z).val + (t.val - (front z).val) = t.val by ring,min_eq_right le]
    rw [if_neg early,show patch (t,z) = update (t,z) from if_pos near]
    have result := congrArg Subtype.val (congrFun projects (elapsed (t,z),z))
    change p (update (t,z)) = motion (clock (elapsed (t,z)) (q z),q z) at result
    rwa [fixed z near,advanced] at result

theorem p207_l12 (p : C(X,B))
    (cover : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ SerreFibration (U.restrictPreimage p)) :
    SerreFibration p := by
  choose region opened covers localLift using cover
  refine ⟨p.continuous,fun n initial motion start => ?_⟩
  have zero : throughFront p motion initial (ContinuousMap.const _ 0) := by
    refine ⟨⟨fun w => initial w.2,initial.continuous.comp continuous_snd⟩,fun _ => rfl,?_⟩
    intro t z h
    have low : t = 0 := le_antisymm h bot_le
    subst t
    exact (start z).symm
  obtain ⟨F,starts,over⟩ := liftByFronts motion region opened covers
    (throughFront p motion initial) zero (fun c _ hr b _ _ reached increasing inside unchanged =>
      localAdvance (localLift b) c hr reached increasing inside
        (fun z outside => (unchanged z outside).self_of_nhds))
  exact ⟨F,funext fun w => over w.1 w.2 le_top,starts⟩
abbrev SerreFibrationOfOpenCover := @p207_l12

end Laures.ABasicCourseInTopology.Chapter09
