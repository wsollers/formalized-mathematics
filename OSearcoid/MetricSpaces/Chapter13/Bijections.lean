import OSearcoid.MetricSpaces.Chapter13.Spaces

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Function Metric

def p258_l22 : Set ℝ :=
  {x | ∃ n : ℕ, x ∈ Ioo (3*n : ℝ) (3*n+1) ∨ x = 3*n+2}
abbrev OpenBlocksWithOneIsolatedPointPerGap := p258_l22

def p258_l26 : Set ℝ := insert 1 (p258_l22 \ {2})
abbrev MoveTheFirstIsolatedPointToTheRightEndpoint := p258_l26

private theorem splitBlocks {x : ℝ} :
    x ∈ p258_l22 ↔ x ∈ Ioo 0 1 ∨ x = 2 ∨ x-3 ∈ p258_l22 := by
  constructor
  · rintro ⟨_ | n, member⟩
    · simp only [Nat.cast_zero, mul_zero, zero_add] at member
      exact member.imp_right Or.inl
    right; right
    refine ⟨n, ?_⟩
    rw [Nat.cast_succ] at member
    rcases member with ⟨lower, upper⟩ | equal
    · exact Or.inl ⟨by linarith, by linarith⟩
    exact Or.inr (by linarith)
  rintro (head | point | ⟨n, member⟩)
  · exact ⟨0, Or.inl (by simpa using head)⟩
  · exact ⟨0, Or.inr (by simpa using point)⟩
  refine ⟨n+1, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  rcases member with ⟨lower, upper⟩ | equal
  · exact Or.inl ⟨by linarith, by linarith⟩
  exact Or.inr (by linarith)

private theorem blockPositive {x : ℝ} (member : x ∈ p258_l22) : 0 < x := by
  obtain ⟨n, interval | point⟩ := member
  · exact lt_of_le_of_lt (by positivity) interval.1
  rw [point]; positivity

private theorem splitMoved {y : ℝ} :
    y ∈ p258_l26 ↔ y ∈ Ioc 0 1 ∨ y-3 ∈ p258_l22 := by
  constructor
  · rintro (rfl | ⟨member, different⟩)
    · exact Or.inl ⟨zero_lt_one, le_rfl⟩
    rcases splitBlocks.mp member with interval | point | later
    · exact Or.inl ⟨interval.1, interval.2.le⟩
    · exact (different point).elim
    exact Or.inr later
  rintro (⟨lower, upper⟩ | later)
  · rcases upper.eq_or_lt with rfl | strict
    · exact Or.inl rfl
    exact Or.inr ⟨splitBlocks.mpr (Or.inl ⟨lower, strict⟩), show y ≠ 2 by linarith⟩
  exact Or.inr ⟨splitBlocks.mpr (Or.inr (Or.inr later)),
    show y ≠ 2 by linarith [blockPositive later]⟩

private theorem blockGap {x : ℝ} (member : x ∈ p258_l22) :
    x ∈ Ioo 0 1 ∨ x = 2 ∨ 3 < x := by
  rcases splitBlocks.mp member with interval | point | later
  · exact Or.inl interval
  · exact Or.inr (Or.inl point)
  exact Or.inr (Or.inr (by linarith [blockPositive later]))

def p258_l27 (x : ℝ) := if x = 2 then 1 else x
abbrev MoveTwoToOne := p258_l27

theorem question_13_6_5_forward :
    ContinuousOn p258_l27 p258_l22 ∧ BijOn p258_l27 p258_l22 p258_l26 := by
  have noOne : 1 ∉ p258_l22 := by
    intro member
    rcases blockGap member with interval | point | later
    · exact (lt_irrefl _) interval.2
    · norm_num at point
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have taper : Continuous (fun x : ℝ => x - max 0 (1 - |x-2|)) := by fun_prop
    apply taper.continuousOn.congr
    intro x member
    change p258_l27 x = x - max 0 (1 - |x-2|)
    rcases blockGap member with interval | rfl | later
    · rw [p258_l27, if_neg (by linarith [interval.2]), abs_of_neg (by linarith [interval.2]),
        max_eq_left (by linarith [interval.2]), sub_zero]
    · norm_num [p258_l27]
    rw [p258_l27, if_neg (by linarith), abs_of_pos (by linarith),
      max_eq_left (by linarith), sub_zero]
  · intro x member
    unfold p258_l27
    split
    · exact Or.inl rfl
    next different => exact Or.inr ⟨member, different⟩
  · intro x hx y hy same
    unfold p258_l27 at same
    split_ifs at same with left right
    · exact left.trans right.symm
    · exact (noOne (same.symm ▸ hy)).elim
    · exact (noOne (same ▸ hx)).elim
    exact same
  rintro y (rfl | ⟨member, different⟩)
  · exact ⟨2, splitBlocks.mpr (Or.inr (Or.inl rfl)), if_pos rfl⟩
  exact ⟨y, member, if_neg different⟩
abbrev RelocatingTheFirstIsolatedPointIsAContinuousBijection := question_13_6_5_forward

def p258_l29 (y : ℝ) := if y ≤ 2 then y/2 else if y ≤ 4 then (y-2)/2 else y-3
abbrev PackTwoInitialBlocksAndShiftTheRest := p258_l29

private theorem movedCases {y : ℝ} (member : y ∈ p258_l26) :
    (y ∈ Ioc 0 1 ∧ p258_l29 y = y/2) ∨
    (y ∈ Ioo 3 4 ∧ p258_l29 y = (y-2)/2) ∨
    (4 < y ∧ y-3 ∈ p258_l22 ∧ p258_l29 y = y-3) := by
  rcases splitMoved.mp member with interval | later
  · exact Or.inl ⟨interval, if_pos (by linarith [interval.2])⟩
  have positive := blockPositive later
  rw [p258_l29, if_neg (by linarith)]
  right
  by_cases early : y ≤ 4
  · have upper : y < 4 := by
      rcases blockGap later with first | point | tail
      · linarith [first.2]
      · linarith
      linarith
    exact Or.inl ⟨⟨by linarith, upper⟩, if_pos early⟩
  exact Or.inr ⟨not_le.mp early, later, if_neg early⟩

theorem question_13_6_5_backward :
    ContinuousOn p258_l29 p258_l26 ∧ BijOn p258_l29 p258_l26 p258_l22 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun y : p258_l26 =>
      if y.val ≤ 2 then y.val/2 else if y.val ≤ 4 then (y.val-2)/2 else y.val-3)
    refine Continuous.if_le (by fun_prop) ?_ continuous_subtype_val continuous_const ?_
    · exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
        (by intro y equal; change y.val = 4 at equal; linarith)
    intro y equal
    change y.val = 2 at equal
    rcases splitMoved.mp y.property with early | later
    · linarith [early.2]
    linarith [blockPositive later]
  · intro y member
    rcases movedCases member with ⟨⟨lower, upper⟩, first⟩ | ⟨⟨lower, upper⟩, second⟩ | ⟨_, later, last⟩
    · exact splitBlocks.mpr (Or.inl ⟨by linarith, by linarith⟩)
    · exact splitBlocks.mpr (Or.inl ⟨by linarith, by linarith⟩)
    rwa [last]
  · intro x hx y hy equal
    rcases movedCases hx with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _, _⟩ <;>
      rcases movedCases hy with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _, _⟩ <;> linarith
  intro x member
  rcases blockGap member with ⟨lower, upper⟩ | rfl | later
  · by_cases early : x ≤ 1/2
    · refine ⟨2*x, splitMoved.mpr (Or.inl ⟨by linarith, by linarith⟩), ?_⟩
      rw [p258_l29, if_pos (by linarith)]; ring
    refine ⟨2*x+2, splitMoved.mpr (Or.inr (splitBlocks.mpr
      (Or.inl ⟨by linarith, by linarith⟩))), ?_⟩
    rw [p258_l29, if_neg (by linarith), if_pos (by linarith)]; ring
  · exact ⟨5, splitMoved.mpr (Or.inr (by norm_num; exact member)), by norm_num [p258_l29]⟩
  refine ⟨x+3, splitMoved.mpr (Or.inr (by simpa using member)), ?_⟩
  rw [p258_l29, if_neg (by linarith), if_neg (by linarith), add_sub_cancel_right]
abbrev PackingTheFirstTwoBlocksGivesAContinuousBijectionBack := question_13_6_5_backward

theorem p258_l47 (n : ℕ) : IsOpen (Subtype.val ⁻¹' ({3*(n:ℝ)+2} : Set ℝ) : Set p258_l22) := by
  have same : (Subtype.val ⁻¹' ({3*(n:ℝ)+2} : Set ℝ) : Set p258_l22) =
      Subtype.val ⁻¹' Ioo (3*(n:ℝ)+1) (3*(n:ℝ)+3) := by
    ext x
    change x.val = 3*(n:ℝ)+2 ↔ 3*(n:ℝ)+1 < x.val ∧ x.val < 3*(n:ℝ)+3
    refine ⟨fun equal => by constructor <;> linarith, ?_⟩
    rintro ⟨lower, upper⟩
    obtain ⟨m, member⟩ := x.property
    rcases lt_trichotomy m n with small | rfl | large
    · have order : (m : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt small
      rcases member with ⟨_, _⟩ | _ <;> linarith
    · rcases member with ⟨_, _⟩ | equal
      · linarith
      exact equal
    have order : (n : ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt large
    rcases member with ⟨_, _⟩ | _ <;> linarith
  rw [same]
  exact isOpen_Ioo.preimage continuous_subtype_val
abbrev EveryGapMarkerIsIsolatedInTheBlockSpace := p258_l47

private def endpoint : p258_l26 := ⟨1, Or.inl rfl⟩

private theorem endpointNotOpen : ¬ IsOpen ({endpoint} : Set p258_l26) := by
  intro opened
  obtain ⟨r, positive, included⟩ := Metric.isOpen_iff.mp opened endpoint rfl
  let step := min (r/2) (1/2)
  have small : 0 < step := lt_min (half_pos positive) (by norm_num)
  have upper : step ≤ 1/2 := min_le_right _ _
  let point : p258_l26 := ⟨1-step, splitMoved.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩
  have near : point ∈ ball endpoint r := by
    change dist (1-step) (1 : ℝ) < r
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [show step ≤ r/2 from min_le_left _ _]
  have equal : point = endpoint := included near
  have impossible : 1-step = 1 := congrArg Subtype.val equal
  linarith

theorem question_13_6_5 : ¬ HomeomorphicSpaces p258_l22 p258_l26 := by
  classical
  rintro ⟨pairing⟩
  obtain ⟨z, atEnd⟩ := pairing.surjective endpoint
  obtain ⟨n, interval | marker⟩ := z.property
  · let block := Ioo (3*n : ℝ) (3*n+1)
    let includeBlock (x : block) : p258_l22 := ⟨x.val, n, Or.inl x.property⟩
    let chart (x : block) := (pairing (includeBlock x)).val
    have inclusion : Continuous includeBlock :=
      continuous_subtype_val.subtype_mk (fun x : block => ⟨n, Or.inl x.property⟩)
    have regular : Continuous chart := continuous_subtype_val.comp
      (pairing.continuous.comp inclusion)
    have unique : Injective chart := by
      intro x y equal
      have sameBlockPoint : includeBlock x = includeBlock y :=
        pairing.injective (Subtype.ext equal)
      exact Subtype.ext (congrArg (fun point : p258_l22 => point.val) sameBlockPoint)
    let center : block := ⟨z.val, interval⟩
    have value : chart center = 1 := congrArg Subtype.val atEnd
    let extended (x : ℝ) := if inside : x ∈ block then chart ⟨x, inside⟩ else 0
    have agrees (x : block) : extended x.val = chart x := dif_pos x.property
    have regularOn : ContinuousOn extended block := by
      rw [continuousOn_iff_continuous_restrict, show block.restrict extended = chart from funext agrees]
      exact regular
    have uniqueOn : InjOn extended block := by
      intro a ha b hb equal
      rw [agrees ⟨a, ha⟩, agrees ⟨b, hb⟩] at equal
      exact congrArg Subtype.val (unique equal)
    obtain ⟨right, greater⟩ : ∃ x, chart center < chart x := by
      rcases regularOn.strictMonoOn_of_injOn_Ioo (by linarith) uniqueOn with increasing | decreasing
      · obtain ⟨x, larger, smaller⟩ := exists_between interval.2
        let right : block := ⟨x, interval.1.trans larger, smaller⟩
        exact ⟨right, by rw [← agrees center, ← agrees right]; exact increasing interval right.property larger⟩
      obtain ⟨x, larger, smaller⟩ := exists_between interval.1
      let left : block := ⟨x, larger, smaller.trans interval.2⟩
      exact ⟨left, by rw [← agrees center, ← agrees left]; exact decreasing left.property interval smaller⟩
    have large : 3 < chart right := by
      rcases splitMoved.mp (pairing (includeBlock right)).property with early | late
      · exact ((value ▸ greater : 1 < chart right).not_ge early.2).elim
      exact sub_pos.mp (blockPositive late)
    obtain ⟨x, member, hit⟩ := isPreconnected_Ioo.intermediate_value center.property
      right.property regularOn (show (2:ℝ) ∈ Icc (extended center.val) (extended right.val)
        by rw [agrees, agrees]; constructor <;> linarith)
    have image : chart ⟨x, member⟩ = 2 := (agrees ⟨x, member⟩).symm.trans hit
    have impossible : (2:ℝ) ∈ p258_l26 := image ▸ (show chart ⟨x, member⟩ ∈ p258_l26 from
      (pairing (includeBlock ⟨x, member⟩)).property)
    rcases splitMoved.mp impossible with early | late
    · linarith [early.2]
    linarith [blockPositive late]
  have isolated : IsOpen ({z} : Set p258_l22) := by
    have same : ({z} : Set p258_l22) = Subtype.val ⁻¹' ({3*(n:ℝ)+2} : Set ℝ) := by
      ext x; simp [← marker, Subtype.ext_iff]
    rw [same]; exact p258_l47 n
  apply endpointNotOpen
  simpa only [image_singleton, atEnd] using pairing.isOpenMap _ isolated
abbrev TheTwoContinuouslyBijectiveBlockSpacesAreNotHomeomorphic := question_13_6_5

end OSearcoid.MetricSpaces.Chapter13
