import Vasudeva.MetricSpaces.Chapter02.Intervals
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Lemmas

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Metric
variable {X : Type*} [MetricSpace X] {A B : Set X}

def Separation (A B : Set X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧ Disjoint A (closure B) ∧ Disjoint (closure A) B

-- 163:26–164:3
def definition_4_1_1 (X : Type*) [MetricSpace X] : Prop :=
  ∃ A B : Set X, Separation A B
abbrev Disconnected := @definition_4_1_1

lemma Separation.closed (parts : Separation A B) : IsClosed A := by
  apply isClosed_of_closure_subset
  intro x near
  have covered : x ∈ A ∪ B := by rw [parts.2.2.1]; trivial
  exact covered.resolve_right (disjoint_left.mp parts.2.2.2.2 near)

lemma Separation.symm (parts : Separation A B) : Separation B A :=
  ⟨parts.2.1, parts.1, (union_comm _ _).trans parts.2.2.1,
    parts.2.2.2.2.symm, parts.2.2.2.1.symm⟩

lemma Separation.disjoint (parts : Separation A B) : Disjoint A B :=
  parts.2.2.2.1.mono_right subset_closure

lemma Separation.clopen (parts : Separation A B) : IsClopen A := by
  have complement : A = Bᶜ := by
    ext x
    have covered : x ∈ A ∪ B := by rw [parts.2.2.1]; trivial
    exact ⟨fun member => disjoint_left.mp parts.disjoint member, covered.resolve_right⟩
  exact ⟨parts.closed, by rw [complement]; exact parts.symm.closed.isOpen_compl⟩

lemma separationOfClosed (left : A.Nonempty) (right : B.Nonempty)
    (cover : A ∪ B = univ) (apart : Disjoint A B)
    (closedLeft : IsClosed A) (closedRight : IsClosed B) : Separation A B :=
  ⟨left, right, cover, by rw [closedRight.closure_eq]; exact apart,
    by rw [closedLeft.closure_eq]; exact apart⟩

lemma separationOfOpen (left : A.Nonempty) (right : B.Nonempty)
    (cover : A ∪ B = univ) (apart : Disjoint A B)
    (openLeft : IsOpen A) (openRight : IsOpen B) : Separation A B := by
  have complement : B = Aᶜ := by
    ext x
    have covered : x ∈ A ∪ B := by rw [cover]; trivial
    exact ⟨fun member => disjoint_left.mp apart.symm member, covered.resolve_left⟩
  apply separationOfClosed left right cover apart
  · rw [complement] at openRight
    exact isOpen_compl_iff.mp openRight
  · rw [complement]; exact openLeft.isClosed_compl

lemma Separation.restrict (parts : Separation A B) {S : Set X}
    (left : (S ∩ A).Nonempty) (right : (S ∩ B).Nonempty) :
    Separation {p : S | p.val ∈ A} {p : S | p.val ∈ B} := by
  obtain ⟨x, insideX, first⟩ := left
  obtain ⟨y, insideY, second⟩ := right
  refine separationOfOpen ⟨⟨x, insideX⟩, first⟩ ⟨⟨y, insideY⟩, second⟩ ?_ ?_
    (parts.clopen.isOpen.preimage continuous_subtype_val)
    (parts.symm.clopen.isOpen.preimage continuous_subtype_val)
  · apply eq_univ_of_forall
    intro p
    change p.val ∈ A ∪ B
    rw [parts.2.2.1]
    trivial
  · exact disjoint_left.mpr fun _ first second => disjoint_left.mp parts.disjoint first second

theorem p164_l02 (X : Type*) [MetricSpace X] [Nonempty X] :
    ConnectedSpace X ↔ ¬Disconnected X := by
  rw [connectedSpace_iff_univ, IsConnected, and_iff_right univ_nonempty]
  constructor
  · rintro together ⟨left, right, parts⟩
    obtain ⟨_, _, inLeft, inRight⟩ := together left right parts.clopen.isOpen
      parts.symm.clopen.isOpen (by simp [parts.2.2.1])
      (by simpa using parts.1) (by simpa using parts.2.1)
    exact disjoint_left.mp parts.disjoint inLeft inRight
  intro noSplit
  by_contra apart
  obtain ⟨left, right, leftClopen, rightClopen, hasLeft, hasRight, separate, cover⟩ :=
    isClopen_univ.not_isPreconnected_iff.mp apart
  exact noSplit ⟨left, right, separationOfClosed hasLeft hasRight cover.symm separate
    leftClopen.isClosed rightClopen.isClosed⟩
abbrev ConnectedMeansNoSeparation := @p164_l02

theorem p164_l03 [ConnectedSpace X] (left : A.Nonempty) (right : B.Nonempty)
    (cover : A ∪ B = univ) (apart : Disjoint A B) :
    (A ∩ derivedSet B).Nonempty ∨ (derivedSet A ∩ B).Nonempty := by
  by_contra neither
  apply (p164_l02 X).mp inferInstance
  refine ⟨A, B, left, right, cover, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro x inside near
    rw [closure_eq_self_union_derivedSet] at near
    exact neither (.inl ⟨x, inside, near.resolve_left (disjoint_left.mp apart inside)⟩)
  · intro x near inside
    rw [closure_eq_self_union_derivedSet] at near
    exact neither (.inr ⟨x, near.resolve_left (disjoint_left.mp apart.symm inside), inside⟩)
abbrev PartitionHasCrossAccumulation := @p164_l03

theorem p164_l06 (S : Set X) : IsConnected S ↔ ConnectedSpace S :=
  isConnected_iff_connectedSpace
abbrev ConnectedSubspace := @p164_l06

lemma disconnectedByOpenCut {S U V : Set X} (opened : IsOpen U) (other : IsOpen V)
    (cover : S ⊆ U ∪ V) (apart : Disjoint U V)
    (left : (S ∩ U).Nonempty) (right : (S ∩ V).Nonempty) : ¬IsPreconnected S := by
  intro together
  obtain ⟨_, _, inLeft, inRight⟩ := together U V opened other cover left right
  exact disjoint_left.mp apart inLeft inRight

theorem p163_l19 {a b c d : ℝ} (left : a < b) (gap : b < c) (right : c < d) :
    ¬IsPreconnected (Ioo a b ∪ Ioo c d) := by
  obtain ⟨x, first⟩ := nonempty_Ioo.mpr left
  obtain ⟨y, second⟩ := nonempty_Ioo.mpr right
  exact disconnectedByOpenCut isOpen_Ioo isOpen_Ioo Subset.rfl
    (disjoint_left.mpr fun _ hx hy => (hx.2.trans gap).asymm hy.1)
    ⟨x, .inl first, first⟩ ⟨y, .inr second, second⟩
abbrev SeparatedIntervals := @p163_l19

theorem p165_l17 {S : Set ℝ} {x y z : ℝ} (first : x ∈ S) (second : y ∈ S)
    (below : x < z) (above : z < y) (missing : z ∉ S) :
    Separation {p : S | p.val < z} {p : S | z < p.val} := by
  refine separationOfOpen ⟨⟨x, first⟩, below⟩ ⟨⟨y, second⟩, above⟩ ?_ ?_
    (isOpen_lt continuous_subtype_val continuous_const)
    (isOpen_lt continuous_const continuous_subtype_val)
  · exact eq_univ_of_forall fun p => lt_or_gt_of_ne (show p.val ≠ z from
      fun equal => missing (equal ▸ p.property))
  · exact disjoint_left.mpr fun p lower upper => (show p.val < z from lower).asymm upper
abbrev CutAtMissingIntermediatePoint := @p165_l17

theorem p165_l30 {S : Set ℝ} {x y : ℝ} (first : x ∈ S) (ordered : x ≤ y) :
    let z := sSup (S ∩ Icc x y)
    IsLUB (S ∩ Icc x y) z ∧ z ∈ Icc x y ∧ z ∈ closure S ∧
      (z ∉ S → z ∈ derivedSet S) := by
  intro z
  have inhabited : (S ∩ Icc x y).Nonempty := ⟨x, first, le_rfl, ordered⟩
  have bounded : BddAbove (S ∩ Icc x y) := ⟨y, fun _ member => member.2.2⟩
  have extremal : IsLUB (S ∩ Icc x y) z := isLUB_csSup inhabited bounded
  have near : z ∈ closure S := closure_mono inter_subset_left (extremal.mem_closure inhabited)
  refine ⟨extremal, ⟨extremal.1 ⟨first, le_rfl, ordered⟩,
    extremal.2 (fun _ member => member.2.2)⟩, near, fun missing => ?_⟩
  rw [closure_eq_self_union_derivedSet] at near
  exact near.resolve_left missing
abbrev SupremumOfTruncatedSide := @p165_l30

theorem example_4_1_2_i_line : ¬IsPreconnected (Ico (-1 : ℝ) 0 ∪ Ioc 0 1) :=
  disconnectedByOpenCut (isOpen_Iio (a := 0)) (isOpen_Ioi (a := 0))
    (fun _ member => member.imp And.right And.left)
    (disjoint_left.mpr fun x below above => (show x < 0 from below).asymm above)
    ⟨-1, .inl ⟨le_rfl, by norm_num⟩, by norm_num⟩
    ⟨1, .inr ⟨by norm_num, le_rfl⟩, by norm_num⟩
abbrev PuncturedSegment := example_4_1_2_i_line

theorem figure_4_1 :
    Ico (-1 : ℝ) 0 ∪ Ioc 0 1 = Icc (-1) 1 \ {0} ∧
    closure (Ico (-1 : ℝ) 0) ∩ closure (Ioc 0 1) = {0} := by
  constructor
  · ext x
    simp only [mem_union, mem_Ico, mem_Ioc, mem_sdiff, mem_Icc, mem_singleton_iff]
    grind
  rw [closure_Ico (by norm_num), closure_Ioc (by norm_num)]
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
  grind
abbrev TwoHalvesMeetOnlyInClosure := figure_4_1

theorem figure_4_2 :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (3 : ℂ) 1, 1 ≤ dist z w := by
  intro z left w right
  have bound := dist_triangle4 (0 : ℂ) z w 3
  rw [dist_comm 0 z, dist_zero_left] at bound
  have distance : ‖(3 : ℂ)‖ = 3 := by norm_num
  linarith [mem_closedBall.mp left, mem_closedBall.mp right]
abbrev UnitDiskGap := figure_4_2

theorem example_4_1_2_i_plane :
    ¬IsPreconnected (closedBall (0 : ℂ) 1 ∪ closedBall (3 : ℂ) 1) := by
  have apart : Disjoint (closedBall (0 : ℂ) 1) (closedBall 3 1) := by
    refine disjoint_left.mpr fun z atZero atThree => ?_
    exact (figure_4_2 z atZero z atThree).not_gt (by simp)
  have left := mem_closedBall_self (x := (0 : ℂ)) (show (0 : ℝ) ≤ 1 by norm_num)
  have right := mem_closedBall_self (x := (3 : ℂ)) (show (0 : ℝ) ≤ 1 by norm_num)
  intro together
  obtain ⟨_, _, first, second⟩ := isPreconnected_closed_iff.mp together _ _
    isClosed_closedBall isClosed_closedBall Subset.rfl
    ⟨0, .inl left, left⟩ ⟨3, .inr right, right⟩
  exact disjoint_left.mp apart first second
abbrev SeparateUnitDisks := example_4_1_2_i_plane

lemma rationalCut {c : ℝ} (irrational : Irrational c) {p q : ℚ}
    (lower : (p : ℝ) < c) (upper : c < (q : ℝ)) :
    Separation {r : ℚ | (r : ℝ) < c} {r : ℚ | c < (r : ℝ)} := by
  apply separationOfOpen ⟨p, lower⟩ ⟨q, upper⟩
  · exact eq_univ_of_forall fun r => lt_or_gt_of_ne (fun eq => irrational ⟨r, eq⟩)
  · exact disjoint_left.mpr fun r below above => (show (r : ℝ) < c from below).asymm above
  · exact isOpen_lt Rat.continuous_coe_real continuous_const
  · exact isOpen_lt continuous_const Rat.continuous_coe_real

theorem example_4_1_2_ii :
    Separation {r : ℚ | (r : ℝ) < Real.sqrt 2} {r : ℚ | Real.sqrt 2 < (r : ℝ)} ∧
      Disconnected ℚ := by
  have parts := rationalCut irrational_sqrt_two (p := 0) (q := 2)
    (by norm_num <;> positivity)
    (by norm_num <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  exact ⟨parts, _, _, parts⟩
abbrev RationalsSplitAtRootTwo := example_4_1_2_ii

theorem example_4_1_2_iii (x : X) : IsConnected ({x} : Set X) := isConnected_singleton
abbrev ConnectedSingleton := @example_4_1_2_iii

theorem theorem_4_1_3_i_iii (X : Type*) [MetricSpace X] :
    (Disconnected X ↔ ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧
      Disjoint A B ∧ IsOpen A ∧ IsOpen B) ∧
    (Disconnected X ↔ ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧
      Disjoint A B ∧ IsClosed A ∧ IsClosed B) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨A, B, parts⟩
    exact ⟨A, B, parts.1, parts.2.1, parts.2.2.1, parts.disjoint, parts.clopen.isOpen,
      parts.symm.clopen.isOpen⟩
  · rintro ⟨A, B, left, right, cover, apart, opened, other⟩
    exact ⟨A, B, separationOfOpen left right cover apart opened other⟩
  · rintro ⟨A, B, parts⟩
    exact ⟨A, B, parts.1, parts.2.1, parts.2.2.1, parts.disjoint, parts.closed, parts.symm.closed⟩
  · rintro ⟨A, B, left, right, cover, apart, closed, other⟩
    exact ⟨A, B, separationOfClosed left right cover apart closed other⟩
abbrev OpenAndClosedSplittings := @theorem_4_1_3_i_iii

theorem theorem_4_1_3_iv_counterexample :
    ¬Disconnected ℝ ∧ ∃ S : Set ℝ, S ⊂ univ ∧ IsClopen S :=
  ⟨(p164_l02 ℝ).mp inferInstance, ∅, ⟨empty_subset _, fun all => all (mem_univ 0)⟩,
    isClopen_empty⟩
abbrev EmptyProperClopen := theorem_4_1_3_iv_counterexample

-- `S.Nonempty` added because of Errata Vasudeva-035.
theorem theorem_4_1_3_iv_corrected (X : Type*) [MetricSpace X] :
    Disconnected X ↔ ∃ S : Set X, S.Nonempty ∧ S ≠ univ ∧ IsClopen S := by
  constructor
  · rintro ⟨A, B, parts⟩
    obtain ⟨x, right⟩ := parts.2.1
    exact ⟨A, parts.1, fun eq => disjoint_left.mp parts.disjoint
      (show x ∈ A by rw [eq]; trivial) right, parts.clopen⟩
  rintro ⟨S, inhabited, proper, clopen⟩
  exact ⟨S, Sᶜ, separationOfClosed inhabited ((ne_univ_iff_exists_notMem S).mp proper)
    (union_compl_self S) disjoint_compl_right clopen.isClosed clopen.compl.isClosed⟩
abbrev NontrivialClopenCriterion := @theorem_4_1_3_iv_corrected

end Vasudeva.MetricSpaces.Chapter04
