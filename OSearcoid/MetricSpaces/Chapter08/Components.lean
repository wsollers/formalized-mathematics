import OSearcoid.MetricSpaces.Chapter08.Intervals
import OSearcoid.MetricSpaces.Chapter07.Powers

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric Chapter01 Chapter02 Chapter06 Chapter07 Real
open scoped Topology

theorem intervalBarrier {S A : Set ℝ} {a b x : ℝ}
    (left : a ∉ S) (right : b ∉ S) (interval : OrdConnected A) (inside : A ⊆ S)
    (point : x ∈ A) (between : x ∈ Ioo a b) : A ⊆ Ioo a b := by
  intro y member
  exact ⟨lt_of_not_ge fun low => left (inside (interval.out member point ⟨low, between.1.le⟩)),
    lt_of_not_ge fun high => right (inside (interval.out point member ⟨between.2.le, high⟩))⟩

theorem p149_l27 (n : ℤ) :
    tangentBranch n ⊆ {x | cos x ≠ 0} ∧
      ∀ A : Set ℝ, OrdConnected A → A ⊆ {x | cos x ≠ 0} →
      (A ∩ tangentBranch n).Nonempty → A ⊆ tangentBranch n := by
  have left : cos ((2 * (n:ℝ) - 1) * π / 2) = 0 := by
    rw [show (2 * (n:ℝ) - 1) * π / 2 = n * π - π / 2 by ring,
      cos_int_mul_pi_sub, cos_pi_div_two, mul_zero]
  have right : cos ((2 * (n:ℝ) + 1) * π / 2) = 0 := by
    rw [show (2 * (n:ℝ) + 1) * π / 2 = π / 2 + n * π by ring,
      cos_add_int_mul_pi, cos_pi_div_two, mul_zero]
  constructor
  · intro x member
    have shifted : x - n*π ∈ Ioo (-(π/2)) (π/2) := by
      constructor <;> linarith [member.1, member.2]
    change cos x ≠ 0
    rw [← sub_add_cancel x (n * π), cos_add_int_mul_pi]
    exact mul_ne_zero (zpow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (cos_pos_of_mem_Ioo shifted).ne'
  rintro A interval inside ⟨x, point, between⟩
  exact intervalBarrier (S := {x : ℝ | cos x ≠ 0})
    (fun nonzero => nonzero left) (fun nonzero => nonzero right) interval inside point between
abbrev TangentBranchesAreMaximalIntervalsOfTheDomain := p149_l27

theorem p149_l29 : {x : ℝ | cos x ≠ 0} = ⋃ n : ℤ, tangentBranch n := by
  refine Subset.antisymm (fun x nonzero => ?_) (iUnion_subset fun n => (p149_l27 n).1)
  let n := ⌊x/π + 1/2⌋
  have lower : (n : ℝ) - 1/2 ≤ x/π := by linarith [Int.floor_le (x/π + 1/2)]
  have upper : x/π < (n : ℝ) + 1/2 := by linarith [Int.lt_floor_add_one (x/π + 1/2)]
  have strict : (n : ℝ) * π - π/2 < x := by
    apply lt_of_le_of_ne (by linarith [(le_div_iff₀ pi_pos).mp lower])
    intro equal
    exact nonzero (by rw [← equal, cos_int_mul_pi_sub, cos_pi_div_two, mul_zero])
  exact mem_iUnion.mpr ⟨n, by constructor <;> linarith [(div_lt_iff₀ pi_pos).mp upper]⟩
abbrev IntegerTranslatesExhaustTheTangentDomain := p149_l29

def gapInterval (n : ℕ) := Ioo (reciprocal (n+1)) (reciprocal n)

def p149_l34 : Set ℝ := insert 0 (⋃ n, gapInterval n)
abbrev AlternatingDomain := p149_l34

theorem reciprocalsDecrease : StrictAnti reciprocal := by
  intro m n earlier
  unfold reciprocal
  exact one_div_lt_one_div_of_lt (by positivity)
    (by linarith [show (m:ℝ) < n by exact_mod_cast earlier])

theorem insideGap {n : ℕ} {x : ℝ} (point : x ∈ gapInterval n) :
    0 < x ∧ x ∈ AlternatingDomain :=
  ⟨(reciprocalBounds _).1.trans point.1, Or.inr (mem_iUnion.mpr ⟨n, point⟩)⟩

theorem p149_l36 : AlternatingDomain ⊆ Segment := by
  rintro x (zero | member)
  · exact zero.symm ▸ (show (0:ℝ) ∈ Segment from ⟨le_rfl, zero_le_one⟩)
  obtain ⟨n, point⟩ := mem_iUnion.mp member
  exact ⟨(insideGap point).1.le, point.2.le.trans (reciprocalBounds n).2⟩
abbrev TheAlternatingDomainLiesInTheClosedUnitInterval := p149_l36

theorem noDivider (n : ℕ) : reciprocal n ∉ AlternatingDomain := by
  rintro (zero | member)
  · exact (reciprocalBounds n).1.ne' zero
  obtain ⟨k, point⟩ := mem_iUnion.mp member
  rcases le_or_gt n k with early | late
  · exact point.2.not_ge (reciprocalsDecrease.antitone early)
  exact point.1.not_ge (reciprocalsDecrease.antitone late)

theorem p155_l15 (i j : ℕ) (different : i ≠ j) : Disjoint (gapInterval i) (gapInterval j) := by
  apply disjoint_left.mpr
  intro x first second
  rcases lt_or_gt_of_ne different with earlier | later
  · exact (second.2.trans_le (reciprocalsDecrease.antitone earlier)).not_ge first.1.le
  exact (first.2.trans_le (reciprocalsDecrease.antitone later)).not_ge second.1.le
abbrev DistinctReciprocalGapsAreDisjoint := p155_l15

theorem p155_l16 (n : ℕ) :
    IsClosed (Subtype.val ⁻¹' gapInterval n : Set AlternatingDomain) := by
  have equality : (Subtype.val ⁻¹' gapInterval n : Set AlternatingDomain) =
      Subtype.val ⁻¹' Icc (reciprocal (n+1)) (reciprocal n) := by
    ext x
    refine ⟨fun member => Ioo_subset_Icc_self member, fun member => ?_⟩
    exact ⟨lt_of_le_of_ne member.1 fun equal => noDivider _ (equal.symm ▸ x.property),
      lt_of_le_of_ne member.2 fun equal => noDivider _ (equal ▸ x.property)⟩
  rw [equality]
  exact isClosed_Icc.preimage continuous_subtype_val
abbrev EveryGapIsRelativelyClosedInTheAlternatingDomain := p155_l16

open Classical in
def example_8_3_7 (x : ℝ) : ℝ :=
  if ∃ n, x ∈ gapInterval (2*n+1) then 1 else if x = 0 then 0 else -1
abbrev AlternatingValuesAcrossReciprocalGaps := example_8_3_7

theorem p149_l43 (n : ℕ) : EqOn example_8_3_7 (fun _ => 1) (gapInterval (2*n+1)) :=
  fun _ member => if_pos ⟨n, member⟩
abbrev PositiveValueBetweenOddAndEvenReciprocals := p149_l43

theorem p149_l45 (n : ℕ) : EqOn example_8_3_7 (fun _ => -1) (gapInterval (2*n)) := by
  intro x member
  have absent : ¬ ∃ m, x ∈ gapInterval (2*m+1) := by
    rintro ⟨m, other⟩
    exact disjoint_left.mp (p155_l15 (2*n) (2*m+1) (by omega)) member other
  exact (if_neg absent).trans (if_neg (insideGap member).1.ne')
abbrev NegativeValueBetweenEvenAndOddReciprocals := p149_l45

theorem p149_l47 : example_8_3_7 0 = 0 := by
  have absent : ¬ ∃ m, 0 ∈ gapInterval (2*m+1) := by
    rintro ⟨m, member⟩
    exact lt_irrefl _ (insideGap member).1
  simp [example_8_3_7, absent]
abbrev AlternatingFunctionVanishesAtTheRemainingSingleton := p149_l47

theorem gapConstant (n : ℕ) : ∃ c : ℝ, |c| = 1 ∧ EqOn example_8_3_7 (fun _ => c)
    (gapInterval n) := by
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with even | odd
  · exact ⟨-1, by norm_num, by rw [even]; exact p149_l45 _⟩
  exact ⟨1, by norm_num, by rw [odd]; exact p149_l43 _⟩

theorem p149_l48 {A : Set ℝ} (interval : OrdConnected A) (inside : A ⊆ AlternatingDomain) :
    ∃ c, EqOn example_8_3_7 (fun _ => c) A ∧ ContinuousOn example_8_3_7 A := by
  suffices constant : ∃ c, EqOn example_8_3_7 (fun _ => c) A by
    obtain ⟨c, same⟩ := constant
    exact ⟨c, same, continuousOn_const.congr same⟩
  by_cases origin : ∀ x ∈ A, x = 0
  · exact ⟨0, fun x member => by rw [origin x member, p149_l47]⟩
  push_neg at origin
  obtain ⟨x, member, different⟩ := origin
  obtain ⟨n, point⟩ := mem_iUnion.mp (Or.resolve_left (inside member) different)
  obtain ⟨c, _, same⟩ := gapConstant n
  exact ⟨c, same.mono (intervalBarrier (noDivider _) (noDivider _) interval inside member point)⟩
abbrev EveryIntervalInTheAlternatingDomainCarriesAConstantRestriction := @p149_l48

theorem p149_l50 {x : ℝ} (member : x ∈ AlternatingDomain) (different : x ≠ 0) :
    ContinuousAt example_8_3_7 x := by
  obtain ⟨n, point⟩ := mem_iUnion.mp (Or.resolve_left member different)
  obtain ⟨c, _, same⟩ := gapConstant n
  apply (continuousAt_congr (g := fun _ => c) ?_).mpr continuousAt_const
  filter_upwards [isOpen_Ioo.mem_nhds point] with y inside
  exact same inside
abbrev LocalConstancyAtEachNonzeroDomainPoint := @p149_l50

theorem p149_l51 : ¬ ContinuousWithinAt example_8_3_7 AlternatingDomain 0 := by
  intro continuous
  obtain ⟨δ, positive, small⟩ := Metric.continuousWithinAt_iff.mp continuous 1 zero_lt_one
  obtain ⟨n, late⟩ := (example_6_1_7.eventually (gt_mem_nhds positive)).exists
  obtain ⟨x, left, right⟩ := exists_between (reciprocalsDecrease (Nat.lt_succ_self n))
  have point : x ∈ gapInterval n := ⟨left, right⟩
  obtain ⟨pos, inside⟩ := insideGap point
  have contradiction := small inside (by simpa [Real.dist_eq, abs_of_pos pos] using right.trans late)
  obtain ⟨c, unit, same⟩ := gapConstant n
  rw [Real.dist_eq, same point, p149_l47, sub_zero, unit] at contradiction
  exact lt_irrefl _ contradiction
abbrev ContinuityOnEveryIntervalMissesTheJumpAtTheOrigin := p149_l51

end OSearcoid.MetricSpaces.Chapter08
