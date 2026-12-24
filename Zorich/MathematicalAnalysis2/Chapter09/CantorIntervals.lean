import Zorich.MathematicalAnalysis2.Chapter09.IntegralIncompleteness

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

-- PDF 40:27–30. The gap at the next stage is one third the size
-- of the present one. The strict length budget holds in each child.
structure CantorInterval where
  a : ℝ
  b : ℝ
  gap : ℝ
  positive : 0 < gap
  budget : 3 * gap < b - a

namespace CantorInterval

def unit {Δ : ℝ} (choice : Δ ∈ Ioo (0:ℝ) (1/3)) : CantorInterval :=
  ⟨0,1,Δ,choice.1,by linarith [choice.2]⟩

variable (I : CantorInterval)

def segment := Icc I.a I.b

def left : CantorInterval :=
  ⟨I.a,(I.a + I.b - I.gap) / 2,I.gap / 3,div_pos I.positive (by norm_num),
    by linarith [I.budget]⟩

def right : CantorInterval :=
  ⟨(I.a + I.b + I.gap) / 2,I.b,I.gap / 3,div_pos I.positive (by norm_num),
    by linarith [I.budget]⟩

lemma ordered : I.a < I.b := by linarith [I.positive,I.budget]

lemma gapLength : I.right.a - I.left.b = I.gap := by
  dsimp [left,right]
  ring

lemma separated : I.left.b < I.right.a := sub_pos.mp (I.gapLength.symm ▸ I.positive)

lemma leftSub : I.left.segment ⊆ I.segment :=
  Icc_subset_Icc_right (I.separated.trans I.right.ordered).le

lemma rightSub : I.right.segment ⊆ I.segment :=
  Icc_subset_Icc_left (I.left.ordered.trans I.separated).le

-- PDF 41:3–5. Apply the same construction in each remaining interval.
def stage (I : CantorInterval) : ℕ → Set ℝ
  | 0 => I.segment
  | n+1 => stage I.left n ∪ stage I.right n

lemma stageClosed (n : ℕ) : IsClosed (I.stage n) := by
  induction n generalizing I with
  | zero => exact isClosed_Icc
  | succ n ih => exact (ih I.left).union (ih I.right)

lemma nested : Antitone I.stage := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing I with
  | zero => exact union_subset I.leftSub I.rightSub
  | succ n ih => exact union_subset_union (ih I.left) (ih I.right)

lemma inside (n : ℕ) : I.stage n ⊆ I.segment := I.nested (Nat.zero_le n)

lemma finite (n : ℕ) : volume (I.stage n) ≠ ∞ :=
  measure_ne_top_of_subset (I.inside n) isCompact_Icc.measure_lt_top.ne

lemma disjoint (n : ℕ) : Disjoint (I.left.stage n) (I.right.stage n) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact I.separated.not_ge ((I.right.inside n hy).1.trans (I.left.inside n hx).2)

-- PDF 41:5–9. The recurrence sums the removed lengths
-- Δ, 2Δ/3, 4Δ/9, ... while retaining the initial endpoints.
theorem length (n : ℕ) :
    volume.real (I.stage n) = I.b - I.a - 3 * I.gap * (1 - (2/3:ℝ)^n) := by
  induction n generalizing I with
  | zero => simp [stage,segment,Real.volume_real_Icc_of_le I.ordered.le]
  | succ n ih =>
    rw [stage,measureReal_union (I.disjoint n) (I.right.stageClosed n).measurableSet
      (I.left.finite n) (I.right.finite n),ih,ih,pow_succ]
    dsimp [left,right]
    ring

def remaining := ⋂ n, I.stage n

lemma closed : IsClosed I.remaining := isClosed_iInter I.stageClosed

lemma contained : I.remaining ⊆ I.segment := iInter_subset _ 0

lemma finiteLimit : volume I.remaining ≠ ∞ :=
  measure_ne_top_of_subset I.contained isCompact_Icc.measure_lt_top.ne

theorem lengthLimit :
    Tendsto (fun n => volume.real (I.stage n)) atTop (𝓝 (volume.real I.remaining)) :=
  (ENNReal.tendsto_toReal I.finiteLimit).comp
    (tendsto_measure_iInter_atTop (fun n => (I.stageClosed n).measurableSet.nullMeasurableSet)
      I.nested ⟨0,I.finite 0⟩)

theorem remainingLength : volume.real I.remaining = I.b - I.a - 3 * I.gap := by
  have geometric := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)
  apply tendsto_nhds_unique I.lengthLimit
  simp_rw [I.length]
  simpa using ((tendsto_const_nhds (x := I.b - I.a)).sub
    (((tendsto_const_nhds (x := (1:ℝ))).sub geometric).const_mul (3 * I.gap)))

lemma positiveRemaining : 0 < volume I.remaining := by
  have positive : 0 < volume.real I.remaining := by rw [I.remainingLength]; exact sub_pos.mpr I.budget
  exact ENNReal.toReal_pos_iff.mp positive |>.1

lemma positiveRemoved : 0 < volume (I.segment \ I.remaining) := by
  have positive : 0 < volume.real (I.segment \ I.remaining) := by
    rw [measureReal_sdiff I.contained I.closed.measurableSet isCompact_Icc.measure_lt_top.ne,
      I.remainingLength,segment,Real.volume_real_Icc_of_le I.ordered.le]
    linarith [I.positive]
  exact ENNReal.toReal_pos_iff.mp positive |>.1

-- Select a surviving child containing x. Inside that child the
-- parent and child limit sets agree, since the two pieces are disjoint.
lemma child {x : ℝ} (member : x ∈ I.remaining) :
    ∃ J : CantorInterval, x ∈ J.remaining ∧ J.segment ⊆ I.segment ∧
      J.b - J.a ≤ (I.b - I.a)/2 ∧
      ∀ y ∈ J.segment, y ∈ J.remaining ↔ y ∈ I.remaining := by
  have leftAgreement (y) (hy : y ∈ I.left.segment) :
      y ∈ I.left.remaining ↔ y ∈ I.remaining := by
    constructor
    · intro h
      apply mem_iInter.mpr
      rintro (_|n)
      · exact I.leftSub hy
      exact Or.inl (mem_iInter.mp h n)
    intro h
    apply mem_iInter.mpr
    intro n
    rcases mem_iInter.mp h (n+1) with first | second
    · exact first
    exact False.elim (I.separated.not_ge ((I.right.inside n second).1.trans hy.2))
  have rightAgreement (y) (hy : y ∈ I.right.segment) :
      y ∈ I.right.remaining ↔ y ∈ I.remaining := by
    constructor
    · intro h
      apply mem_iInter.mpr
      rintro (_|n)
      · exact I.rightSub hy
      exact Or.inr (mem_iInter.mp h n)
    intro h
    apply mem_iInter.mpr
    intro n
    rcases mem_iInter.mp h (n+1) with first | second
    · exact False.elim (I.separated.not_ge (hy.1.trans (I.left.inside n first).2))
    exact second
  rcases mem_iInter.mp member 1 with first | second
  · refine ⟨I.left,(leftAgreement x first).mpr member,I.leftSub,?_,leftAgreement⟩
    dsimp [left]
    linarith [I.positive]
  refine ⟨I.right,(rightAgreement x second).mpr member,I.rightSub,?_,rightAgreement⟩
  dsimp [right]
  linarith [I.positive]

lemma descendant {x : ℝ} (member : x ∈ I.remaining) (n : ℕ) :
    ∃ J : CantorInterval, x ∈ J.remaining ∧ J.segment ⊆ I.segment ∧
      J.b - J.a ≤ (I.b - I.a) * (1/2:ℝ)^n ∧
      ∀ y ∈ J.segment, y ∈ J.remaining ↔ y ∈ I.remaining := by
  induction n with
  | zero => exact ⟨I,member,Subset.rfl,by simp,fun _ _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨J,inJ,within,lengthJ,same⟩ := ih
    obtain ⟨K,inK,sub,shorter,agrees⟩ := J.child inJ
    refine ⟨K,inK,sub.trans within,?_,fun y hy => (agrees y hy).trans (same y (sub hy))⟩
    rw [pow_succ]
    linarith

-- Even at an endpoint there is positive measure of both the
-- surviving and the removed parts in every relative neighborhood.
theorem bothParts {x : ℝ} (member : x ∈ I.remaining) {r : ℝ} (positive : 0 < r) :
    0 < volume (I.remaining ∩ Metric.ball x r) ∧
    0 < volume ((I.segment \ I.remaining) ∩ Metric.ball x r) := by
  have geometric := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  obtain ⟨n,small⟩ := ((geometric.const_mul (I.b-I.a)).eventually
    (gt_mem_nhds (show (I.b-I.a) * 0 < r by simpa using positive))).exists
  obtain ⟨J,inJ,within,lengthJ,same⟩ := I.descendant member n
  have near (y) (hy : y ∈ J.segment) : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have inside := J.contained inJ
    constructor <;> linarith [inside.1,inside.2,hy.1,hy.2]
  refine ⟨J.positiveRemaining.trans_le (measure_mono ?_),
    J.positiveRemoved.trans_le (measure_mono ?_)⟩
  · intro y hy
    exact ⟨(same y (J.contained hy)).mp hy,near y (J.contained hy)⟩
  intro y hy
  exact ⟨⟨within hy.1,fun h => hy.2 ((same y hy.1).mpr h)⟩,near y hy.1⟩

end CantorInterval

abbrev p040_l27 := @CantorInterval.unit
abbrev InitialGapOnUnitInterval := @p040_l27
abbrev p041_l03 := CantorInterval.stage
abbrev SuccessiveMiddleDeletions := p041_l03
abbrev p041_l05 := CantorInterval.length
abbrev FiniteRemainingLength := p041_l05

theorem p041_l06 (Δ : ℝ) : HasSum (fun n : ℕ => Δ * (2/3:ℝ)^n) (3*Δ) := by
  have sum := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)).mul_left Δ
  rw [show 3*Δ = Δ * (1-(2/3:ℝ))⁻¹ by norm_num; ring]
  exact sum

theorem p041_l07 {Δ : ℝ} (choice : Δ ∈ Ioo (0:ℝ) (1/3)) :
    volume.real (p040_l27 choice).remaining = 1 - 3 * Δ ∧
    0 < volume (p040_l27 choice).remaining := by
  refine ⟨?_,(p040_l27 choice).positiveRemaining⟩
  simpa [p040_l27,CantorInterval.unit] using (p040_l27 choice).remainingLength

abbrev TotalRemovedLength := p041_l06
abbrev PositiveRemainingMeasure := @p041_l07
end
end Zorich.MathematicalAnalysis2.Chapter09
