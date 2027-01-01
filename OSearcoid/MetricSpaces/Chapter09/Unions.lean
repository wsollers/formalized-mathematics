import OSearcoid.MetricSpaces.Chapter09.Cantor
import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import OSearcoid.MetricSpaces.Chapter03.Graphs
import OSearcoid.MetricSpaces.Chapter02.SetDistance

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Chapter01 Chapter02 Chapter03
open scoped ENNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {family : Set (Set X)}

theorem p175_l25 (inhabited : ∀ A ∈ family, A.Nonempty)
    (allPairs : ∀ A ∈ family, ∀ B ∈ family, 0 < SetDistance A B) : family = ∅ := by
  apply eq_empty_of_forall_notMem
  intro A member
  have impossible := allPairs A member A member
  obtain ⟨x, inside⟩ := inhabited A member
  rw [example_2_7_3_inter (A := A) (B := A) ⟨x, inside, inside⟩] at impossible
  exact lt_irrefl _ impossible
abbrev IncludingDiagonalPairsForcesTheFamilyEmpty := @p175_l25

theorem p175_l35_counterexample : ¬ ∃ r : ℝ, IsLeast (∅ : Set ℝ) r := by
  rintro ⟨r, member, _⟩
  exact member
abbrev TheEmptyFamilySuppliesNoMinimumRadius := p175_l35_counterexample

-- `separated` is for distinct members only because of Errata OSearcoid-025.
theorem theorem_9_7_1 (finite : family.Finite) (inhabited : ∀ A ∈ family, A.Nonempty)
    (separated : family.Pairwise fun A B => 0 < SetDistance A B)
    (f : (⋃₀ family) → Y)
    (pieces : ∀ A ∈ family, UniformContinuousOn f (Subtype.val ⁻¹' A)) :
    UniformContinuous f := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε positive
  let controls (A B : Set X) (d : ℝ) :=
    ∀ x y : (⋃₀ family), x.val ∈ A → y.val ∈ B → dist x y = d → dist (f x) (f y) < ε
  have each (A : Set X) (first : A ∈ family) (B : Set X) (second : B ∈ family) :
      ∃ r > 0, ∀ d < r, controls A B d := by
    by_cases same : A = B
    · subst B
      obtain ⟨r, radius, estimate⟩ := definition_9_1_1.mp (pieces A first) ε positive
      exact ⟨r, radius, fun d small x y left right equal =>
        estimate x left y right (equal.trans_lt small)⟩
    have below := (example_2_7_3_finite (inhabited A first) (inhabited B second)).2
    have radius := ENNReal.toReal_pos (separated first second same).ne' below.ne
    refine ⟨_, radius, fun d small x y left right equal => ?_⟩
    have far := ENNReal.toReal_mono (edist_ne_top x.val y.val) (setDistance_le left right)
    rw [← dist_edist] at far
    exact ((equal.trans_lt small).not_ge far).elim
  obtain ⟨δ, radius, common⟩ := commonRadius (finite.prod finite)
    (P := fun pair => controls pair.1 pair.2) (fun pair member => each _ member.1 _ member.2)
  refine ⟨δ, radius, ?_⟩
  intro x y near
  obtain ⟨A, first, left⟩ := x.property
  obtain ⟨B, second, right⟩ := y.property
  exact common (A,B) ⟨first, second⟩ _ near x y left right rfl
abbrev UniformRestrictionsGlueAcrossFinitelyManySeparatedPieces := @theorem_9_7_1

theorem theorem_9_7_1_literal (finite : family.Finite) (inhabited : ∀ A ∈ family, A.Nonempty)
    (separated : ∀ A ∈ family, ∀ B ∈ family, 0 < SetDistance A B)
    (f : (⋃₀ family) → Y)
    (pieces : ∀ A ∈ family, UniformContinuousOn f (Subtype.val ⁻¹' A)) :
    UniformContinuous f :=
  theorem_9_7_1 finite inhabited (fun A first B second _ => separated A first B second) f pieces
abbrev UniformGluingWithTheLiteralAllPairsHypothesis := @theorem_9_7_1_literal

def horizontalAxis : Set Plane := {p | p 1 = 0}
def heightFlag (p : Plane) : ℝ := if p 1 = 0 then 0 else 1

theorem p176_l10 : IsClosed hyperbola ∧ IsClosed horizontalAxis ∧ Disjoint hyperbola horizontalAxis := by
  have closed : IsClosed hyperbola := by
    rw [← example_3_3_4]
    exact isClosed_frontier
  refine ⟨closed, isClosed_eq (by fun_prop) continuous_const, disjoint_left.mpr ?_⟩
  intro p curve axis
  have product := (onHyperbola p).mp curve
  rw [show p 1 = 0 from axis, mul_zero] at product
  exact zero_ne_one product
abbrev TheHyperbolaAndHorizontalAxisAreDisjointClosedSets := p176_l10

theorem p176_l11 : Isometry (fun x : ℝ => (!₂[x, 0] : Plane)) ∧
    range (fun x : ℝ => (!₂[x, 0] : Plane)) = horizontalAxis := by
  constructor
  · apply isometry_iff_dist_eq.mpr
    intro x y
    rw [example_1_1_8.1, Real.dist_eq, abs_sub_comm]
    simp [Real.sqrt_sq_eq_abs]
  ext p
  constructor
  · rintro ⟨x, rfl⟩; rfl
  intro inside
  refine ⟨p 0, ?_⟩
  ext i
  fin_cases i <;> simp [show p 1 = 0 from inside]
abbrev TheHorizontalAxisIsAnIsometricRealLine := p176_l11

theorem p176_l15 {δ x : ℝ} (radius : 0 < δ) (large : 1/δ < x) :
    let a : Plane := !₂[x, 1/x]
    let b : Plane := !₂[x, 0]
    a ∈ hyperbola ∧ b ∈ horizontalAxis ∧ dist a b = 1/x ∧
      dist a b < δ ∧ dist (heightFlag a) (heightFlag b) = 1 := by
  have positive := (one_div_pos.mpr radius).trans large
  have gap : dist (!₂[x, 1/x] : Plane) !₂[x, 0] = 1/x := by
    rw [example_1_1_8.1]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos positive, positive.le]
  refine ⟨⟨positive.ne', rfl⟩, rfl, gap, gap.trans_lt ?_, ?_⟩
  · exact (div_lt_iff₀ positive).mpr (by linarith [(div_lt_iff₀ radius).mp large])
  simp [heightFlag, Real.dist_eq, positive.ne']
abbrev VerticalGapsShrinkWhileTheLabelGapStaysOne := @p176_l15

theorem p176_l18 {x y : ℝ} (above : 0 < x) (later : x < y) :
    infDist (!₂[y, 1/y] : Plane) horizontalAxis < infDist (!₂[x, 1/x] : Plane) horizontalAxis := by
  have exactGap (t : ℝ) (positive : 0 < t) :
      infDist (!₂[t, 1/t] : Plane) horizontalAxis = 1/t := by
    have axis : (!₂[t, 0] : Plane) ∈ horizontalAxis := rfl
    apply le_antisymm
    · apply (infDist_le_dist_of_mem axis).trans
      rw [example_1_1_8.1]
      simp [Real.sqrt_sq_eq_abs, abs_of_pos positive]
    apply (le_infDist ⟨_, axis⟩).mpr
    intro p member
    have lower := (planeGaps p !₂[t, 1/t]).2
    simpa [show p 1 = 0 from member, abs_of_pos positive, dist_comm] using lower
  rw [exactGap x above, exactGap y (above.trans later)]
  exact one_div_lt_one_div_of_lt above later
abbrev LargerPositiveAbscissasGiveSmallerAxisClearance := @p176_l18

theorem example_9_7_2 :
    UniformContinuousOn heightFlag hyperbola ∧ UniformContinuousOn heightFlag horizontalAxis ∧
    ¬ UniformContinuousOn heightFlag (hyperbola ∪ horizontalAxis) := by
  have high (p : Plane) (member : p ∈ hyperbola) : heightFlag p = 1 :=
    if_neg (fun zero => disjoint_left.mp p176_l10.2.2 member zero)
  have low (p : Plane) (member : p ∈ horizontalAxis) : heightFlag p = 0 := if_pos member
  refine ⟨definition_9_1_1.mpr fun ε positive => ⟨1, zero_lt_one, ?_⟩,
    definition_9_1_1.mpr fun ε positive => ⟨1, zero_lt_one, ?_⟩, fun uniform => ?_⟩
  · intro x left y right _
    simpa [high x left, high y right] using positive
  · intro x left y right _
    simpa [low x left, low y right] using positive
  obtain ⟨δ, radius, controls⟩ := definition_9_1_1.mp uniform 1 zero_lt_one
  obtain ⟨first, second, _, near, apart⟩ := p176_l15 radius (lt_add_one (1/δ))
  exact (controls _ (.inl first) _ (.inr second) near).ne apart
abbrev DisjointClosedPiecesAloneDoNotSufficeForUniformGluing := example_9_7_2

def oddPoint (n : ℕ) : countingNumbers := ⟨2*(n:ℝ)+1, 2*n, by push_cast; ring⟩
def evenPoint (n : ℕ) : countingNumbers := ⟨2*(n:ℝ)+2, 2*n+1, by push_cast; ring⟩

theorem p176_l24 : range oddPoint ∪ range evenPoint = univ := by
  apply eq_univ_of_forall
  rintro ⟨x, n, rfl⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inl ⟨m, Subtype.ext (by simp [oddPoint] <;> ring)⟩
  exact Or.inr ⟨m, Subtype.ext (by simp [evenPoint] <;> ring)⟩
abbrev ParityPiecesCoverAllPositiveIntegers := p176_l24

def parityStretch (x : countingNumbers) : countingNumbers := by
  classical
  exact if x ∈ range evenPoint then
    ⟨2*x.val, by
      obtain ⟨n, value⟩ := x.property
      exact ⟨2*n+1, by rw [← value]; push_cast; ring⟩⟩ else x

theorem parityGap (n m : ℕ) : 1 ≤ dist (oddPoint n) (evenPoint m) := by
  change 1 ≤ dist (2*(n:ℝ)+1) (2*(m:ℝ)+2)
  rw [Real.dist_eq]
  rcases le_or_gt n m with before | after
  · have order : (n:ℝ) ≤ m := by exact_mod_cast before
    exact le_trans (by linarith) (neg_le_abs _)
  have order : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt after
  exact le_trans (by linarith) (le_abs_self _)

theorem p176_l29 : SetDistance (range oddPoint) (range evenPoint) = 1 := by
  apply le_antisymm
  · apply (setDistance_le (mem_range_self (f := oddPoint) 0) (mem_range_self (f := evenPoint) 0)).trans
    rw [edist_dist]
    change ENNReal.ofReal (dist (2*((0:ℕ):ℝ)+1) (2*((0:ℕ):ℝ)+2)) ≤ 1
    norm_num [Real.dist_eq]
  refine le_iInf₂ fun x first => le_iInf₂ fun y second => ?_
  obtain ⟨n, rfl⟩ := first
  obtain ⟨m, rfl⟩ := second
  rw [edist_dist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (parityGap n m)
abbrev OddAndEvenCountingNumbersAreOneUnitApart := p176_l29

theorem parityValues (n : ℕ) : parityStretch (oddPoint n) = oddPoint n ∧
    (parityStretch (evenPoint n)).val = 2 * (evenPoint n).val := by
  classical
  have outside : oddPoint n ∉ range evenPoint := by
    rintro ⟨m, same⟩
    have separated := parityGap n m
    rw [same, dist_self] at separated
    norm_num at separated
  simp [parityStretch, outside, mem_range_self (f := evenPoint) n]

theorem p176_l25 : controlsOn 1 parityStretch (range oddPoint) ∧
    controlsOn 2 parityStretch (range evenPoint) := by
  refine ⟨⟨zero_lt_one, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    simp only [(parityValues n).1, (parityValues m).1, one_mul, le_refl]
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
  change dist (parityStretch (evenPoint n)).val (parityStretch (evenPoint m)).val ≤
    2 * dist (evenPoint n).val (evenPoint m).val
  rw [(parityValues n).2, (parityValues m).2, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
  norm_num
abbrev OddRestrictionIsIdentityAndEvenRestrictionDoubles := p176_l25

theorem p176_l30 {k : ℝ} {n : ℕ} (large : k/2 ≤ (n:ℝ)+1) :
    dist (evenPoint n) (oddPoint n) = 1 ∧
    dist (parityStretch (evenPoint n)) (parityStretch (oddPoint n)) = 2*((n:ℝ)+1)+1 ∧
      k < 2*((n:ℝ)+1)+1 := by
  rw [(parityValues n).1]
  change dist (evenPoint n).val (oddPoint n).val = 1 ∧
    dist (parityStretch (evenPoint n)).val (oddPoint n).val = _ ∧ _
  rw [(parityValues n).2, Real.dist_eq, Real.dist_eq]
  simp only [oddPoint, evenPoint]
  rw [abs_of_pos (by linarith : 0 < 2*(n:ℝ)+2-(2*n+1)),
    abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      0 < 2*(2*(n:ℝ)+2)-(2*n+1))]
  exact ⟨by ring, by ring, by linarith⟩
abbrev EachSufficientlyLateAdjacentPairViolatesTheProposedBound := @p176_l30

theorem example_9_7_3 : ¬ hasConstant parityStretch := by
  rintro ⟨k, _, bound⟩
  obtain ⟨n, large⟩ := exists_nat_gt k
  have estimate := bound (evenPoint n) (oddPoint n)
  obtain ⟨before, after, violation⟩ := p176_l30 (show k/2 ≤ (n:ℝ)+1 by
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [before, after, mul_one] at estimate
  exact violation.not_ge estimate
abbrev SeparatedParityPiecesDoNotGlueLipschitzBounds := example_9_7_3

end OSearcoid.MetricSpaces.Chapter09
