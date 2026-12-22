import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Set Function

abbrev p021_l15 := ℝ
abbrev RealLine := p021_l15
abbrev p021_l16 := ℚ
abbrev RationalNumbers := p021_l16
abbrev p021_l17 := {x : ℝ | Irrational x}
abbrev IrrationalNumbers := p021_l17
abbrev p021_l18 := ℕ+
abbrev PositiveIntegers := p021_l18
abbrev p021_l19 := ℤ
abbrev Integers := p021_l19

variable {X Y Index : Type*}

abbrev p021_l20 (X : Type*) : Set X := ∅
abbrev EmptySet := p021_l20

theorem p021_l21 (members : Set X) : membersᶜ = univ \ members :=
  compl_eq_univ_sdiff members
abbrev AmbientComplement := @p021_l21

theorem p021_l22 (condition : X → Prop) (point : X) :
    (point ∈ {x | condition x} ↔ condition point) ∧
    (point ∉ {x | condition x} ↔ ¬condition point) := ⟨Iff.rfl, Iff.rfl⟩
abbrev SetBuilderMembership := @p021_l22

theorem p021_l26 (left right : Set X) (point : X) :
    point ∈ left ∪ right ↔ point ∈ left ∨ point ∈ right := mem_union _ _ _
abbrev UnionMembership := @p021_l26

theorem p021_l28 (left right : Set X) (point : X) :
    point ∈ left ∩ right ↔ point ∈ left ∧ point ∈ right := mem_inter_iff _ _ _
abbrev IntersectionMembership := @p021_l28

theorem p021_l31 (family : Index → Set X) (point : X) :
    point ∈ ⋃ i, family i ↔ ∃ i, point ∈ family i := mem_iUnion
abbrev IndexedUnionMembership := @p021_l31

theorem p021_l34 (family : Set (Set X)) (point : X) :
    point ∈ ⋃₀ family ↔ ∃ member ∈ family, point ∈ member := mem_sUnion
abbrev FamilyUnionMembership := @p021_l34

theorem p022_l32 (family : Set (Set X)) (point : X) :
    point ∈ ⋂₀ family ↔ ∀ member ∈ family, point ∈ member := mem_sInter
abbrev FamilyIntersectionMembership := @p022_l32

theorem p022_l33 (family : Index → Set X) (point : X) :
    point ∈ ⋂ i, family i ↔ ∀ i, point ∈ family i := mem_iInter
abbrev IndexedIntersectionMembership := @p022_l33

theorem p022_l34 (small large : Set X) : small ⊆ large ↔ ∀ x ∈ small, x ∈ large :=
  Iff.of_eq subset_def
abbrev Inclusion := @p022_l34

def p022_l36 (small large : Set X) : Prop := small ⊆ large ∧ small.Nonempty ∧ small ≠ large
abbrev NonemptyProperSubset := @p022_l36

theorem p022_l37 (left right : Set X) : left \ right = left ∩ rightᶜ := Set.sdiff_eq _ _
abbrev DifferenceAsIntersection := @p022_l37

theorem p022_l38 (left right : Set X) : Disjoint left right ↔ left ∩ right = ∅ :=
  disjoint_iff_inter_eq_empty
abbrev DoesNotMeet := @p022_l38

def p022_l40 (left right : Set X) : Prop := (left ∩ right).Nonempty
abbrev Meets := @p022_l40

def p022_l41 (left right : Set X) (point : X) : Prop := point ∈ left ∩ right
abbrev MeetsAt := @p022_l41

theorem p022_l42 (members : Set X) :
    (∃! x, x ∈ members) ↔ ∃ x, members = {x} := by
  constructor
  · rintro ⟨point, belongs, unique⟩
    refine ⟨point, Set.ext fun other => ?_⟩
    rw [mem_singleton_iff]
    exact ⟨unique other, fun same => same.symm ▸ belongs⟩
  · rintro ⟨point, rfl⟩
    exact ⟨point, rfl, fun _ belongs => mem_singleton_iff.mp belongs⟩
abbrev SingletonCharacterization := @p022_l42

abbrev p022_l44 (family : Set (Set X)) : Prop := family.Pairwise Disjoint
abbrev DisjointFamily := @p022_l44

abbrev p022_l46 := @Set.Icc ℝ _
abbrev ClosedInterval := p022_l46
abbrev p022_l47 := @Set.Ioo ℝ _
abbrev OpenInterval := p022_l47

theorem p022_l49 (a b : ℝ) : Icc a b \ {b} = Ico a b := Icc_sdiff_right
abbrev DeleteRightEndpoint := p022_l49

def p022_l50 (a b : ℝ) := Ioo a b ∪ {b}
abbrev AdjoinRightEndpoint := p022_l50

theorem p022_l50_standard {a b : ℝ} (ordered : a < b) : p022_l50 a b = Ioc a b :=
  Ioo_union_right ordered
abbrev AdjoinRightEndpointStandard := @p022_l50_standard

abbrev p022_l51 := @Set.Iio ℝ _
abbrev OpenLowerRay := p022_l51
abbrev p022_l52 := @Set.Ici ℝ _
abbrev ClosedUpperRay := p022_l52

abbrev p022_l54 (members : Set X) := members.indicator (fun _ => (1 : ℝ))
abbrev CharacteristicFunction := @p022_l54

theorem p022_l57 (map : X → Y) (members : Set X) (value : Y) :
    value ∈ map '' members ↔ ∃ x ∈ members, map x = value := Iff.rfl
abbrev ImageMembership := @p022_l57

theorem p022_l58 (map : X → Y) (target : Set Y) (point : X) :
    point ∈ map ⁻¹' target ↔ map point ∈ target := Iff.rfl
abbrev PreimageMembership := @p022_l58

def p022_l59 (map : X → ℝ) (bound : ℝ) := {x | map x < bound}
abbrev StrictSublevelSet := @p022_l59
def p022_l60 (map : X → Y) (value : Y) := {x | map x = value}
abbrev LevelSet := @p022_l60
def p022_l61 [Zero Y] (map : X → Y) := p022_l60 map 0
abbrev ZeroSet := @p022_l61

theorem p022_l62 (map : X → Y) :
    Injective map ↔ ∀ x y, x ≠ y → map x ≠ map y := by
  exact ⟨fun injective _ _ => injective.ne,
    fun separates x y equal => Classical.byContradiction fun distinct => separates x y distinct equal⟩
abbrev OneToOne := @p022_l62

theorem p022_l63 (map : X → Y) : Surjective map ↔ map '' univ = univ := by
  rw [image_univ, range_eq_univ]
abbrev Onto := @p022_l63

abbrev p022_l64 (map : X → Y) := Bijective map
abbrev OneToOneCorrespondence := @p022_l64

abbrev p023_l03 (domain codomain : Type*) := domain → codomain
abbrev Maps := p023_l03

theorem p023_l12 {x a b : ℝ} (cosine : Real.cos x ≠ 1) (equal : x * a = x * b) :
    x ≠ 0 ∧ a = b := by
  have nonzero : x ≠ 0 := by
    rintro rfl
    exact cosine Real.cos_zero
  exact ⟨nonzero, mul_left_cancel₀ nonzero equal⟩
abbrev CosineAllowsCancellation := @p023_l12

theorem p023_l38 (members : Set X) : members = ∅ ↔ ∀ point, point ∉ members :=
  eq_empty_iff_forall_notMem
abbrev UniqueEmptySet := @p023_l38

theorem p023_l39 (members : Set X) : ∅ ⊆ members := empty_subset _
abbrev EmptySubset := @p023_l39

theorem p023_l40 {small large : Set X} (included : small ⊆ large) :
    largeᶜ ⊆ smallᶜ ∧ (univ : Set X)ᶜ = ∅ :=
  ⟨compl_subset_compl.mpr included, compl_univ⟩
abbrev ComplementReversesInclusion := @p023_l40

theorem p023_l42 (condition : X → Prop) : ∀ x ∈ (∅ : Set X), condition x :=
  fun _ impossible => False.elim impossible
abbrev VacuityOnEmptySet := @p023_l42

private theorem powerGap {small large exponent : ℕ} (ordered : small ≤ large)
    (bounded : small ≤ 3) (degree : 3 ≤ exponent) :
    small ^ exponent + large ^ exponent < (large + 1) ^ exponent := by
  induction exponent, degree using Nat.le_induction with
  | base =>
    have squares := Nat.pow_le_pow_left ordered 2
    nlinarith [Nat.mul_le_mul_right (small ^ 2) bounded]
  | succ exponent _ previous =>
    calc
      _ ≤ (small ^ exponent + large ^ exponent) * (large + 1) := by
        rw [pow_succ, pow_succ, add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le.step ordered))
          (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ < _ := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right previous (Nat.succ_pos _)

private theorem lowerBoundOfPowerSum {small large result exponent : ℕ}
    (positive : 0 < small) (ordered : small ≤ large) (degree : 3 ≤ exponent)
    (equation : small ^ exponent + large ^ exponent = result ^ exponent) :
    3 < small ∧ 3 < large ∧ 3 < result := by
  have larger : large < result := by
    by_contra! reversed
    have powerOrder := Nat.pow_le_pow_left reversed exponent
    have nonzero := pow_pos positive exponent
    omega
  have lower : 3 < small := by
    by_contra! bounded
    have gap := powerGap ordered bounded degree
    have powerOrder := Nat.pow_le_pow_left (Nat.succ_le_of_lt larger) exponent
    rw [equation] at gap
    exact (not_lt_of_ge powerOrder) gap
  exact ⟨lower, lower.trans_le ordered, (lower.trans_le ordered).trans larger⟩

theorem p023_l45 {a b c : ℕ+} {n : ℕ} (degree : 2 < n)
    (equation : (a : ℕ) ^ n + (b : ℕ) ^ n = (c : ℕ) ^ n) :
    3 < (a : ℕ) ∧ 3 < (b : ℕ) ∧ 3 < (c : ℕ) := by
  rcases le_total (a : ℕ) (b : ℕ) with ordered | reversed
  · exact lowerBoundOfPowerSum a.property ordered degree equation
  · rw [add_comm] at equation
    obtain ⟨lowerB, lowerA, lowerC⟩ := lowerBoundOfPowerSum b.property reversed degree equation
    exact ⟨lowerA, lowerB, lowerC⟩
abbrev PowerSumEntriesExceedThree := @p023_l45

theorem p023_l48 (X : Type*) : (∅ : Set X).Finite := finite_empty
abbrev EmptySetFinite := p023_l48

end Wilansky.TopologyForAnalysis.Chapter01
