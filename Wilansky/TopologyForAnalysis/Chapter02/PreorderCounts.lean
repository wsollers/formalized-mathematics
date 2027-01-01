import Wilansky.TopologyForAnalysis.Chapter02.FiniteCounts
import Wilansky.TopologyForAnalysis.Chapter02.FinitePreorders
import Mathlib.Data.Finset.Lattice.Fold

namespace Wilansky.TopologyForAnalysis.Chapter02
open FinitePreorders
variable {n : ℕ}

abbrev DistinguishesPoints (family : FamilyCode n) :=
  ∀ x y : Fin n, x ≠ y → ∃ U ∈ family, ¬ (x ∈ U ↔ y ∈ U)

instance (family : FamilyCode n) : Decidable (DistinguishesPoints family) :=
  inferInstanceAs (Decidable (∀ x y : Fin n, x ≠ y → ∃ U ∈ family, ¬ (x ∈ U ↔ y ∈ U)))

/-- `x` precedes `y` when every member containing `x` contains `y`. -/
def familyOrder (family : FamilyCode n) : Rel (Fin n) :=
  fun x y => decide (∀ U ∈ family, x ∈ U → y ∈ U)

def upperFamily (r : Rel (Fin n)) : FamilyCode n :=
  Finset.univ.filter fun U => ∀ x ∈ U, ∀ y, r x y → y ∈ U

theorem mem_upperFamily {r : Rel (Fin n)} {U : Finset (Fin n)} :
    U ∈ upperFamily r ↔ ∀ x ∈ U, ∀ y, r x y → y ∈ U := by
  simp [upperFamily]

theorem familyOrder_iff {family : FamilyCode n} {x y : Fin n} :
    familyOrder family x y = true ↔ ∀ U ∈ family, x ∈ U → y ∈ U := decide_eq_true_iff

theorem upperFamily_familyOrder {family : FamilyCode n} (valid : passesTopologyTest family) :
    upperFamily (familyOrder family) = family := by
  obtain ⟨empty, whole, binary⟩ := valid
  ext U
  rw [mem_upperFamily]
  refine ⟨fun upper => ?_, fun member x inside y below => familyOrder_iff.1 below U member inside⟩
  let least (x : Fin n) : Finset (Fin n) := (family.filter (x ∈ ·)).inf id
  have leastMember (x : Fin n) : least x ∈ family :=
    Finset.inf_mem (family : Set (Finset (Fin n))) whole
      (fun V first W second => (binary V first W second).1) _ _
      fun V member => (Finset.mem_filter.mp member).1
  have contains (x : Fin n) : x ∈ least x := Finset.singleton_subset_iff.mp <|
    Finset.le_inf fun V member => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp member).2
  have below {x y : Fin n} (inside : y ∈ least x) : familyOrder family x y = true :=
    familyOrder_iff.2 fun V member start =>
      (Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨member, start⟩) : least x ≤ V) inside
  have union : U.sup least = U := by
    apply le_antisymm
    · exact Finset.sup_le fun x inside y near => upper x inside y (below near)
    · exact fun x inside => (Finset.le_sup (f := least) inside : least x ≤ _) (contains x)
  rw [← union]
  exact Finset.sup_mem (family : Set (Finset (Fin n))) empty
    (fun V first W second => (binary V first W second).2) _ _ fun x _ => leastMember x

theorem familyOrder_upperFamily {r : Rel (Fin n)} (refl : ∀ x, r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) : familyOrder (upperFamily r) = r := by
  funext x y
  rw [Bool.eq_iff_iff, familyOrder_iff]
  refine ⟨fun all => ?_, fun rel U member inside => mem_upperFamily.1 member x inside y rel⟩
  have upper : Finset.univ.filter (fun z => r x z = true) ∈ upperFamily r :=
    mem_upperFamily.2 fun z inside w rel => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, trans x z w (Finset.mem_filter.mp inside).2 rel⟩
  exact (Finset.mem_filter.mp
    (all _ upper (Finset.mem_filter.mpr ⟨Finset.mem_univ _, refl x⟩))).2

theorem upperFamily_passes (r : Rel (Fin n)) : passesTopologyTest (upperFamily r) := by
  refine ⟨mem_upperFamily.2 (by simp), mem_upperFamily.2 (by simp), fun U first V second => ?_⟩
  rw [mem_upperFamily] at first second
  constructor <;> rw [mem_upperFamily]
  · intro x inside y rel
    rw [Finset.mem_inter] at inside ⊢
    exact ⟨first x inside.1 y rel, second x inside.2 y rel⟩
  · intro x inside y rel
    rw [Finset.mem_union] at inside ⊢
    exact inside.imp (fun h => first x h y rel) (fun h => second x h y rel)

theorem separates_iff (family : FamilyCode n) : DistinguishesPoints family ↔
    ∀ x y, familyOrder family x y → familyOrder family y x → x = y := by
  simp only [familyOrder_iff]
  constructor
  · intro separates x y first second
    by_contra different
    obtain ⟨U, member, split⟩ := separates x y different
    exact split ⟨first U member, second U member⟩
  · intro anti x y different
    by_contra none
    push Not at none
    exact different (anti x y (fun U member => (none U member).1) fun U member => (none U member).2)

/-- Topologies correspond to preorders, and T0 topologies to partial orders. -/
theorem count_eq_preorderCount (strict : Bool) (n : ℕ) :
    (Finset.univ.filter fun family : FamilyCode n =>
      passesTopologyTest family ∧ (strict = true → DistinguishesPoints family)).card =
      preorderCount strict (Fin n) := by
  refine Finset.card_bij' (fun family _ => familyOrder family) (fun r _ => upperFamily r)
    ?_ ?_ ?_ ?_
  · intro family member
    have valid := (Finset.mem_filter.mp member).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => familyOrder_iff.2 fun _ _ h => h,
      fun x y z first second => familyOrder_iff.2 fun U inside start =>
        familyOrder_iff.1 second U inside (familyOrder_iff.1 first U inside start),
      fun s => (separates_iff family).1 (valid.2 s)⟩
  · intro r member
    obtain ⟨refl, trans, anti⟩ := (Finset.mem_filter.mp member).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, upperFamily_passes r, fun s => ?_⟩
    rw [separates_iff, familyOrder_upperFamily refl trans]
    exact anti s
  · intro family member
    exact upperFamily_familyOrder (Finset.mem_filter.mp member).2.1
  · intro r member
    obtain ⟨refl, trans, _⟩ := (Finset.mem_filter.mp member).2
    exact familyOrder_upperFamily refl trans

theorem topologyCount_eq (n : ℕ) : TopologyCount n = preorderCount false (Fin n) := by
  rw [← count_eq_preorderCount]
  simp [TopologyCount, p032_l23]

-- Supplied proofs of the note to §2.1 Problem 201 (printed p. 12, PDF 32:25–26).
theorem p032_l25_five : TopologyCount 5 = 6942 := (topologyCount_eq 5).trans preorders_five
abbrev FivePointTopologyCount := p032_l25_five

theorem p032_l25_six : TopologyCount 6 = 209527 := (topologyCount_eq 6).trans preorders_six
abbrev SixPointTopologyCount := p032_l25_six

end Wilansky.TopologyForAnalysis.Chapter02
