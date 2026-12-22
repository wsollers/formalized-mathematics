import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.Set.Finite.Basic

namespace Hilbert.FoundationsOfGeometry.Appendix

variable (G : Type*) [Group G] {Point : Type*} [MulAction G Point]

abbrev p093_l36 (center : Point) := MulAction.stabilizer G center
abbrev Rotations := @p093_l36

theorem p094_l05 (first second : G) (A : Point) :
    second • (first • A) = (second * first) • A := (mul_smul _ _ _).symm
abbrev ComposeDisplacements := @p094_l05

def p094_l11 (center start : Point) : Set Point :=
  MulAction.orbit (p093_l36 G center) start
abbrev TrueCircle := @p094_l11

theorem p094_l09 (center start : Point) :
    p094_l11 G center start = {B | ∃ g : G, g • center = center ∧ g • start = B} := by
  ext B
  constructor
  · intro member
    obtain ⟨g, image⟩ := MulAction.mem_orbit_iff.mp member
    exact ⟨g.val, g.property, image⟩
  · rintro ⟨g, fixed, image⟩
    exact MulAction.mem_orbit_iff.mpr ⟨⟨g, fixed⟩, image⟩
abbrev CircleMembershipByRotation := @p094_l09

theorem p094_l12 (center start : Point) (distinct : start ≠ center) :
    center ∉ p094_l11 G center start := by
  rw [p094_l09]
  rintro ⟨motion, fixed, image⟩
  exact distinct (smul_left_cancel motion (image.trans fixed.symm))
abbrev TrueCircleExcludesItsCenter := @p094_l12

def p094_l14 (Point : Type*) [MulAction G Point] : Prop :=
  ∀ center start : Point, start ≠ center → (p094_l11 G center start).Infinite
abbrev InfiniteRotationOrbits := @p094_l14

variable [TopologicalSpace Point]

def p094_l35 (Point : Type*) [MulAction G Point] [TopologicalSpace Point] : Prop :=
  IsClosed {pair : (Point × Point × Point) × (Point × Point × Point) |
    ∃ g : G, g • pair.1.1 = pair.2.1 ∧ g • pair.1.2.1 = pair.2.2.1 ∧
      g • pair.1.2.2 = pair.2.2.2}
abbrev ClosedTripleRelation := @p094_l35

theorem p095_l03 (closed : p094_l35 G Point) (center : Point) :
    IsClosed {pair : (Point × Point) × (Point × Point) |
      ∃ g : G, g • center = center ∧ g • pair.1.1 = pair.2.1 ∧ g • pair.1.2 = pair.2.2} := by
  let lift := fun pair : (Point × Point) × (Point × Point) =>
    ((center, pair.1), (center, pair.2))
  have continuous : Continuous lift :=
    (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  exact IsClosed.preimage continuous closed
abbrev ClosedSegmentRelationForRotations := @p095_l03

theorem p095_l07 (closed : p094_l35 G Point) :
    IsClosed {pair : (Point × Point) × (Point × Point) |
      ∃ g : G, g • pair.1.1 = pair.2.1 ∧ g • pair.1.2 = pair.2.2} := by
  let lift := fun pair : (Point × Point) × (Point × Point) =>
    ((pair.1.1, pair.1), (pair.2.1, pair.2))
  have continuous : Continuous lift :=
    (continuous_fst.fst.prodMk continuous_fst).prodMk (continuous_snd.fst.prodMk continuous_snd)
  unfold p094_l35 at closed
  simpa only [Set.preimage_setOf_eq, lift, and_self_left] using closed.preimage continuous
abbrev ClosedSegmentRelation := @p095_l07

theorem p095_l10 (closed : p094_l35 G Point) (center : Point) :
    IsClosed {pair : Point × Point | ∃ g : G, g • center = center ∧ g • pair.1 = pair.2} := by
  let lift := fun pair : Point × Point => ((center, pair.1), (center, pair.2))
  have continuous : Continuous lift :=
    (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  simpa only [Set.preimage_setOf_eq, lift, and_self_left] using
    (p095_l03 G closed center).preimage continuous
abbrev ClosedPointRelationForRotations := @p095_l10

theorem p095_l23 (closed : p094_l35 G Point) (center start : Point) :
    IsClosed (p094_l11 G center start) := by
  rw [p094_l09]
  have continuous : Continuous (fun B : Point => (start, B)) :=
    continuous_const.prodMk continuous_id
  exact (p095_l10 G closed center).preimage continuous
abbrev TrueCirclesAreClosed := @p095_l23

theorem p095_l37 (center start A B : Point) (first : A ∈ p094_l11 G center start)
    (second : B ∈ p094_l11 G center start) : ∃ g : p093_l36 G center, g • A = B := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp first
  obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp second
  exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩
abbrev RotationsActTransitivelyOnTrueCircle := @p095_l37

end Hilbert.FoundationsOfGeometry.Appendix
