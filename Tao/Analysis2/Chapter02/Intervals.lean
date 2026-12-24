import Tao.Analysis2.Chapter02.Connectedness
import Mathlib.Data.EReal.Basic

/-! §2.4. Connected subsets of the line (PDF 46–47). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

def ContainsSegments (E : Set ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x < y → Icc x y ⊆ E

/-- Embed the set in the extended line to allow either endpoint to be infinite. -/
def RealInterval (E : Set ℝ) : Prop :=
  ∃ a b : EReal, Real.toEReal '' E = Icc a b ∨ Real.toEReal '' E = Ico a b ∨
    Real.toEReal '' E = Ioc a b ∨ Real.toEReal '' E = Ioo a b

variable {E : Set ℝ}

theorem exercise_2_4_3 (E : Set ℝ) : ContainsSegments E ↔ RealInterval E := by
  let S := Real.toEReal '' E
  constructor
  · intro segments
    let a := sInf S
    let b := sSup S
    have bounds : S ⊆ Icc a b := fun _ member => ⟨sInf_le member, le_sSup member⟩
    have between : Ioo a b ⊆ S := by
      rintro z ⟨aboveInf, belowSup⟩
      obtain ⟨_, ⟨x, inLeft, rfl⟩, leftOf⟩ := sInf_lt_iff.mp aboveInf
      obtain ⟨_, ⟨y, inRight, rfl⟩, rightOf⟩ := lt_sSup_iff.mp belowSup
      cases z with
      | bot => exact (not_lt_bot leftOf).elim
      | top => exact (not_top_lt rightOf).elim
      | coe z =>
        have lower := EReal.coe_lt_coe_iff.mp leftOf
        have upper := EReal.coe_lt_coe_iff.mp rightOf
        exact ⟨z, segments x inLeft y inRight (lower.trans upper) ⟨lower.le, upper.le⟩, rfl⟩
    refine ⟨a, b, ?_⟩
    by_cases includeLeft : a ∈ S
    · by_cases includeRight : b ∈ S
      · left
        apply Subset.antisymm bounds
        rintro z ⟨lower, upper⟩
        rcases lower.eq_or_lt with rfl | lower
        · exact includeLeft
        rcases upper.eq_or_lt with rfl | upper
        · exact includeRight
        exact between ⟨lower, upper⟩
      · right; left
        apply Subset.antisymm
        · exact fun z member => ⟨(bounds member).1,
            (bounds member).2.lt_of_ne (fun eq => includeRight (eq ▸ member))⟩
        rintro z ⟨lower, upper⟩
        rcases lower.eq_or_lt with rfl | lower
        · exact includeLeft
        exact between ⟨lower, upper⟩
    · by_cases includeRight : b ∈ S
      · right; right; left
        apply Subset.antisymm
        · exact fun z member =>
            ⟨(bounds member).1.lt_of_ne (fun eq => includeLeft (eq.symm ▸ member)),
              (bounds member).2⟩
        rintro z ⟨lower, upper⟩
        rcases upper.eq_or_lt with rfl | upper
        · exact includeRight
        exact between ⟨lower, upper⟩
      · right; right; right
        exact Subset.antisymm (fun z member =>
          ⟨(bounds member).1.lt_of_ne (fun eq => includeLeft (eq.symm ▸ member)),
           (bounds member).2.lt_of_ne (fun eq => includeRight (eq ▸ member))⟩) between
  · rintro ⟨a, b, shape⟩ x inLeft y inRight _ z ⟨lower, upper⟩
    have leftMember : (x : EReal) ∈ Real.toEReal '' E := mem_image_of_mem _ inLeft
    have rightMember : (y : EReal) ∈ Real.toEReal '' E := mem_image_of_mem _ inRight
    have leftBound := EReal.coe_le_coe lower
    have rightBound := EReal.coe_le_coe upper
    have member : (z : EReal) ∈ Real.toEReal '' E := by
      rcases shape with shape | shape | shape | shape <;>
        rw [shape] at leftMember rightMember ⊢
      · exact ⟨leftMember.1.trans leftBound, rightBound.trans rightMember.2⟩
      · exact ⟨leftMember.1.trans leftBound, rightBound.trans_lt rightMember.2⟩
      · exact ⟨leftMember.1.trans_le leftBound, rightBound.trans rightMember.2⟩
      · exact ⟨leftMember.1.trans_le leftBound, rightBound.trans_lt rightMember.2⟩
    obtain ⟨t, inSet, sameValue⟩ := member
    exact (EReal.coe_injective sameValue) ▸ inSet

abbrev SegmentIntervalEquivalence := exercise_2_4_3

theorem connectedContainsSegments (hc : ConnectedSubset RealDistance E) : ContainsSegments E := by
  intro x hx y hy _ z hz
  by_contra hn
  have hxl := hz.1.lt_of_ne (fun e => hn (e ▸ hx))
  have hyl := hz.2.lt_of_ne (fun e => hn (e.symm ▸ hy))
  have hcover : E ⊆ Iio z ∪ Ioi z :=
    fun t ht => lt_or_gt_of_ne (show t ≠ z from fun e => hn (e ▸ ht))
  obtain ⟨t, _, htz, hzt⟩ := ((connectedTest example_1_1_4 _).mp hc).2 (Iio z) (Ioi z)
    ((openBridge _).mpr isOpen_Iio) ((openBridge _).mpr isOpen_Ioi)
    hcover ⟨x, hx, hxl⟩ ⟨y, hy, hyl⟩
  exact (lt_asymm (show t < z from htz) hzt)

theorem supremumCrossing (h : ContainsSegments E) {V W : Set ℝ}
    (hv : OpenIn RealDistance V) (hw : OpenIn RealDistance W) (hc : E ⊆ V ∪ W)
    {x y : ℝ} (hx : x ∈ E ∩ V) (hy : y ∈ E ∩ W) (hxy : x < y) :
    (E ∩ (V ∩ W)).Nonempty := by
  let S := Icc x y ∩ V
  let z := sSup S
  have hsub := h x hx.1 y hy.1 hxy
  have hs : x ∈ S := ⟨⟨le_rfl, hxy.le⟩, hx.2⟩
  have hb : ∀ t ∈ S, t ≤ y := fun t ht => ht.1.2
  have hu : ∀ t ∈ S, t ≤ z := fun t ht => le_csSup ⟨y, hb⟩ ht
  have hxz : x ≤ z := hu x hs
  have hzy : z ≤ y := csSup_le ⟨x, hs⟩ hb
  have hz := hsub ⟨hxz, hzy⟩
  rcases hc hz with hV | hW
  · rcases hzy.eq_or_lt with he | hlt
    · exact ⟨z, hz, hV, he.symm ▸ hy.2⟩
    obtain ⟨r, hr, hball⟩ := (proposition_1_2_15_a example_1_1_4 _).2.mp hv z hV
    obtain ⟨t, hzt, ht⟩ := exists_between (lt_min hlt (lt_add_of_pos_right z hr))
    have hm : t ∈ OpenBall RealDistance z r := by
      change |t - z| < r
      rw [abs_lt]
      constructor <;> linarith [(lt_min_iff.mp ht).2]
    exact (hzt.not_ge (hu t ⟨⟨hxz.trans hzt.le, (lt_min_iff.mp ht).1.le⟩, hball hm⟩)).elim
  · obtain ⟨r, hr, hball⟩ := (proposition_1_2_15_a example_1_1_4 _).2.mp hw z hW
    obtain ⟨t, ht, htz⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨x, hs⟩)
      (sub_lt_self z hr)
    have hm : t ∈ OpenBall RealDistance z r := by
      change |t - z| < r
      rw [abs_lt]
      constructor <;> linarith [hu t ht]
    exact ⟨t, hsub ht.1, ht.2, hball hm⟩

theorem theorem_2_4_5 (hne : E.Nonempty) :
    (ConnectedSubset RealDistance E ↔ ContainsSegments E) ∧
    (ContainsSegments E ↔ RealInterval E) := by
  refine ⟨⟨connectedContainsSegments, fun h => (connectedTest example_1_1_4 E).mpr ⟨hne, ?_⟩⟩,
    exercise_2_4_3 E⟩
  rintro V W hv hw hc ⟨x, hx⟩ ⟨y, hy⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact supremumCrossing h hv hw hc hx hy hxy
  · exact ⟨x, hx.1, hx.2, hy.2⟩
  · rw [inter_comm V W]
    exact supremumCrossing h hw hv (by rwa [union_comm]) hy hx hyx

abbrev ConnectedRealIntervals := @theorem_2_4_5

end

end Tao.Analysis2.Chapter02
