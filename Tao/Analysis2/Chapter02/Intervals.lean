import Tao.Analysis2.Chapter02.Connectedness
import Tao.Analysis1.Chapter09.Closure

/-! §2.4. Connected subsets of the line (PDF 46–47). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

def ContainsSegments (E : Set ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x < y → Icc x y ⊆ E

open Tao.Analysis1.Chapter09 in
def RealInterval (E : Set ℝ) : Prop :=
  ∃ a b : EReal, Real.toEReal '' E = ExtendedClosedInterval a b ∨
    Real.toEReal '' E = ExtendedRightOpen a b ∨ Real.toEReal '' E = ExtendedLeftOpen a b ∨
    Real.toEReal '' E = ExtendedOpenInterval a b

variable {E : Set ℝ}

theorem exercise_2_4_3 (E : Set ℝ) : ContainsSegments E ↔ RealInterval E := by
  let S := Real.toEReal '' E
  constructor
  · intro h
    let a := sInf S
    let b := sSup S
    have hs : S ⊆ Icc a b := fun _ ht => ⟨sInf_le ht, le_sSup ht⟩
    have hi : Ioo a b ⊆ S := by
      rintro z ⟨haz, hzb⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := sInf_lt_iff.mp haz
      obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ := lt_sSup_iff.mp hzb
      cases z with
      | bot => exact (not_lt_bot hxz).elim
      | top => exact (not_top_lt hzy).elim
      | coe z =>
        have xl := EReal.coe_lt_coe_iff.mp hxz
        have yl := EReal.coe_lt_coe_iff.mp hzy
        exact ⟨z, h x hx y hy (xl.trans yl) ⟨xl.le, yl.le⟩, rfl⟩
    refine ⟨a, b, ?_⟩
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · left
        apply Subset.antisymm hs
        rintro z ⟨hx, hy⟩
        rcases hx.eq_or_lt with rfl | hx
        · exact ha
        rcases hy.eq_or_lt with rfl | hy
        · exact hb
        exact hi ⟨hx, hy⟩
      · right; left
        apply Subset.antisymm
        · exact fun z hz => ⟨(hs hz).1, (hs hz).2.lt_of_ne (fun e => hb (e ▸ hz))⟩
        rintro z ⟨hx, hy⟩
        rcases hx.eq_or_lt with rfl | hx
        · exact ha
        exact hi ⟨hx, hy⟩
    · by_cases hb : b ∈ S
      · right; right; left
        apply Subset.antisymm
        · exact fun z hz => ⟨(hs hz).1.lt_of_ne (fun e => ha (e.symm ▸ hz)), (hs hz).2⟩
        rintro z ⟨hx, hy⟩
        rcases hy.eq_or_lt with rfl | hy
        · exact hb
        exact hi ⟨hx, hy⟩
      · right; right; right
        exact Subset.antisymm (fun z hz => ⟨(hs hz).1.lt_of_ne (fun e => ha (e.symm ▸ hz)),
          (hs hz).2.lt_of_ne (fun e => hb (e ▸ hz))⟩) hi
  · rintro ⟨a, b, ht⟩ x hx y hy _ z hz
    have hc : OrdConnected S := by
      unfold S
      rcases ht with h | h | h | h <;> rw [h] <;>
        first | exact ordConnected_Icc | exact ordConnected_Ico |
          exact ordConnected_Ioc | exact ordConnected_Ioo
    have hm : (z : EReal) ∈ S := hc.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      ⟨EReal.coe_le_coe hz.1, EReal.coe_le_coe hz.2⟩
    obtain ⟨t, ht, he⟩ := hm
    exact (EReal.coe_injective he) ▸ ht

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
