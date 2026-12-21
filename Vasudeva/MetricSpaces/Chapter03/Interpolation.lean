import Vasudeva.MetricSpaces.Chapter03.LimitExercises
import Mathlib.Topology.Order.LeftRight

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology
open scoped Classical

def finiteGap (F : Set ℝ) (a b : ℝ) :=
  a ∈ F ∧ b ∈ F ∧ a < b ∧ ∀ t ∈ Ioo a b, t ∉ F

def chord (h : ℝ → ℝ) (a b t : ℝ) := h a + (h b - h a)/(b-a)*(t-a)

def enclosingGaps (F : Set ℝ) (t : ℝ) :=
  {p : ℝ × ℝ | finiteGap F p.1 p.2 ∧ t ∈ Ioo p.1 p.2}

def fillGaps (F : Set ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  if inside : (enclosingGaps F t).Nonempty then
    chord h inside.choose.1 inside.choose.2 t
  else h t

variable {F : Set ℝ} {a b x y t : ℝ}

lemma gapUnchanged (h : ℝ → ℝ) (member : x ∈ F) : fillGaps F h x = h x := by
  unfold fillGaps
  exact dif_neg fun ⟨_, gap, inside⟩ => gap.2.2.2 x inside member

lemma gapContainment (lower : a ∈ F) (upper : b ∈ F) (inside : t ∈ Icc a b)
    (gap : finiteGap F x y) (between : t ∈ Ioo x y) : a ≤ x ∧ y ≤ b :=
  ⟨le_of_not_gt fun lt => gap.2.2.2 a ⟨lt, inside.1.trans_lt between.2⟩ lower,
    le_of_not_gt fun lt => gap.2.2.2 b ⟨between.1.trans_le inside.2, lt⟩ upper⟩

lemma gapFormula (h : ℝ → ℝ) (gap : finiteGap F a b) :
    EqOn (fillGaps F h) (chord h a b) (Icc a b) := by
  intro t inside
  rcases inside.1.eq_or_lt with rfl | left
  · simp [gapUnchanged h gap.1, chord]
  rcases inside.2.eq_or_lt with rfl | right
  · rw [gapUnchanged h gap.2.1, chord, div_mul_cancel₀ _ (sub_ne_zero.mpr gap.2.2.1.ne')]
    ring
  have existsGap : (enclosingGaps F t).Nonempty := ⟨(a,b), gap, left, right⟩
  rw [fillGaps, dif_pos existsGap]
  obtain ⟨other, between⟩ := existsGap.choose_spec
  have smaller := gapContainment gap.1 gap.2.1 inside other between
  have larger := gapContainment other.1 other.2.1 (Ioo_subset_Icc_self between) gap ⟨left, right⟩
  rw [le_antisymm larger.1 smaller.1, le_antisymm smaller.2 larger.2]

lemma continuousAcrossHole {h : ℝ → ℝ} (regular : Continuous h)
    (empty : ∀ t ∈ Ioo a b, t ∉ F) : ContinuousOn (fillGaps F h) (Icc a b) := by
  by_cases overlap : ∃ t ∈ Icc a b, (enclosingGaps F t).Nonempty
  · obtain ⟨t, inside, ⟨x,y⟩, gap, between⟩ := overlap
    have lower : x ≤ a := le_of_not_gt fun greater =>
      empty x ⟨greater, between.1.trans_le inside.2⟩ gap.1
    have upper : b ≤ y := le_of_not_gt fun smaller =>
      empty y ⟨inside.1.trans_lt between.2, smaller⟩ gap.2.1
    have affine : Continuous (chord h x y) := by unfold chord; fun_prop
    exact affine.continuousOn.congr ((gapFormula h gap).mono (Icc_subset_Icc lower upper))
  exact regular.continuousOn.congr fun t inside =>
    dif_neg (show ¬(enclosingGaps F t).Nonempty from fun hit => overlap ⟨t, inside, hit⟩)

lemma chordBetween (h : ℝ → ℝ) (order : a < b) (inside : t ∈ Icc a b) :
    chord h a b t ∈ uIcc (h a) (h b) := by
  have positive := sub_pos.mpr order
  have lower := sub_nonneg.mpr inside.1
  have upper := sub_nonneg.mpr inside.2
  unfold chord
  rcases le_total (h a) (h b) with increasing | decreasing
  · rw [uIcc_of_le increasing]
    have sign := sub_nonneg.mpr increasing
    constructor <;> field_simp <;> nlinarith [mul_nonneg sign lower, mul_nonneg sign upper]
  · rw [uIcc_of_ge decreasing]
    have sign := sub_nonneg.mpr decreasing
    constructor <;> field_simp <;> nlinarith [mul_nonneg sign lower, mul_nonneg sign upper]

lemma fillBetween {h : ℝ → ℝ} {lo hi : ℝ} (left : a ∈ F) (right : b ∈ F)
    (bounded : MapsTo h (Icc a b) (Ioo lo hi)) : MapsTo (fillGaps F h) (Icc a b) (Ioo lo hi) := by
  intro t inside
  unfold fillGaps
  split
  · rename_i hit
    obtain ⟨gap, between⟩ := hit.choose_spec
    have limits := gapContainment left right inside gap between
    have first := bounded ⟨limits.1, (between.1.trans_le inside.2).le⟩
    have second := bounded ⟨(inside.1.trans_lt between.2).le, limits.2⟩
    have value := chordBetween h gap.2.2.1 (Ioo_subset_Icc_self between)
    exact ⟨(lt_min first.1 second.1).trans_le value.1, value.2.trans_lt (max_lt first.2 second.2)⟩
  · exact bounded inside

lemma fillContinuous {h : ℝ → ℝ} (regular : Continuous h) (closed : IsClosed F) :
    Continuous (fillGaps F h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases member : x ∈ F
  · have control (ε : ℝ) (positive : 0 < ε) :
        ∃ δ > 0, ∀ a ∈ F, ∀ b ∈ F, x-δ < a → b < x+δ →
          ∀ t ∈ Icc a b, dist (fillGaps F h t) (fillGaps F h x) < ε := by
      obtain ⟨δ, pos, near⟩ := Metric.continuousAt_iff.mp (regular.continuousAt (x := x)) ε positive
      refine ⟨δ, pos, fun a left b right lower upper t inside => ?_⟩
      have image : MapsTo h (Icc a b) (Ioo (h x-ε) (h x+ε)) := by
        intro y within
        have close := near (show dist y x < δ by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [within.1, within.2])
        rw [Real.dist_eq, abs_lt] at close
        exact ⟨by linarith [close.1], by linarith [close.2]⟩
      have bound := fillBetween left right image inside
      rw [gapUnchanged h member, Real.dist_eq, abs_lt]
      constructor <;> linarith [bound.1, bound.2]
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · apply Metric.tendsto_nhds.mpr
      intro ε positive
      obtain ⟨δ, pos, within⟩ := control ε positive
      by_cases hit : ∃ a ∈ Ioo (x-δ) x, a ∈ F
      · obtain ⟨a, inside, left⟩ := hit
        exact (eventually_mem_set.mpr (Icc_mem_nhdsLE inside.2)).mono
          (within a left x member inside.1 (by linarith))
      have empty : ∀ t ∈ Ioo (x-δ) x, t ∉ F := fun t ht htF => hit ⟨t, ht, htF⟩
      have near := continuousAcrossHole regular empty x (right_mem_Icc.mpr (by linarith))
      exact Metric.tendsto_nhds.mp (near.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE (sub_lt_self x pos))) ε positive
    · apply Metric.tendsto_nhds.mpr
      intro ε positive
      obtain ⟨δ, pos, within⟩ := control ε positive
      by_cases hit : ∃ b ∈ Ioo x (x+δ), b ∈ F
      · obtain ⟨b, inside, right⟩ := hit
        exact (eventually_mem_set.mpr (Icc_mem_nhdsGE inside.1)).mono
          (within x member b right (by linarith) inside.2)
      have empty : ∀ t ∈ Ioo x (x+δ), t ∉ F := fun t ht htF => hit ⟨t, ht, htF⟩
      have near := continuousAcrossHole regular empty x (left_mem_Icc.mpr (by linarith))
      exact Metric.tendsto_nhds.mp (near.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (lt_add_of_pos_right x pos))) ε positive
  obtain ⟨a, b, inside, subset⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (closed.isOpen_compl.mem_nhds member)
  exact (continuousAcrossHole regular (fun _ ht => subset ht) x
    (Ioo_subset_Icc_self inside)).continuousAt (Icc_mem_nhds inside.1 inside.2)

-- 157:27-37 A continuous extension can be made affine on every bounded complementary interval.
theorem p157_l27 (closed : IsClosed F) (f : C(F, ℝ)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x : F, g x = f x) ∧
      ∀ a b, finiteGap F a b → EqOn g (chord g a b) (Icc a b) := by
  obtain ⟨h, agrees⟩ := exercise_3_8_22_extension closed f
  refine ⟨fillGaps F h, fillContinuous h.continuous closed,
    fun x => (gapUnchanged h x.property).trans (DFunLike.congr_fun agrees x), ?_⟩
  intro a b gap t inside
  rw [gapFormula h gap inside, chord, chord, gapUnchanged h gap.1, gapUnchanged h gap.2.1]
abbrev InterpolateFiniteGaps := @p157_l27

end Vasudeva.MetricSpaces.Chapter03
