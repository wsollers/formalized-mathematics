import Laures.ABasicCourseInTopology.Chapter04.SeparationExamples
import Laures.ABasicCourseInTopology.Chapter04.CubeClosure

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology TopologicalSpace Cardinal
open scoped unitInterval

private abbrev Labels := Icc (1/2 : ℝ) 1
private abbrev Parameters := ↥Labels × ↥({0}ᶜ : Set ℝ)

-- The zeroth coordinate remembers the label; every other coordinate tests one possible pole.
private def spike (x : Labels) (t : ℝ) (r : I) : ℝ :=
  if r = 0 then x.val else (x.val - r.val) / ((x.val - r.val)^2 + t^2)

private def rounded (p : Parameters) := spike p.1 p.2
private def ambient := closure (range rounded)

private theorem roundContinuous : Continuous rounded := by
  apply continuous_pi
  intro r
  by_cases hr : r = 0
  · simpa [rounded,spike,hr] using
      (continuous_fst.subtype_val : Continuous (fun p : Parameters => p.1.val))
  · have hn (p : Parameters) : 0 < (p.1.val - r.val)^2 + p.2.val^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero p.2.property)
    simp only [rounded, spike, if_neg hr]
    exact (continuous_fst.subtype_val.sub continuous_const).div
      (((continuous_fst.subtype_val.sub continuous_const).pow 2).add
        (continuous_snd.subtype_val.pow 2)) fun p => (hn p).ne'

private def tag (x : Labels) : ambient := by
  have hc : Continuous (spike x) := by
    apply continuous_pi
    intro r
    by_cases hr : r = 0
    · simp [spike, hr]
      exact continuous_const
    by_cases he : x.val = r.val
    · simp [spike, hr, he]
      exact continuous_const
    simp only [spike, if_neg hr]
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg t)).ne'
  have hd : Dense ({0}ᶜ : Set ℝ) :=
    (dense_univ.sdiff_singleton (0 : ℝ)).mono fun _ hx => hx.2
  exact ⟨spike x 0, closure_minimal
    (show ({0}ᶜ : Set ℝ) ⊆ spike x ⁻¹' ambient from
      fun t ht => subset_closure ⟨(x,⟨t,ht⟩),rfl⟩)
    (isClosed_closure.preimage hc) (hd 0)⟩

private def readTag (p : ambient) := p.val 0
private theorem readContinuous : Continuous readTag :=
  (continuous_apply _).comp continuous_subtype_val
private theorem readEq (x : Labels) : readTag (tag x) = x.val := by simp [readTag, tag, spike]

private def testPole (x : Labels) (p : ambient) :=
  (readTag p - x.val) * p.val ⟨x.val, by linarith [x.property.1], x.property.2⟩

private theorem poleOpen (x : Labels) : IsOpen {p | testPole x p ≠ 1} :=
  ((readContinuous.sub continuous_const).mul
    ((continuous_apply _).comp continuous_subtype_val)).isOpen_preimage _ isOpen_compl_singleton

private theorem poleDetect (x y : Labels) : testPole x (tag y) ≠ 1 ↔ y = x := by
  unfold testPole
  rw [readEq]
  by_cases he : y = x
  · simp [he]
  have hn : (⟨x.val, by linarith [x.property.1], x.property.2⟩ : I) ≠ 0 :=
    fun h => by have := congrArg Subtype.val h; simp at this; linarith [x.property.1]
  have hne := sub_ne_zero.mpr (mt Subtype.ext he)
  simp only [tag, spike, if_neg hn, he, zero_pow (by decide : 2 ≠ 0), add_zero, not_false_eq_true]
  exact iff_of_false (fun h => h (by field_simp)) id

private theorem tagsClosed : IsClosed (range tag) := by
  apply closure_subset_iff_isClosed.mp
  intro p hp
  have hr : readTag p ∈ Labels := closure_minimal
    (show range tag ⊆ readTag ⁻¹' Labels by
      rintro _ ⟨x,rfl⟩
      exact show readTag (tag x) ∈ Labels by rw [readEq]; exact x.property)
    (isClosed_Icc.preimage readContinuous) hp
  let x : Labels := ⟨readTag p,hr⟩
  refine ⟨x, ?_⟩
  by_contra h
  have hn : testPole x p ≠ 1 := by simp [testPole,x]
  obtain ⟨_, ⟨ha,hb⟩, y, rfl⟩ := mem_closure_iff.mp hp _
    ((poleOpen x).inter (isOpen_compl_singleton (x := tag x))) ⟨hn,Ne.symm h⟩
  exact hb (congrArg tag ((poleDetect x y).mp ha))

theorem figure_4_5_power : T2Space (↥I → ℝ) ∧ ¬ CompactSpace (↥I → ℝ) ∧
    ¬ T4Space (↥I → ℝ) := by
  have hn : ¬ T4Space (↥I → ℝ) := by
    intro h
    letI : NormalSpace ambient := (isClosed_closure (s := range rounded)).isClosedEmbedding_subtypeVal.normalSpace
    letI : SeparableSpace ambient := (denseRestriction rounded).separableSpace
      (roundContinuous.subtype_mk _)
    letI : DiscreteTopology (range tag) := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      rintro ⟨_,x,rfl⟩
      have he : ({⟨tag x,mem_range_self x⟩} : Set (range tag)) =
          Subtype.val ⁻¹' {p | testPole x p ≠ 1} := by
        ext ⟨_,y,rfl⟩
        exact ⟨fun h => by
          rw [show (⟨tag y,mem_range_self y⟩ : range tag) = ⟨tag x,mem_range_self x⟩ from h]
          exact (poleDetect x x).mpr rfl, fun h => Subtype.ext (congrArg tag ((poleDetect x y).mp h))⟩
      rw [he]
      exact (poleOpen x).preimage continuous_subtype_val
    have hi : Function.Injective (fun x => (⟨tag x,mem_range_self x⟩ : range tag)) := by
      intro x y h
      apply Subtype.ext
      rw [← readEq x, ← readEq y, show tag x = tag y from congrArg Subtype.val h]
    have hm : 𝔠 ≤ #(range tag) := by
      rw [← mk_Icc_real (by norm_num : (1/2 : ℝ) < 1)]
      exact mk_le_of_injective hi
    exact tagsClosed.not_normal_of_continuum_le_mk hm inferInstance
  exact ⟨inferInstance,fun _ => hn exercise_4_1_68,hn⟩
abbrev IntervalPowerNotNormal := figure_4_5_power

end Laures.ABasicCourseInTopology.Chapter04
