import Laures.ABasicCourseInTopology.Chapter04.Proper
import Laures.ABasicCourseInTopology.Chapter02.SquareQuotients

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Topology Set Chapter02
open scoped unitInterval

private abbrev seam := EndSeam unitInterval.symmHomeomorph

def stripProjection : C(MobiusStrip, Circle) := by
  have h : ∀ x y, seam x y → turn x.1 = turn y.1 := by
    rintro _ _ ⟨u⟩
    exact turn_ends.symm
  exact ⟨Quot.lift (fun z => turn z.1) h, continuous_quot_lift h
    (turn_identification.continuous.comp continuous_fst)⟩

theorem examples_4_2_2_strip : IsProperMap stripProjection := by
  haveI : CompactSpace MobiusStrip :=
    isQuotientMap_quot_mk.surjective.compactSpace (continuous_quot_mk (r := seam))
  exact stripProjection.continuous.isProperMap
abbrev ProperStripProjection := examples_4_2_2_strip

-- A scalar section that changes sign at the seam and is nonzero at a chosen slice.
private theorem weight (t : I) :
    ∃ w : C(↥I,ℝ), w 1 = -w 0 ∧ w t ≠ 0 := by
  by_cases h : (t : ℝ) = 0 ∨ (t : ℝ) = 1
  · refine ⟨⟨fun x => 1 - 2 * (x : ℝ), by fun_prop⟩, by norm_num, ?_⟩
    change 1 - 2 * (t : ℝ) ≠ 0
    rcases h with h | h <;> rw [h] <;> norm_num
  · push Not at h
    exact ⟨⟨fun x => (x : ℝ) * (1-x), by fun_prop⟩, by norm_num,
      mul_ne_zero h.1 (sub_ne_zero.mpr h.2.symm)⟩

theorem figure_4_6 (z : Circle) :
    Nonempty (↥I ≃ₜ {m : MobiusStrip // stripProjection m = z}) := by
  obtain ⟨t, rfl⟩ := turn_identification.surjective z
  let j (u : I) : {m : MobiusStrip // stripProjection m = turn t} := ⟨Quot.mk seam (t,u), rfl⟩
  have hj : Continuous j := (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hs : Function.Surjective j := by
    rintro ⟨m, hm⟩
    induction m using Quot.inductionOn with
    | _ p =>
      rcases p with ⟨s,u⟩
      rcases (example_2_4_7_kernel s t).mp hm with h | ⟨h₁, h₂⟩
      · subst s; exact ⟨u,rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact ⟨u,rfl⟩
      · exact ⟨unitInterval.symm u, Subtype.ext (figure_2_6 u).symm⟩
      · exact ⟨unitInterval.symm u, Subtype.ext (Quot.sound (EndSeam.glue u)).symm⟩
      · exact ⟨u,rfl⟩
  obtain ⟨w, hw, ht⟩ := weight t
  let g (p : ↥I × ↥I) := w p.1 * (2 * (p.2 : ℝ) - 1)
  have he : ∀ x y, seam x y → g x = g y := by
    rintro _ _ ⟨u⟩
    change w 1 * (2 * (u : ℝ) - 1) = w 0 * (2 * (1 - (u : ℝ)) - 1)
    rw [hw]; ring
  let r (m : {m : MobiusStrip // stripProjection m = turn t}) :=
    (Quot.lift g he m.val / w t + 1) / 2
  have hr : Continuous r := by
    have hc : Continuous (Quot.lift g he) := continuous_quot_lift he (by unfold g; fun_prop)
    unfold r
    fun_prop
  have eq : r ∘ j = Subtype.val := by
    funext u
    change (w t * (2 * (u : ℝ) - 1) / w t + 1) / 2 = (u : ℝ)
    field_simp
    <;> ring
  have hj' : IsEmbedding j := .of_comp hj hr (by rw [eq]; exact .subtypeVal)
  exact ⟨hj'.toHomeomorphOfSurjective hs⟩
abbrev StripIntervalFibers := figure_4_6

end Laures.ABasicCourseInTopology.Chapter04
