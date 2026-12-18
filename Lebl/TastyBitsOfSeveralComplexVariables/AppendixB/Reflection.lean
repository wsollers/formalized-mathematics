import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Examples

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Complex MeasureTheory
open scoped Topology ComplexConjugate Interval
variable {U : Set ℂ} {f : ℂ → ℂ}

-- The open rectangle may touch the axis at its boundary. If it crosses
-- the axis, add the two rectangles cut there, cancelling the common edge.
private lemma across_axis (o : IsOpen U) (c : ContinuousOn f U)
    (d : DifferentiableOn ℂ f (U \ Axis U)) : DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn o).mp
    ⟨fun z w s => ?_,c⟩
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  have side (a b : ℝ) (t : [[a,b]] ⊆ [[z.im,w.im]])
      (n : (0:ℝ) ∉ Ioo (min a b) (max a b)) :=
    integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      ⟨z.re,a⟩ ⟨w.re,b⟩ (c.mono (fun _ h => s ⟨h.1,t h.2⟩))
        (d.mono fun u h => ⟨s ⟨⟨h.1.1.le,h.1.2.le⟩,t ⟨h.2.1.le,h.2.2.le⟩⟩,
          fun l => n ((show u.im = 0 from l.2) ▸ h.2)⟩)
  by_cases m : (0:ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have v : (0:ℝ) ∈ [[z.im,w.im]] := ⟨m.1.le,m.2.le⟩
    have L : [[z.im,0]] ⊆ [[z.im,w.im]] := uIcc_subset_uIcc left_mem_uIcc v
    have R : [[0,w.im]] ⊆ [[z.im,w.im]] := uIcc_subset_uIcc v right_mem_uIcc
    have p := side z.im 0 L (by
      rcases le_total z.im 0 with h|h
      · simp [max_eq_right h]
      simp [min_eq_right h])
    have q := side 0 w.im R (by
      rcases le_total 0 w.im with h|h
      · simp [min_eq_left h]
      simp [max_eq_left h])
    have vertical (x : ℝ) (hx : x ∈ [[z.re,w.re]]) {a b : ℝ}
        (u : [[a,b]] ⊆ [[z.im,w.im]]) :
        IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      exact c.comp (show ContinuousOn (fun y : ℝ => (x:ℂ) + y * I) [[a,b]] by fun_prop)
        (fun y hy => s (by simp [Rectangle,mem_reProdIm,hx,u hy]))
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (vertical _ right_mem_uIcc L) (vertical _ right_mem_uIcc R),
      ← intervalIntegral.integral_add_adjacent_intervals
        (vertical _ left_mem_uIcc L) (vertical _ left_mem_uIcc R),smul_add,smul_add]
    linear_combination p + q
  exact side z.im w.im subset_rfl m

theorem theorem_B_32 (u : Chapter00.Domain U) (s : SymmetricDomain U)
    (c : ContinuousOn f (Upper U ∪ Axis U)) (d : DifferentiableOn ℂ f (Upper U))
    (e : ∀ z ∈ Axis U, (f z).im = 0) : DifferentiableOn ℂ (SchwarzExtension f) U := by
  have up {z : ℂ} (m : z ∈ U) (h : 0 ≤ z.im) : z ∈ Upper U ∪ Axis U :=
    h.eq_or_lt.elim (fun t => .inr ⟨m,t.symm⟩) (fun t => .inl ⟨m,t⟩)
  refine across_axis u.1 ?_ (theorem_B_32_off_axis u.1 s d)
  unfold SchwarzExtension p213_l40
  apply ContinuousOn.if
  · rintro z ⟨m,h⟩
    have t : z.im = 0 := frontier_lt_subset_eq continuous_im continuous_const h
    rw [conj_eq_iff_im.mpr t,conj_eq_iff_im.mpr (e z ⟨m,t⟩)]
  · refine continuous_conj.comp_continuousOn (c.comp continuous_conj.continuousOn ?_)
    rintro z ⟨m,h⟩
    have t : z.im ≤ 0 := closure_lt_subset_le continuous_im continuous_const h
    exact up (s m) (by simpa using t)
  apply c.mono
  rintro z ⟨m,h⟩
  exact up m (closure_minimal (fun _ t => le_of_not_gt t)
    (isClosed_le continuous_const continuous_im) h)
abbrev SchwarzReflection := @theorem_B_32

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
