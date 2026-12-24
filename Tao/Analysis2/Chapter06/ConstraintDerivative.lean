import Tao.Analysis2.Chapter06.ReplaceCoordinate

/-! PDF 155–156. Establish continuous differentiability of the
constraint map one component at a time. Then use the inverse
theorem on its nonsingular derivative. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] (i : Fin (n+1))
variable {E : Set (RowVector (n+1))} {f : RowVector (n+1) → ℝ}
variable {A : RowVector (n+1) → RowVector (n+1) → RowVector 1}
variable {y : RowVector (n+1)}

theorem constraintPartial (h : DerivativeField E (scalarMap f) A)
    (j : Fin (n+1)) (hy : y ∈ E) :
    HasPartial E (constraintMap i f) y j (constraintLinear i (A y) (basisRow j)) := by
  have hx : y ∈ interior E := by rwa [h.domain.interior_eq]
  have hu := (p136_l52 hx).mp (p137_l29 hx (h.derivative _ hy) j).1 0
  have hv := (p136_l52 hx).mp (p137_l29 hx (derivativeIdentity hx) j).1
  rw [p136_l52 hx]
  intro k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp only [constraintLinear,constraintValue]
    exact hu
  · intro l
    simp only [constraintLinear,constraintOther]
    exact hv (i.succAbove l)

theorem p155_l23 (h : DerivativeField E (scalarMap f) A) :
    DerivativeField E (constraintMap i f) (fun x => constraintLinear i (A x)) := by
  have hc (v : RowVector (n+1)) : ContinuousOn (fun x => constraintLinear i (A x) v) E := by
    simp_rw [constraintShift]
    have ht := (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_continuousOn
      (h.continuous v)
    exact (show ContinuousOn (fun _ => v) E from continuousOn_const).add
      ((ht.sub (show ContinuousOn (fun _ => v i) E from continuousOn_const)).smul
        (show ContinuousOn (fun _ => basisRow i) E from continuousOn_const))
  refine ⟨h.domain,fun x hx => ?_,hc⟩
  let D := fun j z => constraintLinear i (A z) (basisRow j)
  have ht := theorem_6_3_8 (D := D) (Subset.rfl : E ⊆ E) (x := x)
    (by rwa [h.domain.interior_eq]) (fun j _ hy => constraintPartial i h j hy)
    (fun j => hc (basisRow j) _ hx)
  have he : constraintLinear i (A x) = partialLinearization D x :=
    funext (p130_l27 (constraintLinearLaws i (h.derivative _ hx).2.2.1))
  rwa [he]

abbrev ConstraintDerivativeField := @p155_l23

theorem p156_l04 (h : DerivativeField E (scalarMap f) A) (hy : y ∈ E)
    (hz : f y = 0) (hn : A y (basisRow i) 0 ≠ 0) :
    ∃ V W H, InverseNeighborhoods E (constraintMap i f) y V W H ∧
      HasTotalDerivative W H (zeroSlice i (dropCoordinate i y)) (recoverCoordinate i (A y)) := by
  have ht := p155_l23 i h
  obtain ⟨hb,he⟩ := p155_l65 i (h.derivative _ hy).2.2.1 hn
  obtain ⟨V,W,H,hi,hd⟩ := theorem_6_7_2 h.domain
    ((continuousDerivativeField h.domain).mpr ⟨_,ht⟩) hy (ht.derivative _ hy) hb
  rw [p155_l24 i hz,he] at hd
  exact ⟨V,W,H,hi,hd⟩

abbrev LocalConstraintInverse := @p156_l04

end

end Tao.Analysis2.Chapter06
