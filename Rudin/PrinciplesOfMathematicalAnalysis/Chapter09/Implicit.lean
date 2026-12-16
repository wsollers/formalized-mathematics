import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Blocks

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set (X × Y)} {a : X} {b : Y} {f : X × Y → X}
  {A : X ≃L[ℝ] X} {B : Y →L[ℝ] X}

theorem theorem_9_28 [CompleteSpace X] [CompleteSpace Y] (hs : IsOpen s)
    (ha : (a,b) ∈ s) (C : ContDiffOn ℝ 1 f s) (z : f (a,b) = 0)
    (D : HasFDerivAt f ((A : X →L[ℝ] X).coprod B) (a,b)) :
    ∃ (U : Set (X × Y)) (W : Set Y) (g : Y → X), IsOpen U ∧ (a,b) ∈ U ∧ U ⊆ s ∧
      IsOpen W ∧ b ∈ W ∧ ContDiffOn ℝ 1 g W ∧ g b = a ∧
      (∀ y ∈ W, ∀ x, ((x,y) ∈ U ∧ f (x,y) = 0) ↔ x = g y) ∧
      HasFDerivAt g (-(A.symm : X →L[ℝ] X).comp B) b := by
  let F := fun t : X × Y => (f t,t.2)
  have H : ContDiffOn ℝ 1 F s := C.prodMk contDiffOn_snd
  obtain ⟨U,V,G,o,u,sub,p,v,_,m,l,r,J,d,_⟩ := theorem_9_24 hs ha H (theorem_9_28_block D)
  have e : F (a,b) = (0,b) := Prod.ext z rfl
  rw [e] at d v
  let i : Y →L[ℝ] X × Y := .inr ℝ X Y
  let W := i ⁻¹' V
  let g := fun y => (G (i y)).1
  have t : G (i b) = (a,b) := (congrArg G e.symm).trans (l u)
  refine ⟨U,W,g,o,u,sub,p.preimage i.continuous,v,
    (J.comp i.contDiff.contDiffOn (show MapsTo i W V from fun _ h => h)).fst,
    congrArg Prod.fst t, ?_, ?_⟩
  · intro y hy x
    have q : F (G (i y)) = (0,y) := r hy
    have E : G (i y) = (g y,y) := Prod.ext rfl (show (G (i y)).2 = y from (congrArg Prod.snd q : (F (G (i y))).2 = ((0:X),y).2))
    constructor
    · rintro ⟨hx, hz⟩
      have M : F (x,y) = i y := Prod.ext hz rfl
      exact congrArg Prod.fst ((l hx).symm.trans (congrArg G M))
    · rintro rfl
      exact ⟨E ▸ m hy, by rw [← E]; exact congrArg Prod.fst q⟩
  · have L := (d.comp (f := i) b i.hasFDerivAt).fst
    have Q : (ContinuousLinearMap.fst ℝ X Y).comp
        (((helper_augmented A B).symm : X × Y →L[ℝ] X × Y).comp i) =
        -(A.symm : X →L[ℝ] X).comp B := by
      ext w
      exact congrArg Prod.fst (theorem_9_28_derivative A B w).1
    rw [Q] at L
    exact L
noncomputable abbrev ImplicitSolution := @theorem_9_28

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
