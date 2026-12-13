import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Curves
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Transport

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem exercise_6_19 {E : Type*} [NormedAddCommGroup E] {γ : ℝ → E}
    {φ : ℝ → ℝ} {d : ℝ} (H : ParametrizedCurve γ a b) (l : c ≤ d)
    (C : ContinuousOn φ (Icc c d)) (B : BijOn φ (Icc c d) (Icc a b)) (e : φ c = a) :
    ParametrizedCurve (γ ∘ φ) c d ∧
    (SimpleArc (γ ∘ φ) c d ↔ SimpleArc γ a b) ∧
    (ClosedCurve (γ ∘ φ) c d ↔ ClosedCurve γ a b) ∧
    (Rectifiable (γ ∘ φ) c d ↔ Rectifiable γ a b) ∧
    CurveLength (γ ∘ φ) c d = CurveLength γ a b := by
  have D := B.mapsTo (right_mem_Icc.mpr l)
  have M := C.strictMonoOn_of_injOn_Icc l (e.trans_le D.1) B.injOn
  have J : φ d = b := by
    obtain ⟨t,ht,U⟩ := B.surjOn (right_mem_Icc.mpr H.1)
    exact le_antisymm D.2 (U.symm.trans_le (M.monotoneOn ht (right_mem_Icc.mpr l) ht.2))
  have K : ParametrizedCurve (γ ∘ φ) c d := ⟨l,H.2.comp C B.mapsTo⟩
  have T : range (PolygonalLength (γ ∘ φ) c d) = range (PolygonalLength γ a b) := by
    have R := helper_ranges (W := fun x y => ‖γ y-γ x‖)
      (V := fun x y => ‖γ (φ y)-γ (φ x)‖) l M C (fun _ _ _ _ _ => rfl)
    rw [e,J] at R
    exact R
  refine ⟨K,⟨fun Q => ⟨H,?_⟩,fun Q => ⟨K,Q.2.comp B.injOn B.mapsTo⟩⟩,?_,?_,congrArg sSup T⟩
  · intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := B.surjOn hx
    obtain ⟨v,hv,rfl⟩ := B.surjOn hy
    exact congrArg φ (Q.2 hu hv h)
  · simp only [ClosedCurve,definition_6_26_closed,K,H,true_and,Function.comp_apply,e,J]
  simp only [Rectifiable,definition_6_26_rectifiable,K,H,true_and,T]
noncomputable abbrev ContinuousBijectiveReparametrizationPreservesLength := @exercise_6_19

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
