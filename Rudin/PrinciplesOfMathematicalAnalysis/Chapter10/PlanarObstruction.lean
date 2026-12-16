import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Regularity

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))

theorem helper_planar_necessity
    (h : ∀ F : (R 3) → R 3, ContDiff ℝ 1 F → definition_10_42_div F = 0 →
      ∃ G, ContDiff ℝ 2 G ∧ F = definition_10_42_curl G)
    {f : (R 2) → ℝ} (c : ContDiff ℝ 1 f) :
    ∃ u v : (R 2) → ℝ, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
      ∀ x, f x = fderiv ℝ u x (vec 0) + fderiv ℝ v x (vec 1) := by
  let p : (R 3) →L[ℝ] (R 2) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj i.castSucc
  let j : (R 2) →L[ℝ] (R 3) := ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]
  let F : (R 3) → R 3 := fun x => ![0,0,f (p x)]
  have a : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact c.comp p.contDiff
  have b : definition_10_42_div F = 0 := by
    funext x
    have e : p (vec 2) = 0 := by
      ext i
      fin_cases i <;> simp [p, Pi.single_apply]
    simp only [definition_10_42_div, Fin.sum_univ_three, F, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply]
    change _ + _ + fderiv ℝ (f ∘ p) x (vec 2) = _
    rw [fderiv_comp x (c.differentiable one_ne_zero _) (p.differentiable _),
      p.fderiv, ContinuousLinearMap.comp_apply, e]
    simp
  obtain ⟨G,g,q⟩ := h F a b
  let A := fun i : Fin 3 => fun x => G x i
  have r (i) : ContDiff ℝ 2 (A i) := contDiff_pi.mp g i
  refine ⟨A 1 ∘ j, -(A 0 ∘ j), (r 1).comp j.contDiff, ((r 0).comp j.contDiff).neg, ?_⟩
  intro x
  have e : p (j x) = x := by ext i; fin_cases i <;> rfl
  have l : j (vec 0) = vec 0 := by ext i; fin_cases i <;> simp [j, Pi.single_apply]
  have m : j (vec 1) = vec 1 := by ext i; fin_cases i <;> simp [j, Pi.single_apply]
  have t := congrFun (congrFun q (j x)) 2
  change f (p (j x)) = fderiv ℝ (A 1) (j x) (vec 0) - fderiv ℝ (A 0) (j x) (vec 1) at t
  rw [e] at t
  rw [t, fderiv_neg, fderiv_comp x ((r 1).differentiable (by decide) _) (j.differentiable _),
    fderiv_comp x ((r 0).differentiable (by decide) _) (j.differentiable _), j.fderiv]
  simp [l,m,sub_eq_add_neg]
noncomputable abbrev PlanarDivergenceNecessary := @helper_planar_necessity

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
