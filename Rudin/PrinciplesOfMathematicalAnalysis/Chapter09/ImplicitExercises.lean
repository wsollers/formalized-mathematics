import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Implicit

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

def exercise_9_19_system (x y z u : ℝ) :=
  3*x+y-z+u^2 = 0 ∧ x-y+2*z+u = 0 ∧ 2*x+2*y-3*z+2*u = 0
noncomputable abbrev ThreeEquationSystem := @exercise_9_19_system
local notation "S" => exercise_9_19_system

theorem exercise_9_19 (x y z u : ℝ) :
    S x y z u ↔ (u = 0 ∨ u = 3) ∧ x = -(z+u^2+u)/4 ∧ y = (7*z+3*u-u^2)/4 := by
  unfold exercise_9_19_system
  constructor
  · rintro ⟨h,k,l⟩
    have q : u*(u-3) = 0 := by linear_combination h-k-l
    exact ⟨by simpa [sub_eq_zero] using q, by linarith,by linarith⟩
  rintro ⟨(rfl|rfl), rfl, rfl⟩ <;> constructor <;> try constructor
  all_goals ring
noncomputable abbrev ImplicitSystem := @exercise_9_19

theorem exercise_9_19_parameters (x y z u : ℝ) (h : u = 0 ∨ u = 3) :
    (S x y z u ↔ z = -4*x-u^2-u ∧ y = (7*z+3*u-u^2)/4) ∧
    (S x y z u ↔ z = (4*y-3*u+u^2)/7 ∧ x = -(z+u^2+u)/4) := by
  rw [exercise_9_19, and_iff_right h]
  constructor <;> constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
noncomputable abbrev AffineParameters := @exercise_9_19_parameters

theorem exercise_9_19_isolated {x y z u : ℝ} (h : S x y z u) :
    ∀ v : ℝ, |v-u| < 1 → ∀ X Y Z, S X Y Z v → v = u := by
  intro v d X Y Z k
  rw [abs_lt] at d
  rcases ((exercise_9_19 _ _ _ _).mp h).1 with rfl|rfl <;>
    rcases ((exercise_9_19 _ _ _ _).mp k).1 with rfl|rfl <;> linarith
noncomputable abbrev SeparatedBranches := @exercise_9_19_isolated

theorem exercise_9_19_no_parameter {x y z u : ℝ} (h : S x y z u) :
    ¬ ∀ᶠ v in 𝓝 u, ∃ X Y Z, S X Y Z v := by
  intro H
  obtain ⟨v,hv,d,X,Y,Z,k⟩ := ((show ∀ᶠ v in 𝓝[≠] u, v ≠ u from self_mem_nhdsWithin).and
    (((show ∀ᶠ v in 𝓝 u, v ∈ Metric.ball u 1 from Metric.ball_mem_nhds _ one_pos).and H).filter_mono
      nhdsWithin_le_nhds)).exists
  exact hv (exercise_9_19_isolated h v (by simpa [Metric.mem_ball,Real.dist_eq] using d) X Y Z k)
noncomputable abbrev FourthParameterImpossible := @exercise_9_19_no_parameter

theorem exercise_9_20 {s : Set (ℝ × ℝ)} {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (hs : IsOpen s) (ha : (a,b) ∈ s) (C : ContDiffOn ℝ 1 f s) (z : f (a,b) = 0)
    (A : ℝ ≃L[ℝ] ℝ) (B : ℝ →L[ℝ] ℝ)
    (D : HasFDerivAt f ((A : ℝ →L[ℝ] ℝ).coprod B) (a,b)) :
    ∃ (U : Set (ℝ × ℝ)) (W : Set ℝ) (g : ℝ → ℝ), IsOpen U ∧ (a,b) ∈ U ∧ U ⊆ s ∧
      IsOpen W ∧ b ∈ W ∧ ContDiffOn ℝ 1 g W ∧ g b = a ∧
      {p ∈ U | p.2 ∈ W ∧ f p = 0} = (fun y => (g y,y)) '' W ∧
      (fun p => (f p,p.2)) '' ((fun y => (g y,y)) '' W) = (fun y => (0,y)) '' W ∧
      HasDerivAt g (-(A.symm (B 1))) b := by
  obtain ⟨U,W,g,o,u,h,p,v,c,e,H,d⟩ := theorem_9_28 hs ha C z D
  refine ⟨U,W,g,o,u,h,p,v,c,e,?_,?_,by simpa using d.hasDerivAt⟩
  · ext ⟨x,y⟩
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨y,h₂,Prod.ext ((H y h₂ x).mp ⟨h₁,h₃⟩).symm rfl⟩
    rintro ⟨t,ht,k⟩
    rw [← k]
    exact ⟨((H t ht _).mpr rfl).1,ht,((H t ht _).mpr rfl).2⟩
  rw [image_image]
  exact image_congr (fun y hy => Prod.ext ((H y hy _).mpr rfl).2 rfl)
noncomputable abbrev ImplicitGraph := @exercise_9_20

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
