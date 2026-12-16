import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Vertical
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AreaElement

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
local notation "I" => Icc (0:ℝ) 1

theorem exercise_10_29 {n : ℕ} {E : Set (R n)} (o : IsOpen E) (v : Convex ℝ E) (p : Fin n) :
    ∃ g : (R n) → R n, ContDiffOn ℝ 1 g E ∧ MapsTo g E E ∧
      (∀ x ∈ E, ∀ i < p, g x i = x i) ∧
      (∀ x y, (∀ i < p, x i = y i) → g x = g y) ∧
      ∀ f : (R n) → ℝ, ContDiffOn ℝ 1 f E →
        ContDiffOn ℝ 1 (fun x => ∫ t in I, theorem_10_38_integrand p g f x t) E := by
  let P : (R n) →L[ℝ] (R n) :=
    ContinuousLinearMap.pi fun i => if i < p then ContinuousLinearMap.proj i else 0
  have q (x : R n) (i : Fin n) : P x i = if i < p then x i else 0 := by
    unfold P
    by_cases a : i < p <;> simp [a]
  have j (x : R n) : P (P x) = P x := by funext i; by_cases a : i < p <;> simp [q,a]
  obtain ⟨U,g,u,m,c,h,b⟩ := helper_smooth_selection o v P
  have t : MapsTo P E U := by
    intro x hx
    exact (m _).mpr ⟨x - P x,by rw [map_sub,j,sub_self],by simpa using hx⟩
  have l := c.comp P.contDiff.contDiffOn t
  refine ⟨g ∘ P,l,h.comp t,?_,?_,fun f hf =>
    (helper_integral_c1 o _ (helper_integrand_diff o v p hf l (h.comp t))).1⟩
  · intro x hx i a
    simpa [q,a] using congrFun (b _ (t hx)) i
  intro x y a
  apply congrArg g
  funext i
  by_cases r : i < p
  · simp [q,r,a i r]
  simp [q,r]
noncomputable abbrev SmoothSectionExistence := @exercise_10_29

theorem exercise_10_30 (α β : R 3) :
    let N := α ⨯₃ β
    Matrix.det (Matrix.transpose ![α,β,N]) = helper_length N ^ 2 ∧
      N ⬝ᵥ α = 0 ∧ N ⬝ᵥ β = 0 := by
  dsimp only
  rw [Matrix.det_transpose,← triple_product_eq_det,
    ← triple_product_permutation (α ⨯₃ β),helper_length_sq]
  exact ⟨rfl,by rw [dotProduct_comm,dot_self_cross],by rw [dotProduct_comm,dot_cross_self]⟩
noncomputable abbrev NormalDeterminants := @exercise_10_30

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
