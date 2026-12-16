import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Projections
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.TriangleWave

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module LinearMap

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

theorem exercise_9_25 (A : X →ₗ[ℝ] Y) (S : LinearMap.range A →ₗ[ℝ] X)
    (h : ∀ y, A.rangeRestrict (S y) = y) :
    let P := S.comp A.rangeRestrict
    P.comp P = P ∧ ker P = ker A ∧ LinearMap.range P = LinearMap.range S := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · ext x
    simp [h]
  · ext x
    constructor
    · intro hx
      change S (A.rangeRestrict x) = 0 at hx
      have e := h (A.rangeRestrict x)
      rw [hx,map_zero] at e
      exact congrArg Subtype.val e.symm
    intro hx
    have e : A.rangeRestrict x = 0 := Subtype.ext hx
    change S (A.rangeRestrict x) = 0
    rw [e,map_zero]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨A.rangeRestrict u,rfl⟩
  rintro ⟨v,rfl⟩
  exact ⟨S v,by simp [h]⟩
noncomputable abbrev SectionProjection := @exercise_9_25

theorem exercise_9_25_dimensions [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] Y) :
    finrank ℝ (ker A) + finrank ℝ (LinearMap.range A) = finrank ℝ X := by
  obtain ⟨S,H⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have h : Function.LeftInverse A.rangeRestrict S := fun y => DFunLike.congr_fun H y
  obtain ⟨_,k,r⟩ := exercise_9_25 A S h
  have q := (S.comp A.rangeRestrict).finrank_range_add_finrank_ker
  rw [k,r,LinearMap.finrank_range_of_inj h.injective,add_comm] at q
  exact q
noncomputable abbrev SectionRankNullity := @exercise_9_25_dimensions

theorem exercise_9_26 :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
      (∀ x y, HasDerivAt (fun t => f (x,t)) 0 y) ∧
      (∀ x y, HasDerivAt (fun t => deriv (fun u => f (t,u)) y) 0 x) ∧
      Continuous (fun p : ℝ × ℝ => deriv (fun t => deriv (fun u => f (t,u)) p.2) p.1) ∧
      ∀ x y, ¬DifferentiableAt ℝ (fun t => f (t,y)) x := by
  obtain ⟨g,c,d⟩ := Chapter07.theorem_7_18
  exact ⟨fun p => g p.1,c.comp continuous_fst,fun x y => hasDerivAt_const y (g x),
    by simp; exact fun x => hasDerivAt_const x 0,by simp; exact continuous_const,fun x _ => d x⟩
noncomputable abbrev MissingFirstPartial := @exercise_9_26

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
