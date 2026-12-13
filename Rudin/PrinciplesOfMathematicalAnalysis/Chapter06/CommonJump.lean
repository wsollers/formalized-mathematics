import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.FiniteExceptions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem common_jump :
    ∃ f : ℝ → ℝ, MonotoneOn f (Icc (-1) 1) ∧ BoundedOnInterval f (-1) 1 ∧
      ¬ContinuousWithinAt f (Icc (-1) 1) 0 ∧ ¬RSIntegrable f f (-1) 1 ∧
      ∀ n : ℕ, ∀ t, (f t)^(2*n) = 1 := by
  let f := fun t : ℝ => if t ≤ 0 then (-1:ℝ) else 1
  have M : MonotoneOn f (Icc (-1) 1) := by
    intro x _ y _ h
    unfold f
    split <;> split <;> linarith
  have B : BoundedOnInterval f (-1) 1 :=
    ⟨1,fun t _ => by unfold f; split <;> norm_num⟩
  refine ⟨f,M,B,?_,?_,fun n t => ?_⟩
  · intro C
    obtain ⟨δ,hδ,D⟩ := Metric.continuousWithinAt_iff.mp C 1 zero_lt_one
    let t := min 1 (δ/2)
    have hp : 0 < t := lt_min zero_lt_one (by positivity)
    have H := D (show t ∈ Icc (-1) 1 from ⟨by linarith,min_le_left _ _⟩)
      (by rw [Real.dist_eq,sub_zero,abs_of_pos hp]; exact (min_le_right _ _).trans_lt (by linarith))
    norm_num [f,hp.not_ge,Real.dist_eq] at H
  · intro H
    obtain ⟨P,K⟩ := helper_gap_small H zero_lt_one
    have A : CellSum P (fun x y => 1*(f y-f x)) (-1) 1 ≤ Gap f f (-1) 1 P := by
      unfold Gap helper_gap_size
      rw [helper_gap]
      apply helper_compare P (by norm_num)
      intro x y hx l hy
      by_cases e : f x = f y
      · simp [e]
      have T : f y-f x = 2 := by
        have J := M (show x ∈ Icc (-1) 1 from ⟨hx,l.trans hy⟩) ⟨hx.trans l,hy⟩ l
        by_cases X : x ≤ 0
        · by_cases Y : y ≤ 0
          · simp [f,X,Y] at e
          norm_num [f,X,Y]
        have Y : ¬y ≤ 0 := fun Y => X (l.trans Y)
        simp [f,X,Y] at e
      have L := (helper_extrema B hx hy (left_mem_Icc.mpr l)).1
      have U := (helper_extrema B hx hy (right_mem_Icc.mpr l)).2
      rw [T]
      linarith
    rw [helper_telescoping] at A
    have J := A.trans_lt K
    norm_num [f] at J
  rw [pow_mul]
  unfold f
  split <;> norm_num
noncomputable abbrev CommonJumpCanObstructIntegrability := @common_jump


theorem even_powers :
    ∃ f α : ℝ → ℝ, MonotoneOn α (Icc (-1) 1) ∧ BoundedOnInterval f (-1) 1 ∧
      ¬RSIntegrable f α (-1) 1 ∧ ∀ n : ℕ, RSIntegrable (fun t => (f t)^(2*n)) α (-1) 1 := by
  obtain ⟨f,M,B,_,N,E⟩ := common_jump
  refine ⟨f,f,M,B,N,fun n => ?_⟩
  rw [show (fun t => (f t)^(2*n)) = fun _ => 1 from funext (E n)]
  exact theorem_6_8 (by norm_num) M continuousOn_const
noncomputable abbrev EvenPowersDoNotDetectIntegrability := @even_powers

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
