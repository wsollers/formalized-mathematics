import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ExercisesZero
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.CubeRoot
import Mathlib.Topology.Instances.Irrational

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_dense_obstruction (hab : a < b) (h : m < M)
    (D : ∀ x y : ℝ, x < y → ∃ t ∈ Icc x y, f t = m)
    (E : ∀ x y : ℝ, x < y → ∃ t ∈ Icc x y, f t = M) :
    ¬RiemannIntegrable f a b := by
  intro H
  obtain ⟨P,T⟩ := helper_gap_small H (mul_pos (sub_pos.mpr h) (sub_pos.mpr hab))
  apply T.not_ge
  unfold Gap helper_gap_size
  rw [helper_gap]
  simp only [id_eq]
  have A := helper_telescoping P id (M-m) a b
  simp only [id_eq] at A
  rw [← A]
  apply helper_compare P hab.le
  intro x y hx l hy
  rcases l.eq_or_lt with e|l
  · subst y; simp
  obtain ⟨s,hs,rfl⟩ := D x y l
  obtain ⟨t,ht,rfl⟩ := E x y l
  exact mul_le_mul_of_nonneg_right (sub_le_sub (helper_extrema H.2.2.1 hx hy ht).2
    (helper_extrema H.2.2.1 hx hy hs).1) (sub_nonneg.mpr l.le)
noncomputable abbrev DenseDistinctValuesPreventIntegration := @helper_dense_obstruction

theorem exercise_6_4 (hab : a < b) (h : ∀ t, Irrational t → f t = 0)
    (k : ∀ q : ℚ, f q = 1) : ¬RiemannIntegrable f a b := by
  apply helper_dense_obstruction hab zero_lt_one
  · intro x y l
    obtain ⟨t,p,u,v⟩ := exists_irrational_btwn l
    exact ⟨t,⟨u.le,v.le⟩,h t p⟩
  intro x y l
  obtain ⟨q,u,v⟩ := exists_rat_btwn l
  exact ⟨q,⟨u.le,v.le⟩,k q⟩
noncomputable abbrev RationalIndicatorIsNotRiemannIntegrable := @exercise_6_4

theorem exercise_6_5 (hab : a < b) :
    ∃ f : ℝ → ℝ, BoundedOnInterval f a b ∧ RiemannIntegrable (fun t => f t^2) a b ∧
      ¬RiemannIntegrable f a b := by
  classical
  let u := fun t : ℝ => if Irrational t then (-1:ℝ) else 1
  refine ⟨u,⟨1,fun t _ => ?_⟩,?_,helper_dense_obstruction hab (by norm_num : (-1:ℝ) < 1) ?_ ?_⟩
  · unfold u; split <;> norm_num
  · have E : (fun t => u t ^ 2) = fun _ => 1 := by funext t; unfold u; split <;> norm_num
    rw [E]
    exact (helper_constant hab.le (monotone_id.monotoneOn _) 1).1
  · intro x y l
    obtain ⟨t,p,u,v⟩ := exists_irrational_btwn l
    exact ⟨t,⟨u.le,v.le⟩,if_pos p⟩
  intro x y l
  obtain ⟨q,u,v⟩ := exists_rat_btwn l
  exact ⟨q,⟨u.le,v.le⟩,if_neg (Rat.not_irrational q)⟩
noncomputable abbrev SquareIntegrableWithoutRiemannIntegrability := @exercise_6_5

theorem exercise_6_5_cube (H : RiemannIntegrable (fun t => f t^3) a b) :
    RiemannIntegrable f a b := by
  obtain ⟨g,h⟩ := Chapter05.helper_cube_root_exists
  have S : StrictMono (fun t : ℝ => t^3) := Odd.strictMono_pow (by decide)
  have M : Monotone g := fun t u htu => S.le_iff_le.mp (by change g t ^ 3 ≤ g u ^ 3; rwa [h,h])
  have C := M.continuous_of_surjective fun y => ⟨y^3,S.injective (h _)⟩
  have E : g ∘ (fun t => f t^3) = f := funext fun t => S.injective (h _)
  exact E ▸ helper_continuous_transform H C
noncomputable abbrev IntegrableCubeImpliesIntegrability := @exercise_6_5_cube

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
