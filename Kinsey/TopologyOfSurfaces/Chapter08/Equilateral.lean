import Kinsey.TopologyOfSurfaces.Chapter08.Mesh
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def width (x y z : E) := SimplexDiameter ({x,y,z} : Set E)
def small (x y z : E) :=
  width x ((1/2 : ℝ) • (x+y)) ((1/3 : ℝ) • (x+y+z))
def sixWidths (x y z : E) :=
  max (max (small x y z) (small y x z))
    (max (max (small x z y) (small z x y)) (max (small y z x) (small z y x)))

lemma diameter3 (x y z : E) : width x y z =
    max (dist x y) (max (dist x z) (dist y z)) := by
  unfold width SimplexDiameter definition_8_9_a
  rw [convexHull_diam]
  have bd : Bornology.IsBounded ({x,y,z} : Set E) := (by simp : ({x,y,z} : Set E).Finite).isBounded
  refine le_antisymm (Metric.diam_le_of_forall_dist_le
    (le_max_of_le_left dist_nonneg) ?_) ?_
  · intro a ha b hb
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      simp [le_max_iff,dist_comm,dist_nonneg]
  · simp only [max_le_iff]
    exact ⟨Metric.dist_le_diam_of_mem bd (by simp) (by simp),
      Metric.dist_le_diam_of_mem bd (by simp) (by simp),
      Metric.dist_le_diam_of_mem bd (by simp) (by simp)⟩

lemma median (x y z : E) {r : ℝ} (a : dist x y = r) (b : dist x z = r)
    (c : dist y z = r) : ‖(x-y)+(x-z)‖ = √3 * r := by
  have e := parallelogram_law_with_norm ℝ (x-y) (x-z)
  rw [show x-y-(x-z) = z-y by abel,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm z y,a,b,c] at e
  have h : 0 ≤ r := a ▸ (dist_nonneg : 0 ≤ dist x y)
  have h' : 0 ≤ √3 * r := by positivity
  have q : ‖(x-y)+(x-z)‖ ^ 2 = (√3 * r)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  nlinarith [norm_nonneg ((x-y)+(x-z))]

lemma flagWidth (x y z : E) {r : ℝ} (a : dist x y = r) (b : dist x z = r)
    (c : dist y z = r) : small x y z = √3 / 3 * r := by
  have h : 0 ≤ r := a ▸ (dist_nonneg : 0 ≤ dist x y)
  have m := median x y z a b c
  have n := median z x y ((dist_comm _ _).trans b) ((dist_comm _ _).trans c) a
  rw [small,diameter3,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show x - (1/2 : ℝ) • (x+y) = (1/2 : ℝ) • (x-y) by module,
    show x - (1/3 : ℝ) • (x+y+z) = (1/3 : ℝ) • ((x-y)+(x-z)) by module,
    show (1/2 : ℝ) • (x+y) - (1/3 : ℝ) • (x+y+z) =
      (-1/6 : ℝ) • ((z-x)+(z-y)) by module,
    norm_smul,norm_smul,norm_smul,m,n,← dist_eq_norm,a]
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ht' : (3 : ℝ)/2 ≤ √3 := by nlinarith [Real.sqrt_nonneg 3]
  have pos := mul_nonneg (Real.sqrt_nonneg 3) h
  have cmp := mul_le_mul_of_nonneg_right ht' h
  norm_num [Real.norm_eq_abs]
  apply le_antisymm
  · exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · exact le_max_of_le_right (le_max_of_le_left (by linarith))

theorem exercise_8_7_corrected (x y z : E) {r : ℝ} (a : dist x y = r) (b : dist x z = r)
    (c : dist y z = r) :
    -- factor changed because of Errata Kinsey-021
    width x y z = r ∧ sixWidths x y z = √3 / 3 * width x y z := by
  have e : width x y z = r := by simp [diameter3,a,b,c]
  have a' := (dist_comm y x).trans a
  have b' := (dist_comm z x).trans b
  have c' := (dist_comm z y).trans c
  exact ⟨e,by simp [sixWidths,e,flagWidth _ _ _ a b c,flagWidth _ _ _ a' c b,
    flagWidth _ _ _ b a c',flagWidth _ _ _ b' c' a,flagWidth _ _ _ c a' b',
    flagWidth _ _ _ c' b' a']⟩
abbrev ExactEquilateralMesh := @exercise_8_7_corrected

theorem exercise_8_7_counterexample :
    ∃ x y z : ℂ, dist x y = 1 ∧ dist x z = 1 ∧ dist y z = 1 ∧
      sixWidths x y z < 2/3 * width x y z := by
  let z : ℂ := ⟨1/2,√3/2⟩
  have a : dist (0 : ℂ) 1 = 1 := by simp
  have h (w : ℂ) (e : w.re * w.re + w.im * w.im = 1) : ‖w‖ = 1 := by
    have q : ‖w‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,e]
    nlinarith [norm_nonneg w]
  have t := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b : dist (0 : ℂ) z = 1 := by
    rw [dist_zero_left]; apply h; dsimp [z]; nlinarith
  have c : dist (1 : ℂ) z = 1 := by
    rw [dist_eq_norm]; apply h; simp [z]; nlinarith
  obtain ⟨e,g⟩ := exercise_8_7_corrected 0 1 z a b c
  exact ⟨0,1,z,a,b,c,by rw [g,e]; nlinarith⟩
abbrev UnitTriangleStrictContraction := exercise_8_7_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter08
