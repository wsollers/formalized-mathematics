import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.MixedLevel

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "F" => exercise_9_22_map
local notation "G" => helper_graph

theorem helper_crossing {f : ℝ × ℝ → ℝ} (c : Continuous f)
    (h : ∀ t : ℝ, 0 < t → t < 1/10 →
      f (-2*t,t) < 0 ∧ 0 < f (0,t) ∧ f (2*t,t) < 0) : ¬ G f 0 0 := by
  rintro ⟨g,_,_,H⟩
  obtain ⟨ε,he,m⟩ := Metric.mem_nhds_iff.mp H
  obtain ⟨t,p,q⟩ := exists_between (lt_min (half_pos he) (by norm_num : (0:ℝ) < 1/10))
  obtain ⟨l,u⟩ := lt_min_iff.mp q
  obtain ⟨a,b,d⟩ := h t p u
  have C : Continuous (fun r : ℝ => f (r,t)) := by fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (by linarith : -2*t ≤ 0) C.continuousOn
    (show (0:ℝ) ∈ Icc (f (-2*t,t)) (f (0,t)) from ⟨a.le,b.le⟩)
  obtain ⟨s,hs,k⟩ := intermediate_value_Icc' (by positivity : 0 ≤ 2*t) C.continuousOn
    (show (0:ℝ) ∈ Icc (f (2*t,t)) (f (0,t)) from ⟨d.le,b.le⟩)
  have M (z : ℝ) (hz : -2*t ≤ z) (hz' : z ≤ 2*t) (Z : f (z,t) = 0) : z = g t := by
    have j : (z,t) ∈ Metric.ball ((0,0):ℝ × ℝ) ε := by
      simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
      constructor <;> constructor <;> linarith
    exact (m j).mp Z
  have E := M r hr.1 (by linarith [hr.2]) e
  have L := M s (by linarith [hs.1]) hs.2 k
  have z : r = 0 := by linarith [hr.2,hs.1]
  rw [z] at e
  exact b.ne e.symm
noncomputable abbrev CrossingByIntermediateValues := @helper_crossing

theorem exercise_9_22_cross :
    ¬ G F 0 0 ∧ ¬ G (fun p => F (p.2,p.1)) 0 0 := by
  constructor
  · apply helper_crossing (by unfold exercise_9_22_map; fun_prop)
    intro t p q
    simp only [exercise_9_22_map]
    have h := mul_lt_mul_of_pos_right q (sq_pos_of_ne_zero p.ne')
    have k := mul_pos p (sq_pos_of_ne_zero p.ne')
    constructor <;> try constructor
    all_goals nlinarith
  intro H
  apply helper_crossing (f := fun z => -F (z.2,z.1)) (by unfold exercise_9_22_map; fun_prop)
  · intro t p q
    simp only [exercise_9_22_map]
    have h := mul_lt_mul_of_pos_right q (sq_pos_of_ne_zero p.ne')
    have k := mul_pos p (sq_pos_of_ne_zero p.ne')
    constructor <;> try constructor
    all_goals nlinarith
  simpa [helper_graph] using H
noncomputable abbrev MixedCrossing := @exercise_9_22_cross

theorem exercise_9_22_graph {x y : ℝ} (h : F (x,y) = 0) :
    (G F x y ↔ x^2+y^2 ≠ x) ∧ (G (fun p => F (p.2,p.1)) y x ↔ y ≠ 0) := by
  obtain ⟨l,u,k⟩ := (exercise_9_22_zero x y).mp h
  have c : 2*x+1 ≠ 0 := by linarith
  have C : ContDiff ℝ 1 F := by unfold exercise_9_22_map; fun_prop
  constructor
  · constructor
    · intro g d
      have H : x*(3-4*x^2) = 0 := by
        simp only [exercise_9_22_map] at h
        linear_combination h - (6*x+3)*d
      have a : 6*x-3 ≠ 0 := by
        intro e
        rw [show x = 1/2 by linarith] at H
        norm_num at H
      have b : y ≠ 0 := by
        rintro rfl
        have q : x = 0 ∨ x = 1 := by
          simpa [sub_eq_zero] using (show x*(x-1) = 0 by linarith)
        rcases q with rfl|rfl
        · exact exercise_9_22_cross.1 g
        norm_num [exercise_9_22_map] at h
      apply helper_fold (f := F) (x := x) (y := y)
        (fun z => 2*z.1+4*x-3) (fun z => (6*z.1+3)*(z.2+y))
        (by fun_prop) (by fun_prop) _ _ _ g
      · change 2*x+4*x-3 ≠ 0
        intro e
        exact a (by linarith)
      · exact mul_ne_zero (by change 6*x+3 ≠ 0; linarith)
          (by change y+y ≠ 0; rw [← two_mul]; exact mul_ne_zero (by norm_num) b)
      intro u v
      simp only [exercise_9_22_map] at h ⊢
      linear_combination h + 6*(u-x)*d
    intro d
    exact helper_regular_graph C h (exercise_9_22_dx x y) (mul_ne_zero (by norm_num) (sub_ne_zero.mpr d))
  constructor
  · intro g e
    subst y
    have p : x ≠ 0 := by rintro rfl; exact exercise_9_22_cross.2 g
    have a : x = 3/2 := by
      simp only [exercise_9_22_map] at h
      have E : x^2*(2*x-3) = 0 := by linarith
      linarith [(mul_eq_zero.mp E).resolve_left (pow_ne_zero _ p)]
    subst x
    apply helper_fold (f := fun z => F (z.2,z.1)) (x := 0) (y := 3/2)
      (fun z => 6*z.2+3) (fun z => 2*z.2^2)
      (by fun_prop) (by fun_prop) (by norm_num) (by norm_num) _ g
    intro u v
    simp only [exercise_9_22_map]
    ring
  intro e
  exact helper_regular_graph (f := fun z => F (z.2,z.1)) (by fun_prop)
    h (exercise_9_22_dy x y) (mul_ne_zero (mul_ne_zero (by norm_num) e) c)
noncomputable abbrev MixedGraphCriterion := @exercise_9_22_graph

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
