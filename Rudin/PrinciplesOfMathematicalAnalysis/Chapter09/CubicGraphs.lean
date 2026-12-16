import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.CubicLevel
import Mathlib.Analysis.Real.Sqrt

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "F" => exercise_9_21_map
local notation "G" => helper_graph

theorem exercise_9_21_cross {x y : ℝ} (h : x=0 ∧ y=0 ∨ x=1 ∧ y= -1) :
    ¬ G F x y ∧ ¬ G (fun p => F (p.2,p.1)) y x := by
  let D := fun t : ℝ => 1+(x-y-1)*Real.sqrt (1-t^2/3)
  let X := fun t : ℝ => (t+D t)/2
  let Y := fun t : ℝ => (t-D t)/2
  have c : Continuous X := by unfold X D; fun_prop
  have d : Continuous Y := by unfold Y D; fun_prop
  have E : X 0 = x ∧ Y 0 = y ∧ -y = x ∧ -x = y ∧ (x-y-1)^2 = 1 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [X,Y,D]
  have A : Tendsto X (𝓝[≠] 0) (𝓝 x) := E.1 ▸ (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have B : Tendsto Y (𝓝[≠] 0) (𝓝 y) := E.2.1 ▸ (d.tendsto 0).mono_left nhdsWithin_le_nhds
  have U : Tendsto (fun t => -Y t) (𝓝[≠] 0) (𝓝 x) := by
    have H := B.neg
    rwa [E.2.2.1] at H
  have V : Tendsto (fun t => -X t) (𝓝[≠] 0) (𝓝 y) := by
    have H := A.neg
    rwa [E.2.2.2.1] at H
  have H : ∀ᶠ t in 𝓝[≠] (0:ℝ), F (X t,Y t) = 0 ∧ X t + Y t ≠ 0 := by
    have L : Continuous (fun t : ℝ => t^2/3) := by fun_prop
    filter_upwards [self_mem_nhdsWithin, ((L.tendsto 0).eventually
      (gt_mem_nhds (show (0:ℝ)^2/3 < 1 by norm_num))).filter_mono nhdsWithin_le_nhds] with t ht ht'
    have e : X t + Y t = t := by unfold X Y; ring
    rw [exercise_9_21_zero,e]
    refine ⟨.inr ?_,ht⟩
    rw [show X t-Y t-1 = (x-y-1)*Real.sqrt (1-t^2/3) by unfold X Y D; ring,
      mul_pow,E.2.2.2.2,Real.sq_sqrt (sub_nonneg.mpr ht'.le)]
    ring
  constructor
  · rintro ⟨g,_,_,K⟩
    obtain ⟨t,⟨q,r⟩,l,m⟩ := (H.and (((A.prodMk_nhds B).eventually K).and
      ((U.prodMk_nhds B).eventually K))).exists
    have e : X t = -Y t := (l.mp q).trans (m.mp ((exercise_9_21_zero _ _).mpr (.inl (neg_add_cancel _)))).symm
    exact r (by rw [e,neg_add_cancel])
  rintro ⟨g,_,_,K⟩
  obtain ⟨t,⟨q,r⟩,l,m⟩ := (H.and (((B.prodMk_nhds A).eventually K).and
    ((V.prodMk_nhds A).eventually K))).exists
  have e : Y t = -X t := (l.mp q).trans (m.mp ((exercise_9_21_zero _ _).mpr (.inl (add_neg_cancel _)))).symm
  exact r (by rw [e,add_neg_cancel])
noncomputable abbrev EllipseCrossing := @exercise_9_21_cross

theorem exercise_9_21_graph {x y : ℝ} (h : F (x,y) = 0) :
    (G F x y ↔ x ≠ 0 ∧ x ≠ 1) ∧
    (G (fun p => F (p.2,p.1)) y x ↔ y ≠ 0 ∧ y ≠ -1) := by
  by_cases C : x=0 ∧ y=0 ∨ x=1 ∧ y= -1
  · obtain ⟨u,v⟩ := exercise_9_21_cross C
    rcases C with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [u,v]
  have S : x = 0 ∨ x = 1 → y ≠ 0 ∧ y ≠ -1 := by
    simp only [exercise_9_21_map] at h
    rintro (rfl|rfl) <;> constructor <;> rintro rfl <;> norm_num at *
  have T : y = 0 ∨ y = -1 → x ≠ 0 ∧ x ≠ 1 := by
    simp only [exercise_9_21_map] at h
    rintro (rfl|rfl) <;> constructor <;> rintro rfl <;> norm_num at *
  constructor
  · constructor
    · intro g
      by_contra! e
      have X : x = 0 ∨ x = 1 := or_iff_not_imp_left.mpr e
      obtain ⟨p,q⟩ := S X
      apply helper_fold (f := F) (x := x) (y := y)
        (fun z => 2*z.1+4*x-3) (fun z => 2*(z.2^2+z.2*y+y^2)+3*(z.2+y))
        (by fun_prop) (by fun_prop) _ _ _ g
      · rcases X with rfl|rfl <;> norm_num
      · change 2*(y^2+y*y+y^2)+3*(y+y) ≠ 0
        convert mul_ne_zero (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) p) (show y+1 ≠ 0 by exact fun a => q (by linarith)) using 1
        ring
      intro u v
      simp only [exercise_9_21_map] at h ⊢
      rcases X with rfl|rfl <;> linarith
    rintro ⟨p,q⟩
    exact helper_regular_graph (by unfold exercise_9_21_map; fun_prop) h (exercise_9_21_dx x y)
      (by simp [p,sub_ne_zero.mpr q])
  constructor
  · intro g
    by_contra! e
    have Y : y = 0 ∨ y = -1 := or_iff_not_imp_left.mpr e
    obtain ⟨p,q⟩ := T Y
    apply helper_fold (f := fun z => F (z.2,z.1)) (x := y) (y := x)
      (fun z => 2*z.1+4*y+3) (fun z => 2*(z.2^2+z.2*x+x^2)-3*(z.2+x))
      (by fun_prop) (by fun_prop) _ _ _ g
    · rcases Y with rfl|rfl <;> norm_num
    · change 2*(x^2+x*x+x^2)-3*(x+x) ≠ 0
      convert mul_ne_zero (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) p) (sub_ne_zero.mpr q) using 1
      ring
    intro u v
    simp only [exercise_9_21_map] at h ⊢
    rcases Y with rfl|rfl <;> linarith
  rintro ⟨p,q⟩
  exact helper_regular_graph (f := fun z => F (z.2,z.1)) (by unfold exercise_9_21_map; fun_prop)
    h (exercise_9_21_dy x y) (by simp [p,add_eq_zero_iff_eq_neg,q])
noncomputable abbrev SeparateGraphCriterion := @exercise_9_21_graph

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
