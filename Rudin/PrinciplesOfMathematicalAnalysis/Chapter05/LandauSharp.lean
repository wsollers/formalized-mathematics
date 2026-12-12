import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.LandauBound

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem helper_join (h : ∀ t, HasDerivAt f (F t) t) (k : ∀ t, HasDerivAt g (G t) t)
    (e : f 0 = g 0) (d : F 0 = G 0) (x : ℝ) :
    HasDerivAt (fun t => if t < 0 then f t else g t) (if x < 0 then F x else G x) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [if_pos hx]
    exact (h x).congr_of_eventuallyEq ((gt_mem_nhds hx : ∀ᶠ t in 𝓝 x, t < 0).mono
      fun t ht => if_pos ht)
  · subst x
    rw [if_neg (lt_irrefl _),← hasDerivWithinAt_univ,← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · rw [← d]
      apply (h 0).hasDerivWithinAt.congr
      · intro t ht
        rcases (show t ≤ 0 from ht).eq_or_lt with rfl|ht'
        · simp [e]
        exact if_pos ht'
      simp [e]
    exact (k 0).hasDerivWithinAt.congr (fun t ht => if_neg (not_lt.mpr ht)) (by simp)
  rw [if_neg hx.not_gt]
  exact (k x).congr_of_eventuallyEq ((lt_mem_nhds hx : ∀ᶠ t in 𝓝 x, 0 < t).mono
    fun t ht => if_neg ht.not_gt)
noncomputable abbrev JoinMatchingDerivativesAtZero := @helper_join

theorem exercise_5_15_sharp :
    let u := fun t : ℝ => if t < 0 then 2*t^2-1 else (t^2-1)/(t^2+1)
    let v := fun t : ℝ => if t < 0 then 4*t else 4*t/(t^2+1)^2
    let w := fun t : ℝ => if t < 0 then 4 else 4*(1-3*t^2)/(t^2+1)^3
    (∀ t, HasDerivAt u (v t) t) ∧ (∀ t, HasDerivAt v (w t) t) ∧
    IsLUB ((fun t => |u t|) '' Ioi (-1)) 1 ∧
    IsLUB ((fun t => |v t|) '' Ioi (-1)) 4 ∧
    IsLUB ((fun t => |w t|) '' Ioi (-1)) 4 := by
  intro u v w
  have P (t : ℝ) := hasDerivAt_pow 2 t
  have Q (t : ℝ) := (hasDerivAt_id' t).const_mul (4:ℝ)
  refine ⟨helper_join (f := fun t => 2*t^2-1) (F := fun t => 4*t)
    (g := fun t => (t^2-1)/(t^2+1)) (G := fun t => 4*t/(t^2+1)^2) ?_ ?_ (by norm_num) (by norm_num),
    helper_join (f := fun t => 4*t) (F := fun _ => 4)
    (g := fun t => 4*t/(t^2+1)^2) (G := fun t => 4*(1-3*t^2)/(t^2+1)^3)
      ?_ ?_ (by norm_num) (by norm_num),⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro t
    convert! ((P t).const_mul 2).sub_const 1 using 1
    norm_num; ring
  · intro t
    convert! ((P t).sub_const 1).div ((P t).add_const 1) (by positivity) using 1
    norm_num; ring
  · intro t; simpa using Q t
  · intro t
    convert! (Q t).div (((P t).add_const 1).pow 2) (by change (t^2+1)^2 ≠ 0; positivity) using 1
    norm_num
    field_simp
    ring
  · rintro _ ⟨t,ht,rfl⟩
    change -1 < t at ht
    unfold u
    dsimp only
    split
    · rw [abs_le]; constructor <;> nlinarith
    rw [abs_div,abs_of_pos (by positivity : 0 < t^2+1),div_le_iff₀ (by positivity),abs_le]
    constructor <;> nlinarith
  · intro b hb
    have H : |u 0| ≤ b := hb ⟨0,by norm_num,rfl⟩
    norm_num [u] at H
    exact H
  · rintro _ ⟨t,ht,rfl⟩
    change -1 < t at ht
    unfold v
    dsimp only
    split
    · rw [abs_le]; constructor <;> linarith
    rw [abs_div,abs_of_pos (by positivity : 0 < (t^2+1)^2),div_le_iff₀ (by positivity),abs_le]
    constructor <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t+1),sq_nonneg (t^2)]
  · intro b hb
    by_contra! h
    have H : |v 0| ≤ b := hb ⟨0,by norm_num,rfl⟩
    norm_num [v] at H
    have K : |v (-(4+b)/8)| ≤ b := hb ⟨_,show -1 < -(4+b)/8 by linarith,rfl⟩
    rw [show v (-(4+b)/8) = 4*(-(4+b)/8) from if_pos (by linarith),abs_le] at K
    linarith
  · rintro _ ⟨t,ht,rfl⟩
    unfold w
    dsimp only
    split
    · norm_num
    rw [abs_div,abs_of_pos (by positivity : 0 < (t^2+1)^3),div_le_iff₀ (by positivity),abs_le]
    constructor <;> nlinarith [sq_nonneg (t^2),sq_nonneg (t^3)]
  intro b hb
  have H : |w 0| ≤ b := hb ⟨0,by norm_num,rfl⟩
  norm_num [w] at H
  exact H
noncomputable abbrev LandauSharpPiecewiseExample := @exercise_5_15_sharp


theorem exercise_5_16 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v w : ℝ → V} {N : ℝ} (h : ∀ t > 0, HasDerivAt u (v t) t)
    (k : ∀ t > 0, HasDerivAt v (w t) t) (B : ∀ t > 0, ‖w t‖ ≤ N)
    (U : Tendsto u atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
  have hn := (norm_nonneg _).trans (B 1 zero_lt_one)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp U
    (ε^2/(4*(N+1))) (by positivity))
  filter_upwards [eventually_gt_atTop (max a 0)] with x hx
  have P := exercise_5_15_point (a := max a 0) (N := N) (M := ε^2/(4*(N+1)))
    (fun t ht => h t ((le_max_right _ _).trans_lt ht))
    (fun t ht => k t ((le_max_right _ _).trans_lt ht))
    (fun t ht => B t ((le_max_right _ _).trans_lt ht))
    (fun t ht => by simpa using (ha t ((le_max_left _ _).trans ht.le)).le) hx
  have Q : 4*(ε^2/(4*(N+1)))*N < ε^2 := by
    field_simp
    nlinarith
  rw [dist_zero_right]
  nlinarith
noncomputable abbrev VanishingFunctionWithBoundedSecondDerivative := @exercise_5_16

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
