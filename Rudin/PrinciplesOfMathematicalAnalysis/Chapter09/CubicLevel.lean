import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.LevelGraph
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

def exercise_9_21_map (p : ℝ × ℝ) := 2*p.1^3-3*p.1^2+2*p.2^3+3*p.2^2
noncomputable abbrev SeparateCubics := @exercise_9_21_map
local notation "F" => exercise_9_21_map

theorem exercise_9_21_dx (x y : ℝ) : HasDerivAt (fun t => F (t,y)) (6*x*(x-1)) x := by
  have d := hasDerivAt_id' x
  have h := (((((d.pow 3).const_mul 2).sub ((d.pow 2).const_mul 3)).add_const
    (2*y^3)).add_const (3*y^2))
  convert h using 1 <;> try rfl
  all_goals norm_num <;> ring
noncomputable abbrev SeparateFirstPartial := @exercise_9_21_dx

theorem exercise_9_21_dy (x y : ℝ) : HasDerivAt (fun t => F (x,t)) (6*y*(y+1)) y := by
  have d := hasDerivAt_id' y
  have h := (((d.pow 3).const_mul 2).const_add (2*x^3-3*x^2)).add ((d.pow 2).const_mul 3)
  convert h using 1 <;> try rfl
  all_goals norm_num <;> ring
noncomputable abbrev SeparateSecondPartial := @exercise_9_21_dy

theorem exercise_9_21 (x y : ℝ) :
    (deriv (fun t => F (t,y)) x = 0 ∧ deriv (fun t => F (x,t)) y = 0) ↔
    (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = -1) := by
  rw [(exercise_9_21_dx x y).deriv,(exercise_9_21_dy x y).deriv]
  simp [sub_eq_zero,add_eq_zero_iff_eq_neg]
noncomputable abbrev CubicLevelSet := @exercise_9_21

theorem helper_extreme_partials {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (h : IsLocalExtr f (x,y)) :
    deriv (fun t => f (t,y)) x = 0 ∧ deriv (fun t => f (x,t)) y = 0 := by
  have X := (continuous_id.prodMk (continuous_const (y := y))).tendsto x
  have Y := ((continuous_const (y := x)).prodMk continuous_id).tendsto y
  rcases h with h|h
  · exact ⟨IsLocalMin.deriv_eq_zero (X.eventually h), IsLocalMin.deriv_eq_zero (Y.eventually h)⟩
  exact ⟨IsLocalMax.deriv_eq_zero (X.eventually h), IsLocalMax.deriv_eq_zero (Y.eventually h)⟩
noncomputable abbrev ExtremeCoordinateDerivatives := @helper_extreme_partials

theorem exercise_9_21_zero (x y : ℝ) :
    F (x,y) = 0 ↔ x+y = 0 ∨ (x-y-1)^2+(x+y)^2/3 = 1 := by
  rw [← sub_eq_zero (a := (x-y-1)^2+(x+y)^2/3) (b := 1), ← mul_eq_zero]
  unfold exercise_9_21_map
  constructor <;> intro h <;> dsimp at * <;> linarith
noncomputable abbrev LineAndEllipse := @exercise_9_21_zero

theorem exercise_9_21_min : IsLocalMin F (1,0) := by
  have h : IsOpen {p : ℝ × ℝ | 0 < 2*p.1+1 ∧ 0 < 2*p.2+3} :=
    (isOpen_lt (continuous_const (y := (0:ℝ))) (show Continuous (fun p : ℝ × ℝ => 2*p.1+1) by fun_prop)).inter
      (isOpen_lt continuous_const (show Continuous (fun p : ℝ × ℝ => 2*p.2+3) by fun_prop))
  filter_upwards [h.mem_nhds (show (1,0) ∈ _ by norm_num)] with p hp
  change F (1,0) ≤ F p
  simp only [exercise_9_21_map]
  nlinarith [mul_nonneg (sq_nonneg (p.1-1)) hp.1.le, mul_nonneg (sq_nonneg p.2) hp.2.le]
noncomputable abbrev UniqueMinimumWitness := @exercise_9_21_min

theorem exercise_9_21_symm (x y : ℝ) : F (1-x,-1-y) = -F (x,y) := by
  simp only [exercise_9_21_map]
  ring
noncomputable abbrev CubicCentralSymmetry := @exercise_9_21_symm

theorem exercise_9_21_extrema (x y : ℝ) :
    (IsLocalMin F (x,y) ↔ x = 1 ∧ y = 0) ∧
    (IsLocalMax F (x,y) ↔ x = 0 ∧ y = -1) := by
  have L (u v : ℝ) (h : IsLocalMin F (u,v)) : u = 1 ∧ v = 0 := by
    obtain ⟨a,b⟩ := (exercise_9_21 u v).mp (helper_extreme_partials (.inl h))
    constructor
    · rcases a with rfl|e
      · have T : Tendsto (fun t : ℝ => (t,v)) (𝓝[<] 0) (𝓝 (0,v)) :=
          (continuous_id.prodMk continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
        obtain ⟨t,ht,H⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).and
          (T.eventually h)).exists
        change F (0,v) ≤ F (t,v) at H
        simp only [exercise_9_21_map] at H
        nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht.ne) ht]
      exact e
    rcases b with e|rfl
    · exact e
    have T : Tendsto (fun t : ℝ => (u,t)) (𝓝[<] (-1)) (𝓝 (u,-1)) :=
      (continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht,H⟩ := ((show ∀ᶠ t in 𝓝[<] (-1:ℝ), t < -1 from self_mem_nhdsWithin).and
      (T.eventually h)).exists
    change F (u,-1) ≤ F (u,t) at H
    simp only [exercise_9_21_map] at H
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith : t+1 ≠ 0))
      (by linarith : 2*t-1 < 0)]
  have M (u v : ℝ) (h : IsLocalMax F (u,v)) : IsLocalMin F (1-u,-1-v) := by
    have C : Continuous (fun p : ℝ × ℝ => (1-p.1,-1-p.2)) := by fun_prop
    have T : Tendsto (fun p : ℝ × ℝ => (1-p.1,-1-p.2)) (𝓝 (1-u,-1-v)) (𝓝 (u,v)) := by
      simpa using C.tendsto (1-u,-1-v)
    filter_upwards [T.eventually h] with p hp
    change F (1-p.1,-1-p.2) ≤ F (u,v) at hp
    change F (1-u,-1-v) ≤ F p
    rw [exercise_9_21_symm] at hp ⊢
    linarith
  refine ⟨⟨L x y, by rintro ⟨rfl,rfl⟩; exact exercise_9_21_min⟩,?_,?_⟩
  · intro h
    obtain ⟨p,q⟩ := L _ _ (M _ _ h)
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩
  have C : Continuous (fun p : ℝ × ℝ => (1-p.1,-1-p.2)) := by fun_prop
  have T : Tendsto (fun p : ℝ × ℝ => (1-p.1,-1-p.2)) (𝓝 (0,-1)) (𝓝 (1,0)) := by
    simpa using C.tendsto (0,-1)
  filter_upwards [T.eventually exercise_9_21_min] with p hp
  change F (1,0) ≤ F (1-p.1,-1-p.2) at hp
  change F p ≤ F (0,-1)
  rw [exercise_9_21_symm] at hp
  have H := exercise_9_21_symm 0 (-1)
  norm_num at H
  linarith
noncomputable abbrev SeparateCubicExtrema := @exercise_9_21_extrema

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
