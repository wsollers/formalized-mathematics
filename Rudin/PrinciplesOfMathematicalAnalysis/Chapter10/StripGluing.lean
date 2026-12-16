import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripEstimate
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

local notation "P" => (Fin 2 → ℝ)
local notation "r" => (fun i : ℕ => (1/2 : ℝ)^i)

theorem helper_strip_windows :
    ∃ O : ℕ → Set P, (∀ i, IsOpen (O i) ∧ (O i).Nonempty ∧ O i ⊆ Icc (-1) 1) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) := by
  have a : StrictAnti r := pow_right_strictAnti₀ (by norm_num) (by norm_num)
  let O := fun i : ℕ => {x : P | x 0 ∈ Ioo (r (i+1)) (r i)} ∩
    {x : P | x 1 ∈ Ioo (-1:ℝ) 1}
  refine ⟨O,fun i => ⟨(isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1)),?_,?_⟩,?_⟩
  · obtain ⟨z,h,k⟩ := exists_between (a (Nat.lt_succ_self i))
    exact ⟨![z,0],⟨h,k⟩,by simp⟩
  · rintro x ⟨⟨l,u⟩,⟨s,t⟩⟩
    have l' : (-1:ℝ) < r (i+1) := lt_trans (by norm_num : (-1:ℝ)<0) (by positivity)
    have u' : r i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor
    · intro j
      fin_cases j
      · exact (l'.trans l).le
      · exact s.le
    · intro j
      fin_cases j
      · exact u.le.trans u'
      · exact t.le
  · intro i j h
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨l,u⟩,_⟩ ⟨⟨v,w⟩,_⟩
    rcases lt_or_gt_of_ne h with hij|hji
    · exact (l.trans w).not_ge (a.antitone hij)
    · exact (v.trans u).not_ge (a.antitone hji)
noncomputable abbrev DisjointOpenWindows := @helper_strip_windows

theorem helper_strip_glue {O : ℕ → Set P} (d : Pairwise fun i j => Disjoint (O i) (O j))
    (f : ℕ → P → ℝ) (h : ∀ i, ContDiff ℝ 1 (f i)) (s : ∀ i, Function.support (f i) ⊆ O i)
    {C : ℝ} (b : ∀ i x, |f i x| ≤ C ∧ ‖fderiv ℝ (f i) x‖ ≤ C) :
    ∃ F : P → ℝ, ContDiff ℝ 1 F ∧ ∀ i, EqOn F (fun x => r i * f i x) (O i) := by
  let g := fun i : ℕ => fun x => r i * f i x
  have w (i) : ContDiff ℝ 1 (g i) := contDiff_const.mul (h i)
  have l : Summable (fun i => r i * C) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right C
  refine ⟨fun x => ∑' i, g i x, ?_, fun i x hx => ?_⟩
  · apply contDiff_tsum (v := fun _ i => r i * C) w (fun _ _ => l)
    intro k i x hk
    have hk' : k ≤ 1 := by exact_mod_cast hk
    have hp : 0 ≤ r i := by positivity
    interval_cases k
    · rw [norm_iteratedFDeriv_zero]
      unfold g
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (b i x).1 hp
    · rw [norm_iteratedFDeriv_one]
      change ‖fderiv ℝ (fun y => r i • f i y) x‖ ≤ _
      rw [fderiv_fun_const_smul ((h i).differentiable one_ne_zero x),
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (b i x).2 hp
  · apply tsum_eq_single i
    intro j hj
    have e : f j x = 0 := by
      by_contra ne
      exact Set.disjoint_left.mp (d hj) (s j ne) hx
    simp [g,e]
noncomputable abbrev GlueGeometricallyDampedData := @helper_strip_glue

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
