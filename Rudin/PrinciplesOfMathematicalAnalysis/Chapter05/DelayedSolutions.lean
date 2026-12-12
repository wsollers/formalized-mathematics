import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.InitialValues
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.LandauSharp
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Real

noncomputable def exercise_5_27_delay (r t : ℝ) := if t < r then 0 else (t-r)^2/4
noncomputable abbrev DelayedQuadratic := @exercise_5_27_delay

theorem exercise_5_27_family {r : ℝ} (hr : 0 ≤ r) :
    exercise_5_27_delay r 0 = 0 ∧
    ∀ t, HasDerivAt (exercise_5_27_delay r) (√(exercise_5_27_delay r t)) t := by
  constructor
  · rcases hr.eq_or_lt with e|h
    · subst r; simp [exercise_5_27_delay]
    simp [exercise_5_27_delay,h]
  intro t
  have H := helper_join (f := fun _ => 0) (F := fun _ => 0)
    (g := fun u => u^2/4) (G := fun u => u/2) (fun u => hasDerivAt_const u 0)
    (fun u => by convert! (hasDerivAt_pow 2 u).div_const 4 using 1; norm_num; ring)
    (by norm_num) (by norm_num) (t-r)
  convert! H.comp t ((hasDerivAt_id' t).sub_const r) using 1
  · funext y; simp [Function.comp_def,exercise_5_27_delay,sub_neg]
  simp only [exercise_5_27_delay,sub_neg,mul_one]
  split
  · simp
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by linarith),show √(4:ℝ) = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
noncomputable abbrev EveryDelaySolvesSquareRootEquation := @exercise_5_27_family

theorem exercise_5_27_all (hb : 0 ≤ b) (h0 : f 0 = 0)
    (D : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (√(f t)) (Icc 0 b) t) :
    ∃ r ∈ Icc 0 b, EqOn f (exercise_5_27_delay r) (Icc 0 b) := by
  have C : ContinuousOn f (Icc 0 b) := fun t ht => (D t ht).continuousWithinAt
  have H (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt f (√(f t)) t :=
    (D t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have M : MonotoneOn f (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) C (fun t ht =>
      (D t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    rw [interior_Icc]
    intro t ht
    rw [(H t ht).deriv]
    exact sqrt_nonneg _
  have K : IsCompact {x : Icc 0 b | f x = 0} :=
    (isClosed_eq (continuousOn_iff_continuous_restrict.mp C) continuous_const).isCompact
  obtain ⟨r,hr,L⟩ := K.exists_isMaxOn ⟨⟨0,left_mem_Icc.mpr hb⟩,h0⟩
    (continuous_subtype_val.continuousOn)
  have E : f r = 0 := hr
  refine ⟨r,r.property,fun t ht => ?_⟩
  have N : 0 ≤ f t := h0 ▸ M (left_mem_Icc.mpr hb) ht ht.1
  rcases lt_trichotomy t (r : ℝ) with h|h|h
  · rw [exercise_5_27_delay,if_pos h]
    exact le_antisymm ((M ht r.property h.le).trans_eq E) N
  · rw [h,E]; simp [exercise_5_27_delay]
  have B : Icc (r : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc r.property.1 ht.2
  have A (y : ℝ) (hy : y ∈ Ioo (r : ℝ) t) :
      HasDerivAt (fun u => √(f u)) (1/2) y := by
    have Y : y ∈ Ioo 0 b := ⟨r.property.1.trans_lt hy.1,hy.2.trans_le ht.2⟩
    have J : f y ≠ 0 := fun e => hy.1.not_ge (L (show (⟨y,Ioo_subset_Icc_self Y⟩ : Icc 0 b) ∈
      {z : Icc 0 b | f z = 0} from e))
    have P : 0 < f y := lt_of_le_of_ne (E ▸ M r.property (Ioo_subset_Icc_self Y) hy.1.le) J.symm
    convert! (H y Y).sqrt J using 1
    have := Real.sqrt_pos.mpr P
    field_simp
  obtain ⟨y,_,e⟩ := theorem_5_10 (F := fun _ => 1/2) h (C.mono B |>.sqrt) A
  rw [E,Real.sqrt_zero,sub_zero] at e
  rw [exercise_5_27_delay,if_neg h.not_gt,← Real.sq_sqrt N,e]
  ring
noncomputable abbrev AllSolutionsDeterminedByLastZero := @exercise_5_27_all


theorem exercise_5_27_nonunique (hb : 0 < b) :
    (∀ t ∈ Icc 0 b, HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) (√0) (Icc 0 b) t) ∧
    (∀ t ∈ Icc 0 b, HasDerivWithinAt (fun u : ℝ => u^2/4) (√(t^2/4)) (Icc 0 b) t) ∧
    (0:ℝ) ≠ b^2/4 := by
  refine ⟨fun t _ => by simpa using (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt (s := Icc 0 b),
    fun t ht => ?_,ne_of_lt (by positivity)⟩
  apply HasDerivAt.hasDerivWithinAt
  convert! (hasDerivAt_pow 2 t).div_const 4 using 1
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq ht.1,show √(4:ℝ) = 2 by
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  norm_num
  ring
noncomputable abbrev DistinctZeroAndQuadraticSolutions := @exercise_5_27_nonunique

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
