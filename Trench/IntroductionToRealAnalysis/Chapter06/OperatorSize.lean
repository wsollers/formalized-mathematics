import Trench.IntroductionToRealAnalysis.Chapter06.Systems
import Trench.IntroductionToRealAnalysis.Chapter05.CompactDistance
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Filter Metric Set Matrix Real
open scoped Topology
open Chapter05 (E)
open Lebl.BasicAnalysis2.Chapter08 (axis)
variable {m n p : ℕ}

def definition_6_1_8 (A : Mat m n) := ‖act A‖
abbrev sizeOfMap := @definition_6_1_8

theorem p379_l03 (A : Mat m n) (x : E n) :
    (∀ i, (act A x i)^2 ≤ (∑ j, A i j^2)*‖x‖^2) ∧
    ‖act A x‖^2 ≤ (∑ i, ∑ j, A i j^2)*‖x‖^2 := by
  have h (i : Fin m) : (act A x i)^2 ≤ (∑ j, A i j^2)*‖x‖^2 := by
    rw [theorem_6_1_7_a,EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine ⟨h,?_⟩
  rw [EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem p379_l27 [NeZero n] (A : Mat m n) :
    let B := {r : ℝ | ∀ x, ‖act A x‖ ≤ r*‖x‖}
    IsLeast B ‖act A‖ ∧ sInf B = ‖act A‖ := by
  intro B
  have h : IsLeast B ‖act A‖ := by
    refine ⟨(act A).le_opNorm,fun r hr => (act A).opNorm_le_bound ?_ hr⟩
    simpa [axis] using (norm_nonneg _).trans (hr (axis (0 : Fin n)))
  exact ⟨h,h.csInf_eq⟩

theorem exercise_6_1_16 (A : Mat m n) {b : ℝ}
    (hb : IsGreatest (range fun ij : Fin m × Fin n => |A ij.1 ij.2|) b) :
    ‖act A‖ ≤ b*√((m:ℝ)*n) := by
  have b0 : 0 ≤ b := by obtain ⟨i,rfl⟩ := hb.1; exact abs_nonneg _
  have h : (∑ i, ∑ j, A i j^2) ≤ (m:ℝ)*n*b^2 := by
    calc
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, b^2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simpa using pow_le_pow_left₀ (abs_nonneg (A i j)) (hb.2 ⟨(i,j),rfl⟩) 2
      _ = _ := by simp; ring
  apply (act A).opNorm_le_bound (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact (p379_l03 A x).2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem exercise_6_1_17 (A : Mat m n) (i : Fin m) (j : Fin n) (h : A i j ≠ 0) :
    ‖act A‖ ≠ 0 := by
  intro e; apply h; rw [← Trench.IntroductionToRealAnalysis.Chapter06.act_axis A j i,norm_eq_zero.mp e]; rfl

theorem exercise_6_1_18 (A B : Mat m n) : ‖act (A+B)‖ ≤ ‖act A‖+‖act B‖ := by
  have h : act (A+B) = act A+act B := by simpa using theorem_6_1_7_b 1 1 A B
  rw [h]; exact norm_add_le ..

theorem exercise_6_1_19 (A : Mat m p) (B : Mat p n) : ‖act (A*B)‖ ≤ ‖act A‖*‖act B‖ := by
  rw [theorem_6_1_7_c]; exact (act A).opNorm_comp_le _

theorem p388_l118 {K : Set (E n)} {A : E n → Mat m m}
    (c : ∀ i j, ContinuousOn (fun x => A x i j) K) (u : ∀ x ∈ K, IsUnit (A x)) :
    ContinuousOn (fun z : E n × E n => (A z.1)⁻¹*A z.2-1) (K ×ˢ K) := by
  have a : ContinuousOn A K := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_matrix fun i j => continuousOn_iff_continuous_restrict.mp (c i j)
  have b : ContinuousOn (fun x => (A x)⁻¹) K := by
    intro x hx
    exact (continuousAt_matrix_inv (A x) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((unit_det _).mp (u x hx)))).comp_continuousWithinAt (a x hx)
  exact ((b.comp continuous_fst.continuousOn (fun _ h => h.1)).mul
    (a.comp continuous_snd.continuousOn (fun _ h => h.2))).sub continuousOn_const

theorem exercise_6_1_22 {K : Set (E n)} (k : IsCompact K) {A : E n → Mat m m}
    (c : ∀ i j, ContinuousOn (fun x => A x i j) K) (u : ∀ x ∈ K, IsUnit (A x))
    {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ < δ → ∀ i j, |((A x)⁻¹*A y-1) i j| < ε := by
  by_contra! bad
  choose x hx y hy d fail using fun l : ℕ => bad (1/((l:ℝ)+1)) (by positivity)
  obtain ⟨a,φ,s,t⟩ := Chapter05.exercise_5_1_32
    (k.isBounded.subset (show range x ⊆ K by rintro _ ⟨l,rfl⟩; exact hx l))
  have ha := k.isClosed.mem_of_tendsto t (Eventually.of_forall fun l => hx (φ l))
  have v : Tendsto (y ∘ φ) atTop (𝓝 a) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun l => (dist_triangle _ (x (φ l)) a).trans
        (add_le_add_left (show dist (y (φ l)) (x (φ l)) ≤ 1/((φ l:ℝ)+1) by rw [dist_comm,dist_eq_norm]; exact (d (φ l)).le) _))
    simpa [Function.comp_def] using! (tendsto_one_div_add_atTop_nhds_zero_nat.comp s.tendsto_atTop).add
      (tendsto_iff_dist_tendsto_zero.mp t)
  have w := (p388_l118 c u (a,a) ⟨ha,ha⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨t.prodMk_nhds v,Eventually.of_forall fun l =>
      show (x (φ l),y (φ l)) ∈ K ×ˢ K from ⟨hx _,hy _⟩⟩)
  simp only [Function.comp_def,Matrix.nonsing_inv_mul _
    ((A a).isUnit_iff_isUnit_det.mp (u a ha)),sub_self] at w
  have all : ∀ᶠ l in atTop, ∀ i j, |((A (x (φ l)))⁻¹*A (y (φ l))-1) i j| < ε := by
    simp only [eventually_all]
    intro i j
    exact (((continuous_apply_apply i j).continuousAt.tendsto.comp w).abs).eventually
      (gt_mem_nhds (by simpa using e))
  obtain ⟨l,hl⟩ := all.exists
  obtain ⟨i,j,ij⟩ := fail (φ l)
  exact (hl i j).not_ge ij

abbrev EuclideanOperatorSize := @definition_6_1_8 -- 378:63-66
abbrev SumOfRowBounds := @p379_l03 -- 379:3-26
abbrev LeastBoundAndInfimum := @p379_l27 -- 379:27-43
abbrev LargestEntryBound := @exercise_6_1_16 -- 387:75-83
abbrev NonzeroEntryDetectsNorm := @exercise_6_1_17 -- 387:84-85
abbrev OperatorTriangle := @exercise_6_1_18 -- 387:86-87
abbrev SubmultiplicativeOperatorSize := @exercise_6_1_19 -- 387:88-89
abbrev ContinuousRelativeMatrixError := @p388_l118 -- 388:118-123
abbrev UniformRelativeMatrixError := @exercise_6_1_22 -- 388:107-124

end Trench.IntroductionToRealAnalysis.Chapter06
