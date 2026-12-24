import Tao.Analysis2.Chapter03.SineWaveDerivatives
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §3.7. A uniform limit of differentiable functions can have a corner (PDF 69). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

def roundedCorner (n : ℕ) (x : ℝ) := Real.sqrt (1/(n : ℝ)^2 + x^2)

theorem p069_l38 (n : ℕ) (hn : 0 < n) : Differentiable ℝ (roundedCorner n) := by
  apply (differentiable_const _ |>.add (differentiable_id.pow 2)).sqrt
  intro x
  change 1/(n : ℝ)^2 + x^2 ≠ 0
  positivity

abbrev RoundedCornerDifferentiable := p069_l38

theorem p069_l44 (n : ℕ) (x : ℝ) :
    |x| ≤ roundedCorner n x ∧ roundedCorner n x ≤ |x| + 1 / n := by
  have hs := Real.sq_sqrt (show 0 ≤ 1/(n : ℝ)^2 + x^2 by positivity)
  have hp : 0 ≤ Real.sqrt (1/(n : ℝ)^2 + x^2) := Real.sqrt_nonneg _
  have he : 1/(n : ℝ)^2 = (1/(n : ℝ))^2 := by rw [div_pow,one_pow]
  unfold roundedCorner
  constructor
  · nlinarith [sq_abs x,sq_nonneg (1 / (n : ℝ))]
  · nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) (show 0 ≤ 1/(n : ℝ) by positivity),
      abs_nonneg x,show 0 ≤ 1/(n : ℝ) by positivity]

abbrev RoundedCornerBounds := p069_l44

theorem p069_l46 :
    UniformOnSet (Icc (-1) 1) roundedCorner (fun x => |x|) ∧
    ¬ DifferentiableWithinAt ℝ (fun x : ℝ => |x|) (Icc (-1) 1) 0 := by
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨N+1,by omega,fun n hn x => ?_⟩
    change |roundedCorner n x - abs (x : ℝ)| < ε
    obtain ⟨hl,hu⟩ := p069_l44 n x
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (sub_le_iff_le_add'.mpr hu).trans_lt (hN n (by omega))
  · intro differentiable
    have derivative := (differentiable.differentiableAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).hasDerivAt
    have right : HasDerivWithinAt (fun x : ℝ => |x|) 1 (Ici 0) 0 := by
      apply (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      · exact fun _ hx => abs_of_nonneg hx
      · exact mem_Ici.mpr le_rfl
    have left : HasDerivWithinAt (fun x : ℝ => |x|) (-1) (Iic 0) 0 := by
      apply (hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt.congr_of_mem
      · exact fun _ hx => abs_of_nonpos hx
      · exact mem_Iic.mpr le_rfl
    have impossible : (-1 : ℝ) = 1 := calc
      (-1 : ℝ) = derivWithin (fun x : ℝ => |x|) (Iic 0) 0 :=
        (left.derivWithin (uniqueDiffWithinAt_Iic 0)).symm
      _ = deriv (fun x : ℝ => |x|) 0 :=
        derivative.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
      _ = derivWithin (fun x : ℝ => |x|) (Ici 0) 0 :=
        (derivative.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm
      _ = 1 := right.derivWithin (uniqueDiffWithinAt_Ici 0)
    norm_num at impossible

abbrev UniformLimitWithCorner := p069_l46

end

end Tao.Analysis2.Chapter03
