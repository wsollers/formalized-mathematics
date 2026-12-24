import Tao.Analysis2.Chapter03.SineWaveDerivatives
import Tao.Analysis1.Chapter10.Differentiation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §3.7. A uniform limit of differentiable functions can have a corner (PDF 69). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology Tao.Analysis1.Chapter10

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
    ¬ DifferentiableHere (Icc (-1) 1) (fun x => |x|) 0 := by
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨N+1,by omega,fun n hn x => ?_⟩
    change |roundedCorner n x - abs (x : ℝ)| < ε
    obtain ⟨hl,hu⟩ := p069_l44 n x
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (sub_le_iff_le_add'.mpr hu).trans_lt (hN n (by omega))
  · rintro ⟨L,hL⟩
    exact example_10_1_6 ⟨L,wholeD.mpr ((withinD hL).hasDerivAt (Icc_mem_nhds
      (by norm_num) (by norm_num)))⟩

abbrev UniformLimitWithCorner := p069_l46

end

end Tao.Analysis2.Chapter03
