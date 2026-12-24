import Tao.Analysis2.Chapter06.RealInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exercise 6.7.1 (PDF 153). Choose positive arguments with
reciprocal fourth power an integral number of turns. The
derivative there is 1-4/x³. A positive derivative at zero and
negative derivatives arbitrarily close exclude local injectivity. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter10

def oscillatingIdentity (x : ℝ) := x + x^2 * Real.sin ((x^4)⁻¹)
def oscillatingSlope (x : ℝ) :=
  1 + (2*x*Real.sin ((x^4)⁻¹) - (4/x^3)*Real.cos ((x^4)⁻¹))

theorem p153_l34 (x : ℝ) : HasDerivAt oscillatingIdentity (oscillatingSlope x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousWithinAt (x := (0:ℝ)) (s := {0}ᶜ)).tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact .of_forall fun _ => norm_nonneg _
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hn : t ≠ 0 := ht'
    have he : t⁻¹ • (oscillatingIdentity (0+t) - oscillatingIdentity 0) - oscillatingSlope 0 =
        t * Real.sin ((t^4)⁻¹) := by
      simp [oscillatingIdentity,oscillatingSlope]
      field_simp
      ring
    rw [he,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · have hd := hasDerivAt_id' x
    have hs := ((hd.pow 4).inv (pow_ne_zero 4 hx)).sin
    convert! hd.add ((hd.pow 2).mul hs) using 1
    simp [oscillatingSlope]
    field_simp
    ring

abbrev OscillatingDerivative := p153_l34

theorem p153_l35 {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ Ioo 0 δ, oscillatingSlope x < 0 := by
  let r := min (δ/2) 1
  have hr : 0 < r := by unfold r; positivity
  have hs : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hu : r ≤ 1 := min_le_right _ _
  have hp := Real.pi_pos
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(2*Real.pi*r^4))
  have hm := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi*r^4)).mp hn
  let g := fun t : ℝ => n * (2*Real.pi) * t^4
  have hg : Continuous g := by unfold g; fun_prop
  have he : (1:ℝ) ∈ Icc (g 0) (g r) := by
    unfold g
    rw [mul_assoc (n:ℝ) _ (r^4)]
    exact ⟨by norm_num,hm.le⟩
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hr.le hg.continuousOn he
  unfold g at h
  have hx₀ : 0 < x := hx.1.lt_of_ne (by intro h'; subst x; simp at h)
  have heq : (x^4)⁻¹ = n * (2*Real.pi) := inv_eq_of_mul_eq_one_left h
  have ht : Real.sin (n * (2*Real.pi)) = 0 := by simpa using Real.sin_nat_mul_two_pi_sub 0 n
  refine ⟨x,⟨hx₀,hx.2.trans_lt hs⟩,?_⟩
  rw [oscillatingSlope,heq,ht,Real.cos_nat_mul_two_pi]
  have hx₁ := pow_le_one₀ hx₀.le (hx.2.trans hu) (n := 3)
  have hx₂ : (1:ℝ) < 4/x^3 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

abbrev NegativeSlopesArbitrarilyNearZero := @p153_l35

theorem exercise_6_7_1 :
    Differentiable ℝ oscillatingIdentity ∧ HasDerivAt oscillatingIdentity 1 0 ∧
      ∀ U, IsOpen U → (0:ℝ) ∈ U → ¬ MonotoneOn oscillatingIdentity U := by
  refine ⟨fun t => (p153_l34 t).differentiableAt,by simpa [oscillatingSlope] using p153_l34 0,
    fun U ho hz hm => ?_⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp ho 0 hz
  obtain ⟨t,ht,h⟩ := p153_l35 hδ
  have hu : Ioo 0 δ ⊆ U := fun y hy => hs (by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hy.1] using hy.2)
  exact h.not_ge (proposition_10_3_1_inc (hm.mono hu) (definition_10_1_1_iff.mpr
    ⟨ht,openCluster ht,(p153_l34 t).hasDerivWithinAt⟩))

abbrev PositiveDerivativeWithoutLocalIncrease := exercise_6_7_1

theorem p149_l35 (U : Set ℝ) (ho : IsOpen U) (hz : 0 ∈ U) :
    ¬ InjOn oscillatingIdentity U := by
  intro h
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hz)
  have hc := exercise_6_7_1.1.continuous
  rcases hc.continuousOn.strictMonoOn_of_injOn_Ioo (ha.trans hb) (h.mono hs) with hi|hi
  · exact exercise_6_7_1.2.2 _ isOpen_Ioo ⟨ha,hb⟩ hi.monotoneOn
  · exact one_pos.not_ge (proposition_10_3_1_dec hi.antitoneOn (definition_10_1_1_iff.mpr
      ⟨⟨ha,hb⟩,openCluster ⟨ha,hb⟩,exercise_6_7_1.2.1.hasDerivWithinAt⟩))

abbrev PositiveDerivativeWithoutLocalInverse := p149_l35

end

end Tao.Analysis2.Chapter06
