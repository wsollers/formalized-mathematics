import Tao.Analysis2.Chapter04.LogarithmLaws
import Tao.Analysis1.Chapter09.Powers

/-! Exercise 4.5.10, including the optional second proof (PDF 95). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09

theorem exercise_4_5_10 :
    ContinuousOn (fun z : ℝ × ℝ => z.1^z.2) (Ioi 0 ×ˢ univ) := by
  have hlog : ContinuousOn (fun z : ℝ × ℝ => seriesLog z.1) (Ioi 0 ×ˢ univ) :=
    p093_l35.1.comp continuous_fst.continuousOn (fun _ h => h.1)
  apply (theorem_4_5_2_c.1.comp_continuousOn
    (continuous_snd.continuousOn.mul hlog)).congr
  intro z hz
  exact powerAsExponential hz.1 z.2

abbrev RealPowerJointContinuity := exercise_4_5_10

/-- Divide the varying base by its limit. Bound the varying exponent
between two fixed nearby exponents and use the fixed-base and
fixed-exponent results of Volume I. -/
theorem exercise_4_5_10_challenge :
    ContinuousOn (fun z : ℝ × ℝ => z.1^z.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨a,b⟩ ⟨ha,_⟩
  change 0 < a at ha
  apply ContinuousAt.continuousWithinAt
  let F := 𝓝 (a,b)
  have hx : Tendsto Prod.fst F (𝓝 a) := continuous_fst.tendsto (a,b)
  have hy : Tendsto Prod.snd F (𝓝 b) := continuous_snd.tendsto (a,b)
  have ht : Tendsto (fun z : ℝ × ℝ => z.1/a) F (𝓝 1) := by
    simpa [div_self ha.ne'] using hx.div_const a
  have hb : ∀ᶠ z : ℝ × ℝ in F, 0 < z.1 ∧ b-1 ≤ z.2 ∧ z.2 ≤ b+1 := by
    exact (hx.eventually (lt_mem_nhds ha)).and
      (hy.eventually (Icc_mem_nhds (by linarith) (by linarith)))
  have hs := hb.mono (fun z h => betweenPowers (div_pos h.1 ha) h.2.1 h.2.2)
  have hl := (RealPowerAtOne (b-1)).comp ht
  have hr := (RealPowerAtOne (b+1)).comp ht
  have h : Tendsto (fun z : ℝ × ℝ => (z.1/a)^z.2) F (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hl.min hr)
      (by simpa using hl.max hr) (hs.mono (fun _ hz => hz.1)) (hs.mono (fun _ hz => hz.2))
  have hh := h.mul (((ExponentialProof a ha).tendsto b).comp hy)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [hb] with z hz
  change (z.1/a)^z.2 * a^z.2 = z.1^z.2
  rw [Real.div_rpow hz.1.le ha.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne']

abbrev RealPowerJointContinuityBySqueezing := exercise_4_5_10_challenge

end

end Tao.Analysis2.Chapter04
