import Tao.Analysis2.Chapter04.UniformPowerSeries
import Tao.Analysis2.Chapter04.FiniteSummationByParts
import Tao.Analysis1.Chapter11.Parts

/-! Remark 4.3.3 (PDF 87). The continuous analogue of summation by parts. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter11

variable {A L : ℝ}

theorem remark_4_3_3 {F G f g t u I : ℝ → ℝ}
    (hd : ∀ x ≥ 0, Antiderivative (Icc 0 x) f F ∧ Antiderivative (Icc 0 x) g G)
    (hr : ∀ x ≥ 0, RI (Icc 0 x) f (t x) ∧ RI (Icc 0 x) g (u x))
    (hi : ∀ x ≥ 0, RI (Icc 0 x) (f*G) (I x))
    (hp : Tendsto (fun x => F x * G x) atTop (𝓝 A))
    (hl : Tendsto I atTop (𝓝 L)) :
    ∃ J : ℝ → ℝ, (∀ x ≥ 0, RI (Icc 0 x) (F*g) (J x)) ∧
      Tendsto J atTop (𝓝 (A - F 0*G 0 - L)) := by
  refine ⟨fun x => F x * G x - F 0 * G 0 - I x,fun x hx => ?_,
    (hp.sub_const _).sub hl⟩
  obtain ⟨v,hv,hJ⟩ := proposition_11_10_1 hx (hd x hx).1 (hd x hx).2 (hr x hx).1 (hr x hx).2
  rwa [hv.unique (hi x hx)] at hJ

abbrev ImproperIntegrationByParts := @remark_4_3_3

end

end Tao.Analysis2.Chapter04
