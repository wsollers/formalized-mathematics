import Tao.Analysis2.Chapter04.UniformPowerSeries
import Tao.Analysis1.Chapter11.Parts

/-! §4.3. Lemma 4.3.2, the continuous analogue and Exercise 4.3.1
(PDF 87, 89). Prefixes of length N stop at index N−1. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
  Tao.Analysis1.Chapter11

variable {a b : ℕ → ℝ} {A B L : ℝ}

theorem exercise_4_3_1_hint (a b : ℕ → ℝ) (N : ℕ) :
    Prefix (fun n => (a (n+1)-a n)*b n) N +
      Prefix (fun n => a (n+1)*(b (n+1)-b n)) N = a N*b N - a 0*b 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prefix_succ,prefix_succ]
    linarith

abbrev SummationByPartsPrefixes := exercise_4_3_1_hint

theorem lemma_4_3_2 (ha : Approaches a A) (hb : Approaches b B)
    (hs : SumsTo (fun n => (a (n+1)-a n)*b n) L) :
    SumsTo (fun n => a (n+1)*(b (n+1)-b n)) (A*B - a 0*b 0 - L) := by
  apply (((ha.mul hb).sub_const (a 0*b 0)).sub hs).congr
  intro N
  linarith [exercise_4_3_1_hint a b N]

abbrev SummationByParts := @lemma_4_3_2
abbrev exercise_4_3_1 := @lemma_4_3_2
abbrev VerifySummationByParts := @exercise_4_3_1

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
