import Tao.Analysis2.Chapter08.IntegrableSandwich
import Tao.Analysis2.Chapter08.LebesgueEnvelopes

/-! PDF 195. The infimum of the majorants and supremum of the
minorants are finite everywhere on Ω because the first pair
bounds both. Their measurability follows from Lemma 7.5.10. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ}
variable {l u : ℕ → Coordinates n → ℝ}

theorem p195_l51 (hl : ∀ k, RealIntegrable Ω (l k)) (hu : ∀ k, RealIntegrable Ω (u k))
    (hb : ∀ k, ∀ x ∈ Ω, l k x ≤ f x ∧ f x ≤ u k x) :
    ∃ L U : Coordinates n → ℝ, RealIntegrable Ω L ∧ RealIntegrable Ω U ∧
      (∀ x ∈ Ω, L x ≤ f x ∧ f x ≤ U x) ∧
      (∀ k, ∀ x ∈ Ω, l k x ≤ L x ∧ U x ≤ u k x) := by
  let a (x) := ⨆ k, (l k x:EReal)
  let b (x) := ⨅ k, (u k x:EReal)
  let L (x) := (a x).toReal
  let U (x) := (b x).toReal
  have ha (x) (hx : x ∈ Ω) : a x ≤ f x :=
    iSup_le fun k => EReal.coe_le_coe_iff.mpr (hb k x hx).1
  have hB (x) (hx : x ∈ Ω) : (f x:EReal) ≤ b x :=
    le_iInf fun k => EReal.coe_le_coe_iff.mpr (hb k x hx).2
  have h₁ (k) (x) : (l k x:EReal) ≤ a x := le_iSup (fun j => (l j x:EReal)) k
  have h₂ (k) (x) : b x ≤ (u k x:EReal) := iInf_le (fun j => (u j x:EReal)) k
  have he (x) (hx : x ∈ Ω) : (L x:EReal) = a x :=
    EReal.coe_toReal ((ha x hx).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (h₁ 0 x)).ne'
  have he' (x) (hx : x ∈ Ω) : (U x:EReal) = b x :=
    EReal.coe_toReal ((h₂ 0 x).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (hB x hx)).ne'
  have hc (x) (hx : x ∈ Ω) : L x ≤ f x ∧ f x ≤ U x :=
    ⟨EReal.coe_le_coe_iff.mp ((he x hx).trans_le (ha x hx)),
      EReal.coe_le_coe_iff.mp ((hB x hx).trans_eq (he' x hx).symm)⟩
  have hd (k) (x) (hx : x ∈ Ω) : l k x ≤ L x ∧ U x ≤ u k x :=
    ⟨EReal.coe_le_coe_iff.mp ((h₁ k x).trans_eq (he x hx).symm),
      EReal.coe_le_coe_iff.mp ((he' x hx).trans_le (h₂ k x))⟩
  have hm : ExtendedMeasurable Ω a :=
    p178_l31 (f := fun k x => (l k x:EReal)) fun k => (hl k).measurable
  have hn : ExtendedMeasurable Ω b :=
    p178_l41 (f := fun k x => (u k x:EReal)) fun k => (hu k).measurable
  have hL : MeasurableOnDomain Ω L :=
    p178_l22.mp (extendedCongr hm (fun x hx => (he x hx).symm))
  have hU : MeasurableOnDomain Ω U :=
    p178_l22.mp (extendedCongr hn (fun x hx => (he' x hx).symm))
  exact ⟨L,U,p195_l54 (hl 0) (hu 0) hL (fun x hx =>
      ⟨(hd 0 x hx).1,(hc x hx).1.trans (hb 0 x hx).2⟩),
    p195_l54 (hl 0) (hu 0) hU (fun x hx =>
      ⟨(hb 0 x hx).1.trans (hc x hx).2,(hd 0 x hx).2⟩),hc,hd⟩

abbrev IntegrableEnvelopeLimits := @p195_l51

end

end Tao.Analysis2.Chapter08
