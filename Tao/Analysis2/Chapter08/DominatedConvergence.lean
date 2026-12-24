import Tao.Analysis2.Chapter08.RealDominated
import Tao.Analysis2.Chapter08.RealRepresentatives

/-! Theorem 8.3.4, PDFs 193–194. Remove the infinite-value
locus of the dominator once for all functions, apply the two
Fatou estimates on the remaining domain and restore the integrals. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)}
variable {u : ℕ → Coordinates n → EReal} {v : Coordinates n → EReal}
variable {F : Coordinates n → ℝ≥0∞}

theorem theorem_8_3_4 (hm : ∀ k, ExtendedMeasurable Ω (u k))
    (ht : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hF : NonnegativeMeasurable Ω F) (hi : nonnegativeIntegral Ω F < ∞)
    (hd : ∀ k, ∀ x ∈ Ω, (u k x).abs ≤ F x) :
    (∀ k, AbsolutelyIntegrable Ω (u k)) ∧ AbsolutelyIntegrable Ω v ∧
    Tendsto (fun k => signedIntegral Ω (u k)) atTop (𝓝 (signedIntegral Ω v)) := by
  obtain ⟨hu,hv,hv'⟩ := p194_l05 hm ht hF hi hd
  refine ⟨hu,hv',?_⟩
  obtain ⟨hz,he⟩ := p193_l94 hF hi
  let D := Ω \ {x ∈ Ω | F x = ∞}
  have hD : Lebesgue D := measurableDifference hv'.domain (lemma_7_4_4_f hz)
  have hf (x) (hx : x ∈ D) : F x ≠ ∞ := fun h => hx.2 ⟨hx.1,h⟩
  let H (x : Coordinates n) := (F x).toReal
  let g (k : ℕ) (x : Coordinates n) := (u k x).toReal
  let f (x : Coordinates n) := (v x).toReal
  have hH : RealIntegrable D H := (representativeIntegral (g := H)
    (nonnegativeAsExtended hF hi) hD sdiff_subset
    (fun x hx => EReal.coe_ennreal_toReal (hf x hx))).1
  have hG (k) := representativeIntegral (g := g k) (hu k) hD sdiff_subset
    (fun x hx => (finiteRealRepresentative (hf x hx) (hd k x hx.1)).1)
  have hL := representativeIntegral (g := f) hv' hD sdiff_subset
    (fun x hx => (finiteRealRepresentative (hf x hx) (hv x hx.1)).1)
  have hconv (x) (hx : x ∈ D) : Tendsto (fun k => g k x) atTop (𝓝 (f x)) := by
    obtain ⟨ha,hb⟩ := finiteOffExceptional (hf x hx) (hv x hx.1)
    exact (EReal.tendsto_toReal ha hb).comp (ht x hx.1)
  have h := p194_l53 (fun k => (hG k).1) hL.1 hH
    (fun k x hx => (finiteRealRepresentative (hf x hx) (hd k x hx.1)).2)
    (fun x hx => (finiteRealRepresentative (hf x hx) (hv x hx.1)).2) hconv
  have eq (k) : realIntegral D (g k) = signedIntegral Ω (u k) := (hG k).2.trans (he _)
  simpa only [eq,hL.2.trans (he v)] using h

abbrev DominatedConvergence := @theorem_8_3_4

end

end Tao.Analysis2.Chapter08
