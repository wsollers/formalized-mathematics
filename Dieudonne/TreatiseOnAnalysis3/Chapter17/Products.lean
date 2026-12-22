import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter17
open Distribution TopologicalSpace Set
open scoped Distributions ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- 17.10.5 · Tensor of point masses on a separated test, via its defining pairing. -/
theorem p298_l31 {U : Opens E} {V : Opens F} (a : E) (b : F) (f : 𝓓(U, ℝ)) (g : 𝓓(V, ℝ)) :
    Distribution.delta a f * Distribution.delta b g = (fun p : E × F => f p.1 * g p.2) (a, b) := rfl
abbrev DiracProductTest := @p298_l31

/-- 17.11.1 · Properness of multiplication on a pair of supports. -/
def p300_l20 {G : Type*} [Group G] [TopologicalSpace G] (S T : Set G) : Prop :=
  ∀ K : Set G, IsCompact K → IsCompact ((fun p : G × G => p.1 * p.2) ⁻¹' K ∩ (S ×ˢ T))
abbrev StrictConvolvability := @p300_l20

/-- 17.11.2 · Two compact supports in a Hausdorff topological group suffice. -/
theorem p301_l07 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {S T : Set G} (hs : IsCompact S) (ht : IsCompact T) : StrictConvolvability S T := by
  intro K hk
  exact (hs.prod ht).inter_left (hk.isClosed.preimage (continuous_fst.mul continuous_snd))
abbrev CompactSupportsConvolvable := @p301_l07

/-- 17.11.8 · Pairing the convolution of point masses on an additive model against a test. -/
theorem p303_l18 (a b : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (fun p : E × E => φ (p.1 + p.2)) (a, b) = Distribution.delta (a + b) φ := rfl
abbrev DiracConvolutionPairing := @p303_l18

/-- 17.12.1 · Regularizing a point mass by a smooth function gives a smooth translate. -/
theorem p307_l30 (a : E) {φ : E → ℝ} {r : ℕ∞ω} (h : ContDiff ℝ r φ) :
    ContDiff ℝ r (fun x => φ (x - a)) := h.comp (contDiff_id.sub contDiff_const)
abbrev RegularizedDirac := @p307_l30

end Dieudonne.TreatiseOnAnalysis3.Chapter17
