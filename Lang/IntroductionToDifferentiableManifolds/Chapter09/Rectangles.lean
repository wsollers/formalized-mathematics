import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter09

open MeasureTheory Set

variable {n : ℕ}

abbrev p214_l01 (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :=
  Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)
abbrev FaceDomain := @p214_l01

theorem stokes_rectangles_components (a b : Fin (n + 1) → ℝ) (h : a ≤ b)
    (f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (D : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hc : ∀ i, ContinuousOn (f i) (Icc a b))
    (hd : ∀ x ∈ Set.pi univ (fun i => Ioo (a i) (b i)), ∀ i, HasFDerivAt (f i) (D i x) x)
    (hi : IntegrableOn (fun x => ∑ i, D i x (Pi.single i 1)) (Icc a b)) :
    (∫ x in Icc a b, ∑ i, D i x (Pi.single i 1)) =
      ∑ i, ((∫ x in p214_l01 a b i, f i (i.insertNth (b i) x)) -
        ∫ x in p214_l01 a b i, f i (i.insertNth (a i) x)) := by
  exact integral_divergence_of_hasFDerivAt_off_countable' a b h f D ∅
    Set.countable_empty hc (fun x hx => hd x hx.1) hi
abbrev RectangularStokes := @stokes_rectangles_components

theorem p215_l31_line {a b : ℝ} (h : a ≤ b) {f d : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x) (hi : IntervalIntegrable d volume a b) :
    (∫ x in a..b, d x) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc hd hi
abbrev StokesAlongCoordinate := @p215_l31_line

end Lang.IntroductionToDifferentiableManifolds.Chapter09
