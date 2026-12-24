import Tao.Analysis2.Chapter03.SupportIntervals
import Tao.Analysis1.Chapter11.Monotone

/-! §3.8. The integral representation used by the existing convolution
and kernel proofs (PDF 72–73). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter11
open scoped Classical

variable {a b c d t u ε δ : ℝ} {f : ℝ → ℝ}

/-- The prior Riemann relation is still used by the convolution and kernel modules.
The local Darboux formulation of Definition 3.8.4 is `CompactArea`. -/
def CompactIntegral (f : ℝ → ℝ) (t : ℝ) :=
  Continuous f ∧ ∃ a b, SupportedOn a b f ∧ RI (Icc a b) f t

theorem integralEnlargement (h : SupportedOn a b f) (s : Icc a b ⊆ Icc c d)
    (hI : RI (Icc a b) f t) : RI (Icc c d) f t := by
  apply (theorem_11_4_1_g hI boxCC s).congr
  intro x _
  by_cases hx : x ∈ Icc a b
  · exact indicator_of_mem hx f
  · rw [indicator_of_notMem hx,h x hx]

theorem supportIndependence (h : SupportedOn a b f) (k : SupportedOn c d f)
    (hI : RI (Icc a b) f t) (hJ : RI (Icc c d) f u) : t = u := by
  have hl := integralEnlargement h (Icc_subset_Icc (min_le_left a c) (le_max_left b d)) hI
  have hr := integralEnlargement k (Icc_subset_Icc (min_le_right a c) (le_max_right b d)) hJ
  exact hl.unique hr

theorem compactIntegralOn (hf : Continuous f) (h : SupportedOn a b f) :
    CompactIntegral f t ↔ RI (Icc a b) f t := by
  refine ⟨?_,fun ht => ⟨hf,a,b,h,ht⟩⟩
  rintro ⟨_,c,d,hc,ht⟩
  obtain ⟨u,hu⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc a b))
  exact supportIndependence h hc hu ht ▸ hu

theorem compactIntegralUnique (ht : CompactIntegral f t) (hu : CompactIntegral f u) : t = u := by
  obtain ⟨_,a,b,h,hI⟩ := ht
  obtain ⟨_,c,d,k,hJ⟩ := hu
  exact supportIndependence h k hI hJ

/-- Integral convention used by the existing convolution estimates.
The Darboux formulation of Definition 3.8.6 is `ApproximationToIdentity`. -/
def ApproximateIdentity (ε δ : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧ SupportedOn (-1) 1 g ∧
  (∀ x ∈ Icc (-1) 1, 0 ≤ g x) ∧ Continuous g ∧ CompactIntegral g 1 ∧
  ∀ x, δ ≤ |x| → |x| ≤ 1 → |g x| ≤ ε

end

end Tao.Analysis2.Chapter03
