import Tao.Analysis2.Chapter03.SupportIntervals
import Tao.Analysis1.Chapter11.Monotone

/-! §3.8. Compact support bounds and the integral representation used by the
existing convolution and kernel proofs (PDF 72–73, 78). -/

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

theorem exercise_3_8_3 (hf : Continuous f) (hs : CompactlySupported f) :
    (∃ M > 0, ∀ x, |f x| ≤ M) ∧ UniformIn RealDistance RealDistance f := by
  obtain ⟨a,b,h⟩ := hs
  let E := Icc (a-1) (b+1)
  have hE : CompactIn (dist : E → E → ℝ) := (compactBridge _).mpr isCompact_Icc
  have hc : ContinuousIn dist RealDistance (fun x : E => f x) :=
    continuousBridge.mpr (hf.comp continuous_subtype_val)
  obtain ⟨M,hM,hb⟩ := (proposition_2_3_2 (distLaws _) hE hc).1
  have hu := (theorem_2_3_5 (distLaws _) example_1_1_4 hE _).mp hc
  have hin : Icc a b ⊆ E := Icc_subset_Icc (by linarith) (by linarith)
  constructor
  · refine ⟨M,hM,fun x => ?_⟩
    by_cases hx : x ∈ Icc a b
    · exact hb ⟨x,hin hx⟩
    · rw [h x hx,abs_zero]
      exact hM.le
  · intro ε hε
    obtain ⟨δ,hδ,ht⟩ := hu ε hε
    refine ⟨min δ 1,lt_min hδ zero_lt_one,fun x y hxy => ?_⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hxy
    have hh := abs_lt.mp (show |x-y| < 1 from h₂)
    by_cases hx : x ∈ Icc a b
    · exact ht ⟨x,hin hx⟩ ⟨y,by constructor <;> linarith [hx.1,hx.2]⟩ h₁
    by_cases hy : y ∈ Icc a b
    · exact ht ⟨x,by constructor <;> linarith [hy.1,hy.2]⟩ ⟨y,hin hy⟩ h₁
    · rw [h x hx,h y hy,example_1_1_4.self]
      exact hε

abbrev CompactSupportBoundAndUniformContinuity := @exercise_3_8_3

/-- Integral convention used by the existing convolution estimates.
The Darboux formulation of Definition 3.8.6 is `ApproximationToIdentity`. -/
def ApproximateIdentity (ε δ : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧ SupportedOn (-1) 1 g ∧
  (∀ x ∈ Icc (-1) 1, 0 ≤ g x) ∧ Continuous g ∧ CompactIntegral g 1 ∧
  ∀ x, δ ≤ |x| → |x| ≤ 1 → |g x| ≤ ε

end

end Tao.Analysis2.Chapter03
