import Tao.Analysis2.Chapter02.UniformContinuity
import Tao.Analysis1.Chapter11.Monotone

/-! §3.8. Continuous compactly supported functions and their integrals (PDF 72–73, 77–78). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter11
open scoped Classical

variable {a b c d t u ε δ : ℝ} {f : ℝ → ℝ}

def definition_3_8_4_support (a b : ℝ) (f : ℝ → ℝ) := ∀ x, x ∉ Icc a b → f x = 0
abbrev SupportedOn := definition_3_8_4_support

def definition_3_8_4 (f : ℝ → ℝ) := ∃ a b, SupportedOn a b f
abbrev CompactlySupported := definition_3_8_4

def definition_3_8_4_integral (f : ℝ → ℝ) (t : ℝ) :=
  Continuous f ∧ ∃ a b, SupportedOn a b f ∧ RI (Icc a b) f t

abbrev CompactIntegral := definition_3_8_4_integral

theorem supportEnlargement (h : SupportedOn a b f) (s : Icc a b ⊆ Icc c d) :
    SupportedOn c d f := fun x hx => h x (fun hm => hx (s hm))

theorem p072_l45 (h : SupportedOn 3 4 f) : SupportedOn 2 5 f :=
  supportEnlargement h (Icc_subset_Icc (by norm_num) (by norm_num))

abbrev EnlargeSupportInterval := @p072_l45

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

theorem lemma_3_8_5 (hf : Continuous f) (h : SupportedOn a b f) (k : SupportedOn c d f) :
    ∃ t, RI (Icc a b) f t ∧ RI (Icc c d) f t := by
  obtain ⟨t,ht⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc a b))
  obtain ⟨u,hu⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc c d))
  exact ⟨t,ht,(supportIndependence h k ht hu).symm ▸ hu⟩

abbrev CompactIntegralIndependent := @lemma_3_8_5
abbrev exercise_3_8_1 := @lemma_3_8_5
abbrev VerifyCompactIntegralIndependent := @exercise_3_8_1

theorem compactIntegralOn (hf : Continuous f) (h : SupportedOn a b f) :
    CompactIntegral f t ↔ RI (Icc a b) f t := by
  refine ⟨?_,fun ht => ⟨hf,a,b,h,ht⟩⟩
  rintro ⟨_,c,d,hc,ht⟩
  obtain ⟨u,hu,hu'⟩ := lemma_3_8_5 hf h hc
  exact hu'.unique ht ▸ hu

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

def definition_3_8_6 (ε δ : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧ SupportedOn (-1) 1 g ∧
  (∀ x ∈ Icc (-1) 1, 0 ≤ g x) ∧ Continuous g ∧ CompactIntegral g 1 ∧
  ∀ x, δ ≤ |x| → |x| ≤ 1 → |g x| ≤ ε

abbrev ApproximateIdentity := definition_3_8_6

end

end Tao.Analysis2.Chapter03
