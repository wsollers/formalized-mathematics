import Tao.Analysis2.Chapter08.FiniteDominator

/-! Real representatives on a subdomain where the dominator
is finite preserve integrability and integral values. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)}
variable {f : Coordinates n → EReal} {g : Coordinates n → ℝ}

theorem extendedRestrict (hf : ExtendedMeasurable Ω f) (he : Lebesgue E) (hs : E ⊆ Ω) :
    ExtendedMeasurable E f := by
  intro a
  have h := (lemma_7_4_4_c he (hf a)).1
  rwa [← inter_assoc,inter_eq_self_of_subset_left hs] at h

theorem extendedCongr {v : Coordinates n → EReal} (hf : ExtendedMeasurable Ω f)
    (h : EqOn f v Ω) : ExtendedMeasurable Ω v := by
  intro a
  have he : Ω ∩ v ⁻¹' Ioi (a:EReal) = Ω ∩ f ⁻¹' Ioi (a:EReal) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx,h hx]
    · simp [hx]
  rw [he]
  exact hf a

theorem representativeIntegral (hf : AbsolutelyIntegrable Ω f) (he : Lebesgue E)
    (hs : E ⊆ Ω) (h : EqOn (fun x => (g x:EReal)) f E) :
    RealIntegrable E g ∧ realIntegral E g = signedIntegral E f := by
  have hm := extendedCongr (extendedRestrict hf.measurable he hs) h.symm
  have ha : EqOn (magnitude (fun x => (g x:EReal))) (magnitude f) E :=
    fun _ hx => congrArg EReal.abs (h hx)
  have hp : EqOn (positivePart (fun x => (g x:EReal))) (positivePart f) E :=
    fun _ hx => congrArg EReal.toENNReal (h hx)
  have hn : EqOn (negativePart (fun x => (g x:EReal))) (negativePart f) E :=
    fun _ hx => congrArg EReal.toENNReal (congrArg Neg.neg (h hx))
  refine ⟨⟨he,hm,?_⟩,?_⟩
  · rw [integralCongr ha]
    exact (restrictionLe hf.domain hs _).trans_lt hf.finite
  · rw [realIntegral,signedIntegral,signedIntegral,definition_8_3_2,definition_8_3_2,
      integralCongr hp,integralCongr hn]

theorem nonnegativeAsExtended {F : Coordinates n → ℝ≥0∞} (hm : NonnegativeMeasurable Ω F)
    (hf : nonnegativeIntegral Ω F < ∞) : AbsolutelyIntegrable Ω (fun x => (F x:EReal)) := by
  refine ⟨nonnegativeDomain hm,hm,?_⟩
  have he : magnitude (fun x => (F x:EReal)) = F := by
    funext x
    rw [(p192_l48 _ _).2.2.2]
    unfold positivePart negativePart
    rw [EReal.toENNReal_coe,EReal.toENNReal_of_nonpos
      (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)),add_zero]
  rwa [he]

theorem finiteRealRepresentative {x : EReal} {b : ℝ≥0∞} (hb : b ≠ ∞) (h : x.abs ≤ b) :
    (x.toReal:EReal) = x ∧ |x.toReal| ≤ b.toReal := by
  obtain ⟨ht,hl⟩ := finiteOffExceptional hb h
  have he := EReal.coe_toReal ht hl
  refine ⟨he,?_⟩
  have hl' : (x.toReal:EReal).abs ≤ b := by rwa [he]
  exact (ENNReal.ofReal_le_iff_le_toReal hb).mp hl'

end

end Tao.Analysis2.Chapter08
