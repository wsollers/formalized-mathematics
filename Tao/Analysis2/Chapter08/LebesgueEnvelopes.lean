import Tao.Analysis2.Chapter08.SignedProperties

/-! Definition 8.3.5. Use the complete extended real order for
the two envelopes. This also specifies empty families of bounds. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f g : Coordinates n → ℝ} {A : ℝ}

def definition_8_3_5_upper (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) : EReal :=
  ⨅ g : {g : Coordinates n → ℝ // RealIntegrable Ω g ∧ ∀ x ∈ Ω, f x ≤ g x},
    (realIntegral Ω g.val:EReal)

abbrev upperLebesgue := @definition_8_3_5_upper

def definition_8_3_5_lower (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) : EReal :=
  ⨆ g : {g : Coordinates n → ℝ // RealIntegrable Ω g ∧ ∀ x ∈ Ω, g x ≤ f x},
    (realIntegral Ω g.val:EReal)

abbrev lowerLebesgue := @definition_8_3_5_lower

theorem upperBound (hg : RealIntegrable Ω g) (he : ∀ x ∈ Ω, f x ≤ g x) :
    definition_8_3_5_upper Ω f ≤ (realIntegral Ω g:EReal) :=
  iInf_le (fun g : {g : Coordinates n → ℝ // RealIntegrable Ω g ∧ ∀ x ∈ Ω, f x ≤ g x} =>
    (realIntegral Ω g.val:EReal)) ⟨g,hg,he⟩

theorem lowerBound (hg : RealIntegrable Ω g) (he : ∀ x ∈ Ω, g x ≤ f x) :
    (realIntegral Ω g:EReal) ≤ definition_8_3_5_lower Ω f :=
  le_iSup (fun g : {g : Coordinates n → ℝ // RealIntegrable Ω g ∧ ∀ x ∈ Ω, g x ≤ f x} =>
    (realIntegral Ω g.val:EReal)) ⟨g,hg,he⟩

theorem p195_l13 (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :
    definition_8_3_5_lower Ω f ≤ definition_8_3_5_upper Ω f := by
  apply iSup_le
  intro l
  apply le_iInf
  intro u
  exact EReal.coe_le_coe_iff.mpr (proposition_8_3_3_c l.property.1 u.property.1
    fun x hx => (l.property.2 x hx).trans (u.property.2 x hx))

abbrev LowerLebesgueLeUpper := @p195_l13

theorem p195_l17 (hf : RealIntegrable Ω f) :
    definition_8_3_5_lower Ω f = (realIntegral Ω f:EReal) ∧
    definition_8_3_5_upper Ω f = (realIntegral Ω f:EReal) := by
  have hl := lowerBound (f := f) hf (fun _ _ => le_rfl)
  have hu := upperBound (f := f) hf (fun _ _ => le_rfl)
  exact ⟨le_antisymm ((p195_l13 _ _).trans hu) hl,le_antisymm hu (hl.trans (p195_l13 _ _))⟩

abbrev IntegralEqualsBothEnvelopes := @p195_l17

theorem p195_l35 (hu : definition_8_3_5_upper Ω f = A) (k : ℕ) :
    ∃ g : Coordinates n → ℝ, RealIntegrable Ω g ∧
      (∀ x ∈ Ω, f x ≤ g x) ∧ realIntegral Ω g ≤ A + 1 / ((k:ℝ)+1) := by
  have he : definition_8_3_5_upper Ω f < ((A + 1 / ((k:ℝ)+1) : ℝ):EReal) := by
    rw [hu,EReal.coe_lt_coe_iff]
    exact lt_add_of_pos_right _ (by positivity)
  unfold definition_8_3_5_upper at he
  obtain ⟨g,hg⟩ := iInf_lt_iff.mp he
  exact ⟨g.val,g.property.1,g.property.2,EReal.coe_le_coe_iff.mp hg.le⟩

abbrev ApproximateLebesgueMajorants := @p195_l35

theorem p195_l43 (hl : definition_8_3_5_lower Ω f = A) (k : ℕ) :
    ∃ g : Coordinates n → ℝ, RealIntegrable Ω g ∧
      (∀ x ∈ Ω, g x ≤ f x) ∧ A - 1 / ((k:ℝ)+1) ≤ realIntegral Ω g := by
  have he : ((A - 1 / ((k:ℝ)+1) : ℝ):EReal) < definition_8_3_5_lower Ω f := by
    rw [hl,EReal.coe_lt_coe_iff]
    exact sub_lt_self _ (by positivity)
  unfold definition_8_3_5_lower at he
  obtain ⟨g,hg⟩ := lt_iSup_iff.mp he
  exact ⟨g.val,g.property.1,g.property.2,EReal.coe_le_coe_iff.mp hg.le⟩

abbrev ApproximateLebesgueMinorants := @p195_l43

end

end Tao.Analysis2.Chapter08
