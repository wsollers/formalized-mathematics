import Tao.Analysis2.Chapter08.ComplementEnvelopes

/-! PDFs 200–201. The upper and lower inner integrals are finite
even before measurability of any given slice is known. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E D : Set (Coordinates n)} {f g h : Coordinates n → ℝ} {a b : ℝ}

def upperMass (Ω E : Set (Coordinates n)) :=
  (definition_8_3_5_upper Ω (characteristic E)).toReal

theorem upperMassBounds (hΩ : Lebesgue Ω) (ht : outer Ω < ∞) (E : Set (Coordinates n)) :
    definition_8_3_5_upper Ω (characteristic E) = (upperMass Ω E:EReal) ∧
    0 ≤ upperMass Ω E ∧ upperMass Ω E ≤ (outer Ω).toReal := by
  obtain ⟨hi,he⟩ := realConstant hΩ ht 1
  rw [one_mul] at he
  have hu := upperBound (f := characteristic E) hi (fun x _ => by
    by_cases hx : x ∈ E <;> simp [characteristic,hx])
  rw [he] at hu
  have hl := (lowerBound (f := characteristic E) (integrableZero hΩ)
    (fun x _ => indicatorNonneg E x)).trans (p195_l13 _ _)
  rw [realIntegralZero hΩ] at hl
  have eq : (upperMass Ω E:EReal) = definition_8_3_5_upper Ω (characteristic E) :=
    EReal.coe_toReal (hu.trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le hl).ne'
  exact ⟨eq.symm,EReal.coe_le_coe_iff.mp (hl.trans_eq eq.symm),
    EReal.coe_le_coe_iff.mp (eq.trans_le hu)⟩

variable [NeZero n]

theorem p201_l11 (hh : RealIntegrable Ω h) (he : realIntegral Ω h = a + b)
    (hb : ∀ x ∈ Ω, h x = f x + g x)
    (hg : definition_8_3_5_upper Ω g = b) :
    definition_8_3_5_lower Ω f = a := by
  refine le_antisymm (iSup_le ?_) (p201_l04 hh he (fun x hx => (hb x hx).le) hg.le)
  intro u
  obtain ⟨hi,hi'⟩ := realIntegralSub hh u.property.1
  have hu : ∀ x ∈ Ω, g x ≤ (h-u.val) x := by
    intro x hx
    change g x ≤ h x - u.val x
    linarith [hb x hx,u.property.2 x hx]
  have hu' := EReal.coe_le_coe_iff.mp (hg.ge.trans (upperBound hi hu))
  exact EReal.coe_le_coe_iff.mpr (show realIntegral Ω u.val ≤ a by linarith)

abbrev ComplementExchangesEnvelopes := @p201_l11

theorem p201_l07 (hΩ : Lebesgue Ω) (ht : outer Ω < ∞)
    (h : ∀ x ∈ Ω, x ∈ D ↔ x ∉ E) :
    definition_8_3_5_lower Ω (characteristic E) =
      (((outer Ω).toReal - upperMass Ω D : ℝ):EReal) := by
  obtain ⟨hi,he⟩ := realConstant hΩ ht 1
  rw [one_mul] at he
  refine p201_l11 hi (by rw [he,sub_add_cancel]) ?_ (upperMassBounds hΩ ht D).1
  intro x hx
  by_cases he' : x ∈ E <;> simp [characteristic,h x hx,he']

abbrev ComplementaryIndicatorEnvelopes := @p201_l07

end

end Tao.Analysis2.Chapter08
