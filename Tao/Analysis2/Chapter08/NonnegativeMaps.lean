import Tao.Analysis2.Chapter07.MeasurableLimits

/-! Nonnegative extended values are embedded in the extended real
line. Closed superlevel sets are recovered by countable intersection
as in Exercise 7.5.4. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ≥0∞}

abbrev NonnegativeMeasurable (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ≥0∞) :=
  ExtendedMeasurable Ω (fun x => (f x : EReal))

theorem closedSuperlevel (hf : NonnegativeMeasurable Ω f) (a : ℝ) :
    Lebesgue {x ∈ Ω | ENNReal.ofReal a ≤ f x} := by
  let E (q : {q : ℚ // (q:ℝ) < a}) :=
    Ω ∩ (fun x => (f x:EReal)) ⁻¹' Ioi ((q.val : ℝ) : EReal)
  have he : {x ∈ Ω | ENNReal.ofReal a ≤ f x} = ⋂ q, E q := by
    ext x
    rw [mem_iInter]
    constructor
    · rintro ⟨hx,ht⟩ q
      have hb := EReal.coe_ennreal_le_coe_ennreal_iff.mpr ht
      rw [EReal.coe_ennreal_ofReal,EReal.coe_strictMono.monotone.map_max,EReal.coe_zero] at hb
      exact ⟨hx,(EReal.coe_lt_coe_iff.mpr q.property).trans_le ((le_max_left _ _).trans hb)⟩
    · intro hx
      obtain ⟨q,hq⟩ := exists_rat_lt a
      refine ⟨(hx ⟨q,hq⟩).1,?_⟩
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff,EReal.coe_ennreal_ofReal,EReal.coe_strictMono.monotone.map_max,EReal.coe_zero]
      refine max_le (le_of_not_gt ?_) (EReal.coe_ennreal_nonneg _)
      intro hlt
      obtain ⟨r,hr,hr'⟩ := EReal.exists_rat_btwn_of_lt hlt
      exact hr.not_ge (le_of_lt (hx ⟨r,EReal.coe_lt_coe_iff.mp hr'⟩).2)
  rw [he]
  exact (lemma_7_4_9 (E := E) fun q => hf q.val).2

theorem nonnegativeDomain (hf : NonnegativeMeasurable Ω f) : Lebesgue Ω := by
  simpa using closedSuperlevel hf 0

end

end Tao.Analysis2.Chapter08
