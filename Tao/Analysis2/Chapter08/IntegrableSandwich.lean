import Tao.Analysis2.Chapter08.RealRepresentatives

/-! The two transfer principles in Lemma 8.3.6. A measurable
function between integrable bounds is integrable. Real functions
may also be changed freely on a null set as in Exercise 7.5.5. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f g l u : Coordinates n → ℝ}

theorem measurableNullTransfer {A : Set (Coordinates n)} (hf : MeasurableOnDomain Ω f)
    (hz : outer A = 0) (h : EqOn f g (Ω \ A)) : MeasurableOnDomain Ω g := by
  intro V hv
  let G := Ω ∩ g ⁻¹' V
  have he : G = ((Ω ∩ f ⁻¹' V) \ A) ∪ (G ∩ A) := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx]
    by_cases hy : x ∈ Ω
    · simp [G,hx,hy,h (show x ∈ Ω \ A from ⟨hy,hx⟩)]
    · simp [G,hy]
  have ht : outer (G ∩ A) = 0 :=
    le_antisymm ((lemma_7_2_5_vii inter_subset_right).trans_eq hz) bot_le
  change Lebesgue G
  rw [he]
  exact (lemma_7_4_4_c (measurableDifference (hf V hv) (lemma_7_4_4_f hz))
    (lemma_7_4_4_f ht)).2

theorem p196_l20 (hf : RealIntegrable Ω f) (h : AlmostEvery Ω (fun x => f x = g x)) :
    RealIntegrable Ω g ∧ realIntegral Ω g = realIntegral Ω f := by
  let A := {x ∈ Ω | f x ≠ g x}
  have he : EqOn f g (Ω \ A) := fun _ hx => Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩
  refine ⟨realCriterion.mpr ⟨measurableNullTransfer (realMeasurable hf) h he,?_⟩,
    (proposition_8_3_3_d hf.domain h).symm⟩
  have he' : EqOn (fun x => ENNReal.ofReal |f x|) (fun x => ENNReal.ofReal |g x|) (Ω \ A) :=
    fun _ hx => congrArg (fun r : ℝ => ENNReal.ofReal |r|) (he hx)
  rw [← remark_8_2_7 hf.domain h he']
  exact (realCriterion.mp hf).2

abbrev IntegrabilityAcrossNullSet := @p196_l20

variable [NeZero n]

theorem p195_l54 (hl : RealIntegrable Ω l) (hu : RealIntegrable Ω u)
    (hf : MeasurableOnDomain Ω f) (hb : ∀ x ∈ Ω, l x ≤ f x ∧ f x ≤ u x) :
    RealIntegrable Ω f := by
  let L := magnitude (fun x => (l x:EReal))
  let U := magnitude (fun x => (u x:EReal))
  have hm : NonnegativeMeasurable Ω L := (p192_l46 hl.domain hl.measurable).2.2
  have hn : NonnegativeMeasurable Ω U := (p192_l46 hu.domain hu.measurable).2.2
  have h (x) (hx : x ∈ Ω) : ENNReal.ofReal |f x| ≤ L x + U x := by
    have he : |f x| ≤ |l x| + |u x| := by
      rw [abs_le]
      exact ⟨by linarith [(hb x hx).1,neg_le_abs (l x),abs_nonneg (u x)],
        by linarith [(hb x hx).2,le_abs_self (u x),abs_nonneg (l x)]⟩
    exact (ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le
  refine realCriterion.mpr ⟨hf,(proposition_8_2_6_c h).trans_lt ?_⟩
  rw [lemma_8_2_10 hm hn]
  exact ENNReal.add_lt_top.mpr ⟨hl.finite,hu.finite⟩

abbrev IntegrabilityBetweenBounds := @p195_l54

end

end Tao.Analysis2.Chapter08
