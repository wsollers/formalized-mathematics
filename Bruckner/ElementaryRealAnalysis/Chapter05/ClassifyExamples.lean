import Bruckner.ElementaryRealAnalysis.Chapter05.Discontinuities
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionExamples

/-! §5.9.1. Filling a hole with the limiting value is not a discontinuity.
The example and Exercise 5.9.5 use the same two freely assigned values. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

noncomputable section

def example_5_54_f (c₁ c₂ x : ℝ) : ℝ :=
  if x = 1 then c₁ else if x = -1 then c₂ else (x + 1) / (x ^ 2 - 1)

abbrev FilledQuotient := example_5_54_f

private theorem cancelFilledQuotient (c₁ c₂ : ℝ) {y : ℝ} (hy : y ≠ 1) (hn : y ≠ -1) :
    FilledQuotient c₁ c₂ y = (y - 1)⁻¹ := by
  rw [FilledQuotient, example_5_54_f, if_neg hy, if_neg hn,
    show y ^ 2 - 1 = (y + 1) * (y - 1) by ring]
  have h : y + 1 ≠ 0 := by intro he; apply hn; linarith
  exact div_mul_cancel_left₀ h _

private theorem filledLimit (c₁ c₂ x : ℝ) (hx : x ≠ 1) :
    Tendsto (FilledQuotient c₁ c₂) (𝓝[≠] x) (𝓝 ((x - 1)⁻¹)) := by
  have hid : Tendsto (fun y : ℝ => y) (𝓝[≠] x) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : ({-1} : Set ℝ)ᶜ ∈ 𝓝[≠] x :=
    nhdsNE_le_cofinite x (by simp [Filter.mem_cofinite])
  refine ((hid.sub_const 1).inv₀ (sub_ne_zero.mpr hx)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hx), hn] with y h₁ h₂
  exact (cancelFilledQuotient c₁ c₂ h₁ h₂).symm

private theorem filledPole (c₁ c₂ : ℝ) :
    EssentialAt (FilledQuotient c₁ c₂) (Set.univ : Set ℝ) 1 := by
  refine ⟨mem_univ _, Or.inl ?_⟩
  rw [univ_inter]
  rintro ⟨L, hL⟩
  have hid : Tendsto (fun y : ℝ => y) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hL.mul (hid.sub_const 1)
  have hone : Tendsto (fun y => FilledQuotient c₁ c₂ y * (y - 1)) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    have hgt : 1 < y := hy
    dsimp only
    rw [cancelFilledQuotient c₁ c₂ hgt.ne' (by linarith), inv_mul_cancel₀ (sub_ne_zero.mpr hgt.ne')]
  have he := tendsto_nhds_unique h hone
  norm_num at he

private theorem finiteLimitCases {f : ℝ → ℝ} {x L : ℝ}
    (ht : Tendsto f (𝓝[≠] x) (𝓝 L)) :
    (ContinuousAt f x ↔ f x = L) ∧ (RemovableAt f (Set.univ : Set ℝ) x ↔ f x ≠ L) := by
  have hc : ContinuousAt f x ↔ f x = L := by
    rw [continuousAt_iff_punctured_nhds]
    exact ⟨fun h => tendsto_nhds_unique h ht, fun he => by rw [he]; exact ht⟩
  have hd := p353_l06 (mem_univ x) f
  rw [continuousWithinAt_univ, ← compl_eq_univ_sdiff, hc] at hd
  exact ⟨hc, ⟨fun hr => hd.mpr (.inr hr), fun hn =>
    (hd.mp hn).resolve_left (fun h => h ⟨L, ht⟩)⟩⟩

theorem example_5_54 (c₁ c₂ : ℝ) :
    RemovableAt (fun y : ℝ => if y = 0 then 2 else 0) (Set.univ : Set ℝ) 0 ∧
    (∀ x : ℝ, x ≠ 1 → x ≠ -1 → ContinuousAt (FilledQuotient c₁ c₂) x) ∧
    EssentialAt (FilledQuotient c₁ c₂) (Set.univ : Set ℝ) 1 ∧
    Tendsto (FilledQuotient c₁ c₂) (𝓝[≠] (-1)) (𝓝 (-1 / 2)) ∧
    (ContinuousAt (FilledQuotient c₁ c₂) (-1) ↔ c₂ = -1 / 2) ∧
    (RemovableAt (FilledQuotient c₁ c₂) (Set.univ : Set ℝ) (-1) ↔ c₂ ≠ -1 / 2) := by
  have h₀ : Tendsto (fun y : ℝ => if y = 0 then (2 : ℝ) else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy =>
      (if_neg (show y ≠ 0 from hy)).symm)
  have hn : Tendsto (FilledQuotient c₁ c₂) (𝓝[≠] (-1)) (𝓝 (-1 / 2)) := by
    simpa only [show ((-1 : ℝ) - 1)⁻¹ = -1 / 2 by norm_num] using
      filledLimit c₁ c₂ (-1) (by norm_num)
  refine ⟨(finiteLimitCases h₀).2.mpr (by norm_num), ?_, filledPole c₁ c₂, hn, ?_⟩
  · intro x hx hx'
    exact (finiteLimitCases (filledLimit c₁ c₂ x hx)).1.mpr (cancelFilledQuotient _ _ hx hx')
  · have he : FilledQuotient c₁ c₂ (-1) = c₂ := by norm_num [FilledQuotient, example_5_54_f]
    simpa only [he] using finiteLimitCases hn

abbrev SpikeAndFilledRationalFunction := example_5_54

theorem exercise_5_9_5 (c₁ c₂ x : ℝ) :
    (¬ ContinuousAt (FilledQuotient c₁ c₂) x ↔ x = 1 ∨ x = -1 ∧ c₂ ≠ -1 / 2) ∧
    (x = 1 → EssentialAt (FilledQuotient c₁ c₂) (Set.univ : Set ℝ) x) ∧
    (x = -1 → (RemovableAt (FilledQuotient c₁ c₂) (Set.univ : Set ℝ) x ↔ c₂ ≠ -1 / 2)) := by
  obtain ⟨_, hc, hp, _, hn, hr⟩ := example_5_54 c₁ c₂
  refine ⟨?_, by rintro rfl; exact hp, by rintro rfl; exact hr⟩
  constructor
  · intro hd
    by_cases h : x = 1
    · exact .inl h
    have he : x = -1 := by
      by_contra h'
      exact hd (hc x h h')
    subst x
    exact .inr ⟨rfl, fun he => hd (hn.mpr he)⟩
  · rintro (rfl | ⟨rfl, h⟩) hcont
    · exact p354_l06 hp ⟨_, hcont.continuousWithinAt⟩
    · exact h (hn.mp hcont)

abbrev FilledQuotientDiscontinuities := exercise_5_9_5

def example_5_55_f (x : ℝ) : ℝ := if x < 0 then x + 1 else 2 * x - 1

abbrev TwoAffinePieces := example_5_55_f

theorem example_5_55 :
    Tendsto TwoAffinePieces (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto TwoAffinePieces (𝓝[<] 0) (𝓝 1) ∧
    HasSignedJump (Set.univ : Set ℝ) TwoAffinePieces 0 (-2) ∧ ¬ ContinuousAt TwoAffinePieces 0 := by
  have hr : Tendsto TwoAffinePieces (𝓝[>] 0) (𝓝 (-1)) := by
    have h : ContinuousAt (fun y : ℝ => 2 * y - 1) 0 :=
      (continuousAt_const.mul continuousAt_id).sub continuousAt_const
    have ht : Tendsto (fun y : ℝ => 2 * y - 1) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact ht.congr' (eventually_nhdsWithin_of_forall fun _ hy => (if_neg (mem_Ioi.mp hy).not_gt).symm)
  have hl : Tendsto TwoAffinePieces (𝓝[<] 0) (𝓝 1) := by
    have h : ContinuousAt (fun y : ℝ => y + 1) 0 := continuousAt_id.add continuousAt_const
    have ht : Tendsto (fun y : ℝ => y + 1) (𝓝[<] 0) (𝓝 1) := by
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
    exact ht.congr' (eventually_nhdsWithin_of_forall fun _ hy => (if_pos (mem_Iio.mp hy)).symm)
  obtain ⟨hj, hn⟩ := p317_l04 hr hl (by norm_num)
  refine ⟨hr, hl, ?_, fun h => hn ⟨_, continuousAt_iff_punctured_nhds.mp h⟩⟩
  norm_num at hj
  exact hj

abbrev TwoAffinePiecesJumpDownByTwo := example_5_55

end
end Bruckner.ElementaryRealAnalysis.Chapter05
