import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexExercisesPeaks
import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexProblems
import Mathlib.Order.LiminfLimsup

/-! Problem 7.13.9 (PDF 495, printed 473) and Note 219 (PDF 505, printed 483).
The printed reference to 7.10.14 concerns inflection points. The affine-tilt
criterion is 7.10.12. The quadratic barrier here, unlike the private one in
Chapter04.CosineUniqueness, needs neither evenness nor a finite limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

noncomputable section

variable {I : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}

abbrev p495_l07 (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun h : ℝ => (↑(((f (x + h) + f (x - h) - 2 * f x) / h ^ 2) : ℝ) : EReal)) (𝓝[≠] 0)

abbrev UpperSymmetricSecondQuotient := p495_l07

private theorem symmetricSteps {P : ℝ → Prop} (hP : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, P (x + h) ∧ P (x - h) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun h : ℝ => x + h) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add ht
  have hm : Tendsto (fun h : ℝ => x - h) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub ht
  exact (hp.eventually hP).and (hm.eventually hP)

/-- At a local maximum the two perturbed increments are nonpositive.
The affine terms cancel, leaving a uniform upper bound of `-2c`. -/
theorem note_219 (h : 0 ≤ UpperSymmetricSecondQuotient f x) {c : ℝ}
    (hc : 0 < c) (a b : ℝ) :
    ¬ IsLocalMax (fun z => f z + c * z ^ 2 + a * z + b) x := by
  intro hmax
  let H (z : ℝ) := f z + c * z ^ 2 + a * z + b
  have he := symmetricSteps (x := x) (P := fun z => H z ≤ H x) hmax
  have hb : UpperSymmetricSecondQuotient f x ≤ (↑(-2 * c) : EReal) := by
    unfold UpperSymmetricSecondQuotient p495_l07
    refine limsup_le_of_le (h := ?_)
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht₀
    change t ≠ 0 at ht₀
    apply EReal.coe_le_coe_iff.mpr
    apply (div_le_iff₀ (sq_pos_of_ne_zero ht₀)).mpr
    dsimp only [H] at ht
    linarith only [ht.1, ht.2]
  linarith only [hc, EReal.coe_nonneg.mp (h.trans hb)]

abbrev PositiveQuadraticAndAffineTiltHasNoPeak := @note_219

theorem note_219_convex {a b : ℝ} (hf : ContinuousOn f (Ioo a b))
    (h : ∀ x ∈ Ioo a b, 0 ≤ UpperSymmetricSecondQuotient f x) {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ioo a b) (fun z => f z + c * z ^ 2) := by
  have hF : ContinuousOn (fun z => f z + c * z ^ 2) (Ioo a b) :=
    hf.add (show Continuous (fun z : ℝ => c * z ^ 2) by fun_prop).continuousOn
  apply (exercise_7_10_12 hF).mpr
  rintro ⟨u, v, z, hz, hpeak⟩
  exact note_219 (h z hz) hc u v (strictLocalMaximum_isLocalMax hpeak)

abbrev PositiveQuadraticPerturbationIsConvex := @note_219_convex

-- Restrict only the affine-tilt argument to a bounded open subinterval.
private theorem commonOpenInterval (ho : IsOpen I) (hI : I.OrdConnected)
    (hx : x ∈ I) (hy : y ∈ I) :
    ∃ a b, Ioo a b ⊆ I ∧ x ∈ Ioo a b ∧ y ∈ Ioo a b := by
  have hends : min x y ∈ I ∧ max x y ∈ I := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨hx, hy⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨hy, hx⟩
  have hl : ∀ᶠ t in 𝓝[<] (min x y), t ∈ I :=
    (ho.eventually_mem hends.1).filter_mono nhdsWithin_le_nhds
  have hr : ∀ᶠ t in 𝓝[>] (max x y), t ∈ I :=
    (ho.eventually_mem hends.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hal⟩ := (hl.and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb, hbr⟩ := (hr.and eventually_mem_nhdsWithin).exists
  have h₁ := lt_min_iff.mp (show a < min x y from hal)
  have h₂ := max_lt_iff.mp (show max x y < b from hbr)
  exact ⟨a, b, Ioo_subset_Icc_self.trans (hI.out ha hb), ⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

theorem exercise_7_13_9 (ho : IsOpen I) (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, 0 ≤ UpperSymmetricSecondQuotient f x := by
  rw [exercise_7_13_7 ho hI hf]
  constructor
  · intro hm x hx
    unfold UpperSymmetricSecondQuotient p495_l07
    apply le_limsup_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [symmetricSteps (ho.eventually_mem hx)] with h hh
    have hu := hm (x + h) hh.1 (x - h) hh.2
    rw [show (x + h + (x - h)) / 2 = x by ring] at hu
    exact EReal.coe_nonneg.mpr (div_nonneg (by linarith only [hu]) (sq_nonneg h))
  · intro h x hx y hy
    obtain ⟨a, b, hsub, hx', hy'⟩ := commonOpenInterval ho hI hx hy
    have ht : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl (z : ℝ) : Tendsto (fun c => f z + c * z ^ 2) (𝓝[>] 0) (𝓝 (f z)) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := f z)).add (ht.mul_const (z ^ 2))
    refine le_of_tendsto_of_tendsto (hl ((x + y) / 2)) (((hl x).add (hl y)).div_const 2) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    change 0 < c at hc
    have hcv := note_219_convex (hf.mono hsub) (fun z hz => h z (hsub hz)) hc
    exact (exercise_7_13_7 isOpen_Ioo ordConnected_Ioo (hcv.continuousOn isOpen_Ioo)).mp
      hcv x hx' y hy'

abbrev ConvexIffNonnegativeUpperSymmetricSecondQuotient := @exercise_7_13_9

end

end Bruckner.ElementaryRealAnalysis.Chapter07
