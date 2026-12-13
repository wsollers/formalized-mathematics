import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSequences
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IsLUB

/-! §7.3.2. The sequential proof of Theorem 7.11 separates repetitions of the
central value before cancelling any difference. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology Filter

variable {f g : ℝ → ℝ} {x a b : ℝ}

theorem example_7_9 (x : ℝ) :
    (fun t : ℝ => (t ^ 3 + 1) ^ 2) = (fun u : ℝ => u ^ 2) ∘ (fun t => t ^ 3 + 1) ∧
    HasDerivAt (fun t : ℝ => t ^ 3 + 1) (3 * x ^ 2) x ∧
    HasDerivAt (fun u : ℝ => u ^ 2) (2 * (x ^ 3 + 1)) (x ^ 3 + 1) ∧
    HasDerivAt (fun t : ℝ => (t ^ 3 + 1) ^ 2) (6 * x ^ 5 + 6 * x ^ 2) x := by
  have hf : HasDerivAt (fun t : ℝ => t ^ 3 + 1) (3 * x ^ 2) x := by
    exact ((hasDerivAt_pow 3 x).add_const (1 : ℝ)).congr_deriv (by norm_num)
  have hg : HasDerivAt (fun u : ℝ => u ^ 2) (2 * (x ^ 3 + 1)) (x ^ 3 + 1) := by
    exact (hasDerivAt_pow 2 (x ^ 3 + 1)).congr_deriv (by norm_num)
  refine ⟨rfl, hf, hg, ?_⟩
  rw [show 6 * x ^ 5 + 6 * x ^ 2 = 2 * (x ^ 3 + 1) * (3 * x ^ 2) by ring]
  exact hg.comp x hf

abbrev SquareAfterCubicBySubstitution := example_7_9

/-- Relative domains retain one-sided derivatives at endpoints. -/
theorem p434_l12 {U V : Set ℝ} (hf : HasDerivWithinAt f a U x)
    (hg : HasDerivWithinAt g b V (f x)) (hUV : MapsTo f U V) :
    HasDerivWithinAt (g ∘ f) (b * a) U x :=
  hg.comp x hf hUV

abbrev ChainRuleAlongMappedDomains := @p434_l12

theorem note_173
    (hr : ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x ∧ f y = f x) :
    ∃ u : ℕ → ℝ, (∀ n, u n ≠ x) ∧ (∀ n, f (u n) = f x) ∧ Tendsto u atTop (𝓝 x) := by
  have hc : x ∈ closure {y | y ≠ x ∧ f y = f x} := by
    apply mem_closure_iff.mpr
    intro U hU hx
    exact hr U (hU.mem_nhds hx)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hc
  exact ⟨u, fun n => (hu n).1, fun n => (hu n).2, ht⟩

abbrev SequenceRepeatingTheCentralValue := @note_173

theorem exercise_7_3_11
    (hr : ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x ∧ f y = f x) :
    ¬ DifferentiableAt ℝ f x ∨ HasDerivAt f 0 x := by
  by_cases hd : DifferentiableAt ℝ f x
  · obtain ⟨u, hn, he, ht⟩ := note_173 hr
    have hu : Tendsto u atTop (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hn⟩
    have h := ((Chapter05.p287_l14 _ _ _).mp hd.hasDerivAt).comp hu
    have hz : deriv f x = 0 := by
      apply tendsto_nhds_unique h
      apply tendsto_nhds_of_eventually_eq
      exact Eventually.of_forall fun n => by
        simp only [Function.comp_apply, he n, sub_self, zero_div]
    exact Or.inr (by simpa only [hz] using hd.hasDerivAt)
  · exact Or.inl hd

abbrev RepeatedLevelExcludesNonzeroDerivative := @exercise_7_3_11

theorem p436_l10 :
    (∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x ∧ f y = f x) ↔
    ∃ u : ℕ → ℝ, Function.Injective u ∧ (∀ n, u n ≠ x) ∧ Tendsto u atTop (𝓝 x) ∧
      ∃ᶠ n in atTop, f (u n) = f x := by
  constructor
  · intro hr
    obtain ⟨u, hn, he, ht⟩ := note_173 hr
    let s := fun n => dist (u n) x
    have hs : Tendsto s atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp ht
    have hglb : IsGLB (range s) 0 :=
      IsGLB.range_of_tendsto (fun _ => dist_nonneg) hs
    have hz : (0 : ℝ) ∉ range s := by
      rintro ⟨n, h⟩
      exact hn n (dist_eq_zero.mp h)
    obtain ⟨v, hv, _, hlim, hvS⟩ :=
      hglb.exists_seq_strictAnti_tendsto_of_notMem hz (range_nonempty s)
    have hpick : ∀ n, ∃ k, s k = v n := hvS
    choose k hk using hpick
    refine ⟨u ∘ k, ?_, fun n => hn (k n), ?_,
      (Eventually.of_forall fun n => he (k n)).frequently⟩
    · intro m n h
      apply hv.injective
      rw [← hk m, ← hk n]
      exact congrArg (fun t => dist t x) h
    · exact tendsto_iff_dist_tendsto_zero.mpr (hlim.congr fun n => (hk n).symm)
  · rintro ⟨u, _, hn, ht, hr⟩ U hU
    obtain ⟨n, he, hu⟩ := (hr.and_eventually (ht.eventually_mem hU)).exists
    exact ⟨u n, hu, hn n, he⟩

abbrev LevelRecursIffDistinctSequenceRepeatsItInfinitelyOften := @p436_l10

/-- Equations (5) and (6), with both textbook denominators nonzero. -/
theorem p435_l28 (g : ℝ → ℝ) {y : ℝ} (hy : y ≠ x) (hne : f y ≠ f x) :
    y - x ≠ 0 ∧ f y - f x ≠ 0 ∧
      (g (f y) - g (f x)) / (y - x) =
        (g (f y) - g (f x)) / (f y - f x) * ((f y - f x) / (y - x)) :=
  ⟨sub_ne_zero.mpr hy, sub_ne_zero.mpr hne, (div_mul_div_cancel₀ (sub_ne_zero.mpr hne)).symm⟩

abbrev FactorCompositeDifferenceQuotient := @p435_l28

theorem p436_l21 (f g : ℝ → ℝ) (x d : ℝ) :
    HasDerivAt (g ∘ f) d x ↔ ∀ u : ℕ → ℝ, Function.Injective u →
      (∀ n, u n ≠ x) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => (g (f (u n)) - g (f x)) / (u n - x)) atTop (𝓝 d) := by
  rw [Chapter05.p287_l14]
  constructor
  · intro h u _ hn ht
    exact h.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hn⟩)
  · intro hall
    let q := fun t => (g (f t) - g (f x)) / (t - x)
    obtain ⟨v, hv, hn, ht⟩ := exists_seq_strictAnti_tendsto x
    have hn' (n : ℕ) : v n ≠ x := (hn n).ne'
    have hx : x ∈ derivedSet ({x}ᶜ : Set ℝ) :=
      (Chapter05.p292_l04 _ _).mpr ⟨v, hn', hn', ht⟩
    have hex : ∃ L : ℝ, Tendsto q (𝓝[({x}ᶜ : Set ℝ) \ {x}] x) (𝓝 L) := by
      by_contra h
      obtain ⟨u, hu, hi, hlim, hbad⟩ := (Chapter05.exercise_5_1_19 hx q).mp h
      exact hbad ⟨d, hall u hi hu hlim⟩
    obtain ⟨L, hL⟩ := hex
    rw [sdiff_eq, inter_self] at hL
    have hv' : Tendsto v atTop (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hn'⟩
    have he := tendsto_nhds_unique (hL.comp hv') (hall v hv.injective hn' ht)
    rw [he] at hL
    exact hL

abbrev CompositeDerivativeByPuncturedSequences := p436_l21

theorem p436_l26 (f g : ℝ → ℝ) (x : ℝ) (u : ℕ → ℝ) (n : ℕ) (hn : u n ≠ x) :
    (f (u n) = f x ∧ (g (f (u n)) - g (f x)) / (u n - x) = 0) ∨
    (f (u n) ≠ f x ∧ (g (f (u n)) - g (f x)) / (u n - x) =
      (g (f (u n)) - g (f x)) / (f (u n) - f x) * ((f (u n) - f x) / (u n - x))) := by
  rcases eq_or_ne (f (u n)) (f x) with h | h
  · exact Or.inl ⟨h, by rw [h, sub_self, zero_div]⟩
  · exact Or.inr ⟨h, (p435_l28 g hn h).2.2⟩

abbrev SequenceQuotientIsZeroOrFactors := p436_l26

theorem p437_l08 {L : Filter ℕ} {u : ℕ → ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b (f x)) (hu : Tendsto u L (𝓝[≠] x))
    (hne : ∀ᶠ n in L, f (u n) ≠ f x) :
    Tendsto (fun n => (g (f (u n)) - g (f x)) / (u n - x)) L (𝓝 (b * a)) := by
  have hv : Tendsto (f ∘ u) L (𝓝[≠] (f x)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hf.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hu).1, hne⟩
  have h₁ := ((Chapter05.p287_l14 _ _ _).mp hg).comp hv
  have h₂ := ((Chapter05.p287_l14 _ _ _).mp hf).comp hu
  refine (h₁.mul h₂).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hu).2, hne] with n hn he
  exact (p435_l28 g (show u n ≠ x from hn) he).2.2.symm

abbrev ChainLimitWhenValuesEventuallyDiffer := @p437_l08

theorem p436_l06 (hf : HasDerivAt f a x) (hg : HasDerivAt g b (f x))
    (hi : StrictMono f) : HasDerivAt (g ∘ f) (b * a) x := by
  apply (p436_l21 _ _ _ _).mpr
  intro u _ hn ht
  have hu : Tendsto u atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hn⟩
  apply p437_l08 hf hg hu
  exact Eventually.of_forall fun n he => hn n (hi.injective he)

abbrev StrictIncreaseJustifiesQuotientCancellation := @p436_l06

theorem p437_l11 (hf : HasDerivAt f a x) (hg : HasDerivAt g b (f x))
    (hr : ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x ∧ f y = f x) :
    a = 0 ∧ HasDerivAt (g ∘ f) 0 x := by
  have hz := (exercise_7_3_11 hr).resolve_left (not_not.mpr hf.differentiableAt)
  refine ⟨hf.unique hz, (p436_l21 _ _ _ _).mpr ?_⟩
  intro u _ hn hu₀
  have hu : Tendsto u atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu₀, Eventually.of_forall hn⟩
  let S := {n | f (u n) ≠ f x}
  have hzero : ∀ n ∉ S, (g (f (u n)) - g (f x)) / (u n - x) = 0 := by
    intro n hnS
    exact ((p436_l26 f g x u n (hn n)).resolve_right fun h => hnS h.1).2
  apply (tendsto_inf_principal_nhds_iff_of_forall_eq
    (f := fun n => (g (f (u n)) - g (f x)) / (u n - x)) (s := S) hzero).mp
  have hne : ∀ᶠ n in (atTop : Filter ℕ) ⊓ 𝓟 S, f (u n) ≠ f x :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hn => hn)
  have ht : Tendsto u ((atTop : Filter ℕ) ⊓ 𝓟 S) (𝓝[≠] x) := hu.mono_left inf_le_left
  simpa only [mul_zero] using p437_l08 hz hg ht hne

abbrev RepeatedLevelForcesZeroCompositeDerivative := @p437_l11

theorem theorem_7_11 {U V : Set ℝ} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 (f x))
    (_hUV : f '' U ⊆ V) (hf : HasDerivWithinAt f a U x)
    (hg : HasDerivWithinAt g b V (f x)) :
    HasDerivAt (g ∘ f) (b * a) x := by
  have h₁ := hf.hasDerivAt hU
  have h₂ := hg.hasDerivAt hV
  by_cases hr : ∀ W ∈ 𝓝 x, ∃ y ∈ W, y ≠ x ∧ f y = f x
  · obtain ⟨ha, hd⟩ := p437_l11 h₁ h₂ hr
    rw [ha, mul_zero]
    exact hd
  · apply (p436_l21 _ _ _ _).mpr
    intro u hi hn ht
    have hu : Tendsto u atTop (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hn⟩
    apply p437_l08 h₁ h₂ hu
    by_contra h
    exact hr (p436_l10.mpr ⟨u, hi, hn, ht, h⟩)

abbrev ChainRuleOnNeighborhoods := @theorem_7_11

theorem chainQuadraticBoundAtZero (hf : f 0 = 0) (hb : ∀ y, |f y| ≤ y ^ 2) :
    HasDerivAt f 0 0 := by
  apply (Chapter05.p287_l14 _ _ _).mpr
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy hd
  have hp := abs_pos.mpr (show y ≠ 0 from hy)
  rw [Real.dist_eq, sub_zero] at hd
  simp only [Real.dist_eq, hf, sub_zero, abs_div]
  rw [div_lt_iff₀ hp]
  calc
    |f y| ≤ y ^ 2 := hb y
    _ = |y| * |y| := by rw [← sq, sq_abs]
    _ < ε * |y| := mul_lt_mul_of_pos_right hd hp

abbrev QuadraticBoundForHorizontalTangent := @chainQuadraticBoundAtZero

end Bruckner.ElementaryRealAnalysis.Chapter07
