import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.InfiniteLimits
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem exercise_4_1 : ∃ f : ℝ → ℝ, (∀ x, Tendsto (fun h => f (x+h) - f (x-h))
    (𝓝[≠] 0) (𝓝 0)) ∧ ¬Continuous f := by
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨f, fun x => ?_, fun hc => ?_⟩
  · apply tendsto_const_nhds.congr'
    by_cases hx : x = 0
    · exact Eventually.of_forall fun h => by simp [hx, f]
    have hp : Tendsto (fun h => x + h) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
      simpa using! (continuous_const.add continuous_id : Continuous (fun h => x + h)).continuousWithinAt
        (s := {0}ᶜ) (x := 0) |>.tendsto
    have hm : Tendsto (fun h => x - h) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
      simpa using! (continuous_const.sub continuous_id : Continuous (fun h => x - h)).continuousWithinAt
        (s := {0}ᶜ) (x := 0) |>.tendsto
    filter_upwards [hp.eventually_ne hx, hm.eventually_ne hx] with h h₁ h₂
    simp [f, h₁, h₂]
  have h : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_neg (show y ≠ 0 from hy)).symm
  have e := tendsto_nhds_unique h ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  norm_num [f] at e
abbrev SymmetricDifferenceCounterexample := @exercise_4_1

theorem exercise_4_2 {f : X → Y} (hf : Continuous f) (E : Set X) :
    f '' closure E ⊆ closure (f '' E) := image_closure_subset_closure_image hf
abbrev ImageOfClosure := @exercise_4_2

theorem exercise_4_2_strict : Continuous Real.exp ∧
    Real.exp '' closure univ ⊂ closure (Real.exp '' univ) := by
  refine ⟨Real.continuous_exp, exercise_4_2 Real.continuous_exp _, ?_⟩
  rw [closure_univ, image_univ, Real.range_exp, closure_Ioi]
  exact fun h => lt_irrefl (0 : ℝ) (h (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici))
abbrev ExponentialImageIsNotClosed := @exercise_4_2_strict

theorem exercise_4_3 {f : X → ℝ} (hf : Continuous f) :
    IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
abbrev ClosedZeroSet := @exercise_4_3

theorem exercise_4_4 {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    {E : Set X} (hd : Dense E) :
    range f ⊆ closure (f '' E) ∧ (EqOn f g E → f = g) := by
  constructor
  · simpa [hd.closure_eq] using exercise_4_2 hf E
  intro h
  exact funext fun x => closure_minimal (show E ⊆ {x | f x = g x} from fun _ hx => h hx)
    (isClosed_eq hf hg) (hd x)
abbrev DenseImageAndUniqueness := @exercise_4_4

theorem exercise_4_5 {E : Set X} (he : IsClosed E) {f : E → ℝ} (hf : Continuous f) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x : E, g x = f x := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq he (⟨f, hf⟩ : C(E, ℝ))
  exact ⟨g, g.continuous, fun x => DFunLike.congr_fun hg x⟩
abbrev ContinuousExtensionFromClosedSets := @exercise_4_5

theorem exercise_4_5_vector {E : Set X} (he : IsClosed E) {k : ℕ}
    {f : E → EuclideanSpace ℝ (Fin k)} (hf : Continuous f) :
    ∃ g : X → EuclideanSpace ℝ (Fin k), Continuous g ∧ ∀ x : E, g x = f x := by
  choose g hg h using fun i => exercise_4_5 he ((theorem_4_10 f).mp hf i)
  refine ⟨fun x => WithLp.toLp 2 (fun i => g i x), (theorem_4_10 _).mpr hg, fun x => ?_⟩
  ext i
  exact h i x
abbrev ContinuousVectorExtensionFromClosedSets := @exercise_4_5_vector

theorem exercise_4_5_failure :
    ¬IsClosed (Ioi (0 : ℝ)) ∧ ContinuousOn example_4_27d (Ioi 0) ∧
    ¬∃ g, Continuous g ∧ EqOn g example_4_27d (Ioi 0) := by
  refine ⟨fun h => ?_, fun _ hx => (example_4_27d_away (ne_of_gt hx)).continuousWithinAt, ?_⟩
  · have e := h.closure_eq
    rw [closure_Ioi] at e
    exact lt_irrefl (0 : ℝ) (show (0 : ℝ) ∈ Ioi 0 from e ▸ (self_mem_Ici : (0 : ℝ) ∈ Ici 0))
  rintro ⟨g, hg, he⟩
  exact example_4_27d_sides.1 ⟨_, ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun _ h => he h)⟩
abbrev OpenRayWithoutContinuousExtension := @exercise_4_5_failure

omit [MetricSpace X] [MetricSpace Y] in
def exercise_4_6_graph (f : X → Y) : Set (X × Y) := range (fun x => (x, f x))
abbrev GraphOfMapping := @exercise_4_6_graph

theorem exercise_4_6 [CompactSpace X] (f : X → Y) :
    Continuous f ↔ IsCompact (exercise_4_6_graph f) := by
  constructor
  · exact fun hf => isCompact_range (continuous_id.prodMk hf)
  intro h
  apply continuous_iff_isClosed.mpr
  intro s hs
  have he : f ⁻¹' s = Prod.fst '' (exercise_4_6_graph f ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · exact fun hx => ⟨(x, f x), ⟨⟨x, rfl⟩, hx⟩, rfl⟩
    rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, rfl⟩
    exact hy
  rw [he]
  exact ((h.inter_right (hs.preimage continuous_snd)).image continuous_fst).isClosed
abbrev CompactGraphCriterion := @exercise_4_6

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
