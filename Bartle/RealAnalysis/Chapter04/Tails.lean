import Bartle.RealAnalysis.Chapter04.Infinite
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! §§4.3.10–14. A domain containing a ray can be represented by an arbitrary extension. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Chapter03
variable {A : Set ℝ} {a L M : ℝ} {f g : ℝ → ℝ}

theorem upperCut {P : ℝ → Prop} (a : ℝ) :
    (∀ᶠ x in atTop, P x) ↔ ∃ K > a, ∀ x > K, P x := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := eventually_atTop.mp h
    exact ⟨max a K + 1,by linarith [le_max_left a K],fun x hx => hK x (by linarith [le_max_right a K])⟩
  · rintro ⟨K,_,h⟩
    exact (eventually_gt_atTop K).mono h

theorem lowerCut {P : ℝ → Prop} (a : ℝ) :
    (∀ᶠ x in atBot, P x) ↔ ∃ K < a, ∀ x < K, P x := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := eventually_atBot.mp h
    exact ⟨min a K - 1,by linarith [min_le_left a K],fun x hx => hK x (by linarith [min_le_right a K])⟩
  · rintro ⟨K,_,h⟩
    exact (eventually_lt_atBot K).mono h

theorem definition_4_3_10 (_s : Ioi a ⊆ A) : Tendsto f atTop (𝓝 L) ↔
    ∀ ε > 0, ∃ K > a, ∀ x > K, |f x-L| < ε := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,upperCut a]

theorem p127_l62 (_s : Iio a ⊆ A) : Tendsto f atBot (𝓝 L) ↔
    ∀ ε > 0, ∃ K < a, ∀ x < K, |f x-L| < ε := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,lowerCut a]

theorem p128_l15 :
    (Tendsto f atTop (𝓝 L) → Tendsto f atTop (𝓝 M) → L = M) ∧
    (Tendsto f atBot (𝓝 L) → Tendsto f atBot (𝓝 M) → L = M) :=
  ⟨fun h k => tendsto_nhds_unique h k,fun h k => tendsto_nhds_unique h k⟩

theorem tailCriterion {D T : Filter ℝ} [D.IsCountablyGenerated] (s : A ∈ D) :
    Tendsto f D T ↔ ∀ u : SeqR, (∀ n ≥ 1, u n ∈ A) → Tendsto u atTop D →
      Tendsto (f ∘ u) atTop T := by
  refine ⟨fun h _ _ t => h.comp t,fun h => tendsto_iff_seq_tendsto.mpr ?_⟩
  intro u t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually s)
  apply (tendsto_add_atTop_iff_nat N).mp
  exact h (u ∘ fun n => n+N) (fun n _ => hN _ (by omega : N ≤ n+N))
    (t.comp (tendsto_add_atTop_nat N))

theorem theorem_4_3_11 (s : Ioi a ⊆ A) : Tendsto f atTop (𝓝 L) ↔
    ∀ u : SeqR, (∀ n ≥ 1, u n ∈ A ∩ Ioi a) → Tendsto u atTop atTop → Lim (f ∘ u) L :=
  tailCriterion ((eventually_gt_atTop a).mono fun _ h => ⟨s h,h⟩)

theorem p128_l26 (s : Iio a ⊆ A) : Tendsto f atBot (𝓝 L) ↔
    ∀ u : SeqR, (∀ n ≥ 1, u n ∈ A ∩ Iio a) → Tendsto u atTop atBot → Lim (f ∘ u) L :=
  tailCriterion ((eventually_lt_atBot a).mono fun _ h => ⟨s h,h⟩)

theorem example_4_3_12_a : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => 1/x) atBot (𝓝 0) := by
  simp only [one_div]
  exact ⟨tendsto_inv_atTop_zero,tendsto_inv_atBot_zero⟩

theorem p128_l36 {x : ℝ} (hx : 1 ≤ x) : 0 ≤ 1/x^2 ∧ 1/x^2 ≤ 1/x :=
  ⟨by positivity,one_div_le_one_div_of_le (by linarith) (by nlinarith)⟩

theorem example_4_3_12_b : Tendsto (fun x : ℝ => 1/x^2) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => 1/x^2) atBot (𝓝 0) := by
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0)
      tendsto_const_nhds example_4_3_12_a.1
      ((eventually_ge_atTop 1).mono fun _ h => (p128_l36 h).1)
      ((eventually_ge_atTop 1).mono fun _ h => (p128_l36 h).2)
  · simpa [div_pow] using example_4_3_12_a.2.pow 2

theorem definition_4_3_13 (_s : Ioi a ⊆ A) (_ha : a ∈ A) :
    (Tendsto f atTop atTop ↔ ∀ b, ∃ K > a, ∀ x > K, b < f x) ∧
    (Tendsto f atTop atBot ↔ ∀ b, ∃ K > a, ∀ x > K, f x < b) := by
  constructor <;> simp only [aboveAll,belowAll,upperCut a]

theorem p128_l41 (_s : Iio a ⊆ A) :
    (Tendsto f atBot atTop ↔ ∀ b, ∃ K < a, ∀ x < K, b < f x) ∧
    (Tendsto f atBot atBot ↔ ∀ b, ∃ K < a, ∀ x < K, f x < b) := by
  constructor <;> simp only [aboveAll,belowAll,lowerCut a]

theorem theorem_4_3_14 (_s : Ioi a ⊆ A) :
    (Tendsto f atTop atTop ↔ ∀ u : SeqR, (∀ n ≥ 1, a < u n) → Tendsto u atTop atTop →
      Tendsto (f ∘ u) atTop atTop) ∧
    (Tendsto f atTop atBot ↔ ∀ u : SeqR, (∀ n ≥ 1, a < u n) → Tendsto u atTop atTop →
      Tendsto (f ∘ u) atTop atBot) :=
  ⟨tailCriterion (A := Ioi a) (eventually_gt_atTop a),
    tailCriterion (A := Ioi a) (eventually_gt_atTop a)⟩

theorem exercise_4_3_6 (s : Ioi a ⊆ A) : Tendsto f atTop (𝓝 L) ↔
    ∀ u : SeqR, (∀ n ≥ 1, u n ∈ A ∩ Ioi a) → Tendsto u atTop atTop → Lim (f ∘ u) L :=
  theorem_4_3_11 s

theorem exercise_4_3_7 (p : Tendsto f atTop (𝓝 L)) (q : Tendsto g atTop (𝓝 M))
    (e : ∀ x > a, f x ≤ g x) : L ≤ M :=
  le_of_tendsto_of_tendsto p q ((eventually_gt_atTop a).mono e)

theorem hint_4_3_8 {ε K : ℝ} (hk : 0 < K) :
    (∀ x > K, |f x-L| < ε) ↔ ∀ z : ℝ, 0 < z → z < 1/K → |f (1/z)-L| < ε := by
  constructor
  · intro h z hz e
    exact h _ ((lt_one_div hk hz).mpr e)
  · intro h x hx
    simpa using h (1/x) (one_div_pos.mpr (hk.trans hx)) (one_div_lt_one_div_of_lt hk hx)

theorem exercise_4_3_8 : Tendsto f atTop (𝓝 L) ↔
    Tendsto (fun x => f (1/x)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  constructor
  · intro t; exact t.comp example_4_3_9_a.1
  · intro t
    simpa [Function.comp_def,one_div] using t.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

theorem hint_4_3_9 (p : Tendsto (fun x => x*f x) atTop (𝓝 L)) :
    ∃ b > max a 0, ∀ x > b, |x*f x-L| < 1 ∧ |f x| < (|L|+1)/x := by
  obtain ⟨b,hb,B⟩ := (definition_4_3_10 (subset_univ (Ioi (max a 0)))).mp p 1 zero_lt_one
  refine ⟨b,hb,fun x hx => ⟨B x hx,?_⟩⟩
  have hp : 0 < x := (le_max_right a 0).trans_lt (hb.trans hx)
  have e := abs_add_le (x*f x-L) L
  rw [sub_add_cancel,abs_mul,abs_of_pos hp] at e
  rw [lt_div_iff₀ hp,mul_comm]
  linarith [B x hx]

theorem exercise_4_3_9 (a : ℝ) (p : Tendsto (fun x => x*f x) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  apply (p.div_atTop (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).congr'
  filter_upwards [eventually_gt_atTop (max a 0)] with x hx
  exact mul_div_cancel_left₀ _ ((le_max_right a 0).trans_lt hx).ne'

theorem exercise_4_3_10 (s : Ioi a ⊆ A) :
    (Tendsto f atTop atTop ↔ ∀ u : SeqR, (∀ n ≥ 1, a < u n) → Tendsto u atTop atTop →
      Tendsto (f ∘ u) atTop atTop) ∧
    (Tendsto f atTop atBot ↔ ∀ u : SeqR, (∀ n ≥ 1, a < u n) → Tendsto u atTop atTop →
      Tendsto (f ∘ u) atTop atBot) := theorem_4_3_14 s

theorem hint_4_3_13 {ε K H : ℝ} (p : ∀ x > K, |f x-L| < ε)
    (q : ∀ y > H, K < g y) : ∀ y > H, |(f ∘ g) y-L| < ε := fun y h => p _ (q y h)

theorem exercise_4_3_13 (a : ℝ) (p : Tendsto f atTop (𝓝 L)) (q : Tendsto g atTop atTop) :
    (∀ᶠ x in atTop, a < x ∧ a < g x) ∧ Tendsto (f ∘ g) atTop (𝓝 L) :=
  ⟨(eventually_gt_atTop a).and (q.eventually (eventually_gt_atTop a)),p.comp q⟩

abbrev FiniteAtPositiveInfinity := @definition_4_3_10
abbrev FiniteAtNegativeInfinity := @p127_l62
abbrev UniqueTailLimits := @p128_l15
abbrev PositiveTailCriterion := @theorem_4_3_11
abbrev NegativeTailCriterion := @p128_l26
abbrev ReciprocalAtBothEnds := @example_4_3_12_a
abbrev InverseSquareComparison := @p128_l36
abbrev InverseSquareAtBothEnds := @example_4_3_12_b
abbrev InfiniteAtPositiveInfinity := @definition_4_3_13
abbrev InfiniteAtNegativeInfinity := @p128_l41
abbrev ProperTailCriterion := @theorem_4_3_14
abbrev ProvePositiveTailCriterion := @exercise_4_3_6
abbrev TailOrder := @exercise_4_3_7
abbrev ReciprocalCutoffs := @hint_4_3_8
abbrev InvertTail := @exercise_4_3_8
abbrev ProductTailEstimate := @hint_4_3_9
abbrev FiniteWeightedTail := @exercise_4_3_9
abbrev ProveProperTailCriterion := @exercise_4_3_10
abbrev CompositionCutoffs := @hint_4_3_13
abbrev TailComposition := @exercise_4_3_13

end
end Bartle.RealAnalysis.Chapter04
