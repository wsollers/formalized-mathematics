import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Convergence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
variable {E : Set X} {p : X} {f : X → Y} {q : Y}

def definition_4_1 (E : Set X) (f : X → Y) (p : X) (q : Y) : Prop :=
  definition_2_18b E p ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E,
    0 < dist x p → dist x p < δ → dist (f x) q < ε
abbrev PuncturedMetricLimit := @definition_4_1

theorem helper_punctured_iff :
    definition_4_1 E f p q ↔ definition_2_18b E p ∧ Tendsto f (𝓝[E \ {p}] p) (𝓝 q) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_sdiff, mem_singleton_iff, dist_pos, and_imp, definition_4_1]
abbrev PuncturedLimitFilterCriterion := @helper_punctured_iff

theorem theorem_4_2 (hp : definition_2_18b E p) :
    definition_4_1 E f p q ↔ ∀ u : ℕ → X, (∀ n, u n ∈ E ∧ u n ≠ p) →
      definition_3_1 u p → definition_3_1 (f ∘ u) q := by
  simp only [helper_punctured_iff, hp, true_and, helper_limit_iff]
  constructor
  · exact fun h u hu ht => h.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
  rw [tendsto_iff_seq_tendsto]
  intro h u hu
  obtain ⟨ht, he⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  apply (tendsto_add_atTop_iff_nat N).mp
  exact h (fun n => u (n + N)) (fun n => hN _ (Nat.le_add_left N n))
    (ht.comp (tendsto_add_atTop_nat N))
abbrev SequentialCriterionForLimits := @theorem_4_2

theorem limit_unique {r : Y} (h : definition_4_1 E f p q) (k : definition_4_1 E f p r) :
    q = r := by
  haveI := accPt_principal_iff_nhdsWithin.mp ((helper_limit_point_iff E p).mp h.1)
  exact tendsto_nhds_unique (helper_punctured_iff.mp h).2 (helper_punctured_iff.mp k).2
abbrev FunctionLimitUnique := @limit_unique

omit [MetricSpace X] in
theorem definition_4_3 (f g : X → ℂ) (x : X) (a : ℂ) :
    (f + g) x = f x + g x ∧ (f - g) x = f x - g x ∧ (f * g) x = f x * g x ∧
    (g x ≠ 0 → (f / g) x = f x / g x) ∧ Function.const X a x = a :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩
abbrev PointwiseFunctionOperations := @definition_4_3

omit [MetricSpace X] in
theorem definition_4_3_order (f g : X → ℝ) : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl
abbrev PointwiseRealOrder := @definition_4_3_order

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def definition_4_3_dot (u v : X → V) : X → ℝ := fun x => inner ℝ (u x) (v x)
noncomputable abbrev PointwiseScalarProduct := @definition_4_3_dot

omit [MetricSpace X] in
theorem definition_4_3_vector (u v : X → V) (a : X → ℝ) (x : X) :
    (u + v) x = u x + v x ∧ (a • u) x = a x • u x := ⟨rfl, rfl⟩
abbrev PointwiseVectorOperations := @definition_4_3_vector

theorem theorem_4_4 {f g : X → ℂ} {a b : ℂ}
    (h : definition_4_1 E f p a) (k : definition_4_1 E g p b) :
    definition_4_1 E (f + g) p (a + b) ∧ definition_4_1 E (f * g) p (a * b) ∧
    (b ≠ 0 → definition_4_1 E (f / g) p (a / b) ∧ ∀ᶠ x in 𝓝[E \ {p}] p, g x ≠ 0) := by
  simp only [helper_punctured_iff] at *
  exact ⟨⟨h.1, h.2.add k.2⟩, ⟨h.1, h.2.mul k.2⟩, fun hb =>
    ⟨⟨h.1, h.2.div k.2 hb⟩, k.2.eventually_ne hb⟩⟩
abbrev AlgebraOfFunctionLimits := @theorem_4_4

theorem vector_limits {u v : X → V} {a b : V}
    (h : definition_4_1 E u p a) (k : definition_4_1 E v p b) :
    definition_4_1 E (u + v) p (a + b) ∧
    definition_4_1 E (definition_4_3_dot u v) p (inner ℝ a b) := by
  simp only [helper_punctured_iff] at *
  exact ⟨⟨h.1, h.2.add k.2⟩, ⟨h.1, h.2.inner k.2⟩⟩
abbrev VectorFunctionLimits := @vector_limits

def definition_4_5 (E : Set X) (f : X → Y) (p : X) : Prop :=
  p ∈ E ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, dist x p < δ → dist (f x) (f p) < ε
abbrev MetricContinuityAtPoint := @definition_4_5

theorem helper_continuity_iff :
    definition_4_5 E f p ↔ p ∈ E ∧ ContinuousWithinAt f E p := by
  rw [Metric.continuousWithinAt_iff]
  rfl
abbrev WithinContinuityAtMember := @helper_continuity_iff

theorem definition_4_5_on : (∀ p ∈ E, definition_4_5 E f p) ↔ ContinuousOn f E :=
  ⟨fun h x hx => (helper_continuity_iff.mp (h x hx)).2,
   fun h x hx => helper_continuity_iff.mpr ⟨hx, h x hx⟩⟩
abbrev ContinuousOnByPointwiseContinuity := @definition_4_5_on

theorem definition_4_5_isolated (hp : p ∈ E) (hi : ¬definition_2_18b E p) :
    definition_4_5 E f p :=
  helper_continuity_iff.mpr ⟨hp, continuousWithinAt_of_not_accPt
    (mt (helper_limit_point_iff E p).mpr hi)⟩
abbrev AutomaticContinuityAtIsolatedPoint := @definition_4_5_isolated

theorem theorem_4_6 (hp : p ∈ E) (ha : definition_2_18b E p) :
    definition_4_5 E f p ↔ definition_4_1 E f p (f p) := by
  constructor
  · intro h
    refine ⟨ha, fun ε hε => ?_⟩
    obtain ⟨δ, hd, H⟩ := h.2 ε hε
    exact ⟨δ, hd, fun x hx _ => H x hx⟩
  intro h
  refine ⟨hp, fun ε hε => ?_⟩
  obtain ⟨δ, hd, H⟩ := h.2 ε hε
  refine ⟨δ, hd, fun x hx hxp => ?_⟩
  by_cases e : x = p
  · simpa [e] using hε
  exact H x hx (dist_pos.mpr e) hxp
abbrev ContinuityByPuncturedLimit := @theorem_4_6

theorem theorem_4_7 {g : Y → Z} (h : definition_4_5 E f p)
    (k : definition_4_5 (f '' E) g (f p)) : definition_4_5 E (g ∘ f) p := by
  simp only [helper_continuity_iff] at *
  exact ⟨h.1, k.2.comp h.2 (mapsTo_image f E)⟩
abbrev ContinuousCompositionAtPoint := @theorem_4_7

theorem theorem_4_8 : Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s) := continuous_def
abbrev OpenPreimageCriterion := @theorem_4_8

theorem closed_preimage : Continuous f ↔ ∀ s, IsClosed s → IsClosed (f ⁻¹' s) :=
  continuous_iff_isClosed
abbrev ClosedPreimageCriterion := @closed_preimage

omit [MetricSpace X] [MetricSpace Y] in
theorem theorem_4_8_compl (s : Set Y) : f ⁻¹' sᶜ = (f ⁻¹' s)ᶜ := rfl
abbrev PreimageOfComplement := @theorem_4_8_compl

theorem theorem_4_9 {f g : X → ℂ} (h : Continuous f) (k : Continuous g) :
    Continuous (f + g) ∧ Continuous (f * g) ∧ ((∀ x, g x ≠ 0) → Continuous (f / g)) :=
  ⟨h.add k, h.mul k, h.div k⟩
abbrev ContinuousComplexOperations := @theorem_4_9

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
