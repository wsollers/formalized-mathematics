import Bruckner.ElementaryRealAnalysis.Chapter02.CountableCardinality
import Bruckner.ElementaryRealAnalysis.Chapter06.UniformBoundsExercises
import Bruckner.ElementaryRealAnalysis.Chapter13.Category
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §§13.14–13.14.1. The crossing point can be an endpoint; the inequalities
are weak. The book's positive integer `n` is indexed here by `n + 1`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set
open scoped Topology

abbrev p936_l20 := @Chapter06.theorem_6_13
abbrev PointwiseBoundGivesUniformIntervalBound := @p936_l20

abbrev p936_l21 := @Chapter06.exercise_6_4_7
abbrev PointwiseConvergenceGivesUniformUnitTailOnAnInterval := @p936_l21

abbrev p936_l22 := @exercise_13_13_17
abbrev CompleteNonemptySpacesWithoutIsolatedPointsAreUncountable := @p936_l22

theorem p936_l24 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {P : X → Prop} (hp : ∀ᶠ x in residual X, P x) : Dense {x | P x} ∧ ∃ x, P x :=
  ⟨dense_of_mem_residual hp, (dense_of_mem_residual (s := {x | P x}) hp).nonempty⟩

abbrev ExistenceFromResiduality := @p936_l24

theorem p937_l04 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {S : Set X} (h : IsMeagre S) : Sᶜ ∈ residual X ∧ Dense Sᶜ ∧ Sᶜ.Nonempty :=
  ⟨h, dense_of_mem_residual h, (dense_of_mem_residual (s := Sᶜ) h).nonempty⟩

abbrev AbundanceAfterRemovingAMeagreSet := @p937_l04

theorem p936_l28 :
    {x : ℝ | Chapter02.AlgebraicReal x}.Countable ∧
    {x : ℝ | Chapter02.TranscendentalReal x} ∈ residual ℝ ∧
    Dense {x : ℝ | Chapter02.TranscendentalReal x} ∧ ∃ x : ℝ, Chapter02.TranscendentalReal x := by
  have hc := Chapter02.exercise_2_3_10
  have hm : IsMeagre {x : ℝ | Chapter02.AlgebraicReal x} := by
    refine (isMeagre_biUnion hc (f := fun x => {x}) fun x _ =>
      (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton x)).isMeagre).mono ?_
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, rfl⟩
  exact ⟨hc, p937_l04 hm⟩

abbrev CountableAlgebraicsLeaveDenseResidualTranscendentals := p936_l28

variable {a b x m c : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

/-- At a specified point, with the line written in slope-intercept form. -/
def CrossesAt13 (S : Set ℝ) (f : ℝ → ℝ) (x m c : ℝ) : Prop :=
  x ∈ S ∧ f x = m * x + c ∧ ∃ δ > 0,
    ((∀ t ∈ S, t ∈ Icc (x - δ) x → f t ≤ m * t + c) ∧
     (∀ t ∈ S, t ∈ Icc x (x + δ) → m * t + c ≤ f t)) ∨
    ((∀ t ∈ S, t ∈ Icc (x - δ) x → m * t + c ≤ f t) ∧
     (∀ t ∈ S, t ∈ Icc x (x + δ) → f t ≤ m * t + c))

def definition_13_113 (a b : ℝ) (f : ℝ → ℝ) (m c : ℝ) : Prop :=
  ∃ x, CrossesAt13 (Icc a b) f x m c

abbrev LineCrossesGraph := definition_13_113

def p938_l25 (f : ℝ → ℝ) (m : ℝ) (t : ℝ) := f t - m * t

abbrev SubtractLineSlope := p938_l25

theorem p938_l27 (hf : ContinuousOn f S) (m : ℝ) :
    ContinuousOn (SubtractLineSlope f m) S :=
  hf.sub (continuousOn_const.mul continuousOn_id)

abbrev SubtractingALinearFunctionPreservesContinuity := @p938_l27

theorem p938_l28 :
    CrossesAt13 S f x m c ↔ CrossesAt13 S (SubtractLineSlope f m) x 0 c := by
  simp only [CrossesAt13, SubtractLineSlope, p938_l25, zero_mul, zero_add,
    sub_eq_iff_eq_add, sub_le_iff_le_add, le_sub_iff_add_le, add_comm]

abbrev CrossingIffHorizontalCrossingAfterTilting := @p938_l28

/-- The extension is used only with relative filters and points of `[a,b]`. -/
def curveValue13 (g : C(Icc a b, ℝ)) (t : ℝ) :=
  if h : t ∈ Icc a b then g ⟨t, h⟩ else 0

theorem curveValue13_apply (g : C(Icc a b, ℝ)) {t : ℝ} (ht : t ∈ Icc a b) :
    curveValue13 g t = g ⟨t, ht⟩ := dif_pos ht

theorem curveValue13_continuousOn (g : C(Icc a b, ℝ)) :
    ContinuousOn (curveValue13 g) (Icc a b) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have he : (Icc a b).restrict (curveValue13 g) = ⇑g :=
    funext fun t => curveValue13_apply g t.property
  rw [he]
  exact g.continuous

private theorem curveValue13_neg (g : C(Icc a b, ℝ)) :
    curveValue13 (-g) = fun t => -curveValue13 g t := by
  funext t
  by_cases h : t ∈ Icc a b
  · rw [curveValue13_apply _ h, curveValue13_apply _ h] <;> rfl
  simp [curveValue13, h]

def p939_l05 (a b : ℝ) : Set C(Icc a b, ℝ) :=
  {g | ∀ m c, ¬ LineCrossesGraph a b (curveValue13 g) m c}

abbrev NoLineCrossings := p939_l05

def RisingWindow13 (S : Set ℝ) (f : ℝ → ℝ) (x m r : ℝ) : Prop :=
  (∀ t ∈ S, t ∈ Ioo (x - r) x → f t - m * t ≤ f x - m * x) ∧
  (∀ t ∈ S, t ∈ Ioo x (x + r) → f x - m * x ≤ f t - m * t)

theorem crossing_windows13 (hx : x ∈ S) :
    (∃ c, CrossesAt13 S f x m c) ↔
      ∃ r > 0, RisingWindow13 S f x m r ∨
        RisingWindow13 S (fun t => -f t) x (-m) r := by
  constructor
  · rintro ⟨c, _, he, r, hr, ⟨hl, hu⟩ | ⟨hl, hu⟩⟩
    · refine ⟨r, hr, .inl ⟨?_, ?_⟩⟩
      · intro t ht h
        linarith [hl t ht (Ioo_subset_Icc_self h)]
      · intro t ht h
        linarith [hu t ht (Ioo_subset_Icc_self h)]
    · refine ⟨r, hr, .inr ⟨?_, ?_⟩⟩
      · intro t ht h
        linarith [hl t ht (Ioo_subset_Icc_self h)]
      · intro t ht h
        linarith [hu t ht (Ioo_subset_Icc_self h)]
  · rintro ⟨r, hr, h⟩
    refine ⟨f x - m * x, hx, by ring, r / 2, half_pos hr, ?_⟩
    rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · left
      constructor
      · rintro t ht ⟨h₁, h₂⟩
        rcases h₂.eq_or_lt with rfl | h
        · linarith
        linarith [hl t ht ⟨by linarith, h⟩]
      · rintro t ht ⟨h₁, h₂⟩
        rcases h₁.eq_or_lt with rfl | h
        · linarith
        linarith [hu t ht ⟨h, by linarith⟩]
    · right
      constructor
      · rintro t ht ⟨h₁, h₂⟩
        rcases h₂.eq_or_lt with rfl | h
        · linarith
        linarith [hl t ht ⟨by linarith, h⟩]
      · rintro t ht ⟨h₁, h₂⟩
        rcases h₁.eq_or_lt with rfl | h
        · linarith
        linarith [hu t ht ⟨h, by linarith⟩]

def p939_l11 (a b : ℝ) (n : ℕ) : Set C(Icc a b, ℝ) :=
  {g | ∃ m ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ∃ x ∈ Icc a b,
    RisingWindow13 (Icc a b) (curveValue13 g) x m (1 / ((n : ℝ) + 1))}

abbrev BoundedRisingCrossings := p939_l11

private theorem shrink_window13 {r s : ℝ} (h : RisingWindow13 S f x m r) (hs : s ≤ r) :
    RisingWindow13 S f x m s := by
  exact ⟨fun t ht hy => h.1 t ht ⟨by linarith [hy.1], hy.2⟩,
    fun t ht hy => h.2 t ht ⟨hy.1, by linarith [hy.2]⟩⟩

theorem p939_l16 (a b : ℝ) : Monotone (BoundedRisingCrossings a b) := by
  rintro i j hij g ⟨m, ⟨hm, hm'⟩, x, hx, hw⟩
  have h : (i : ℝ) + 1 ≤ (j : ℝ) + 1 :=
    add_le_add (Nat.cast_le.mpr hij) le_rfl
  exact ⟨m, ⟨by linarith, hm'.trans h⟩, x, hx,
    shrink_window13 hw (one_div_le_one_div_of_le (by positivity) h)⟩

abbrev IncreasingFamilyOfBoundedCrossings := p939_l16

def p939_l20 (a b : ℝ) := ⋃ n : ℕ, BoundedRisingCrossings a b n
abbrev RisingCrossings := p939_l20

def p940_l22 (a b : ℝ) : Set C(Icc a b, ℝ) := {g | -g ∈ RisingCrossings a b}
abbrev FallingCrossings := p940_l22

private theorem belongs_rising13 {g : C(Icc a b, ℝ)} {r : ℝ} (hx : x ∈ Icc a b)
    (hr : 0 < r) (hw : RisingWindow13 (Icc a b) (curveValue13 g) x m r) :
    g ∈ RisingCrossings a b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max |m| (1 / r))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hn
  have hm := abs_lt.mp h₁
  refine mem_iUnion.mpr ⟨n, m, ⟨by linarith [hm.1], by linarith [hm.2]⟩, x, hx,
    shrink_window13 hw ?_⟩
  exact ((one_div_lt (by positivity) hr).mpr (by linarith)).le

theorem p939_l08 (g : C(Icc a b, ℝ)) :
    g ∉ NoLineCrossings a b ↔ g ∈ RisingCrossings a b ∪ FallingCrossings a b := by
  constructor
  · intro h
    unfold NoLineCrossings p939_l05 at h
    simp only [mem_setOf_eq, not_forall, not_not] at h
    obtain ⟨m, c, x, he⟩ := h
    obtain ⟨r, hr, hrise | hfall⟩ := (crossing_windows13 (m := m) (f := curveValue13 g)
      he.1).mp ⟨c, he⟩
    · exact Or.inl (belongs_rising13 he.1 hr hrise)
    · right
      exact belongs_rising13 (g := -g) (m := -m) he.1 hr (by rwa [curveValue13_neg])
  · rintro (h | h) hz
    · obtain ⟨n, m, _, x, hx, hw⟩ := mem_iUnion.mp h
      obtain ⟨c, hc⟩ := (crossing_windows13 (m := m) (f := curveValue13 g) hx).mpr
        ⟨1 / ((n : ℝ) + 1), by positivity, .inl hw⟩
      exact hz m c ⟨x, hc⟩
    · change -g ∈ RisingCrossings a b at h
      obtain ⟨n, m, _, x, hx, hw⟩ := mem_iUnion.mp h
      rw [curveValue13_neg] at hw
      obtain ⟨c, hc⟩ := (crossing_windows13 (m := -m) (f := curveValue13 g) hx).mpr
        ⟨1 / ((n : ℝ) + 1), by positivity, .inr (by rwa [neg_neg])⟩
      exact hz (-m) c ⟨x, hc⟩

abbrev CrossingsAreTheTwoCountableUnions := @p939_l08

theorem exercise_13_14_1 {G : ℕ → C(Icc a b, ℝ)} {g : C(Icc a b, ℝ)}
    {u v : ℕ → ℝ} {r : ℝ} (hG : Tendsto G atTop (𝓝 g))
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 m))
    (hI : ∀ k, u k ∈ Icc a b) (hx : x ∈ Icc a b)
    (hw : ∀ k, RisingWindow13 (Icc a b) (curveValue13 (G k)) (u k) (v k) r) :
    RisingWindow13 (Icc a b) (curveValue13 g) x m r := by
  have eval {w : ℕ → ℝ} {z : ℝ} (h : Tendsto w atTop (𝓝 z))
      (hw' : ∀ k, w k ∈ Icc a b) (hz : z ∈ Icc a b) :
      Tendsto (fun k => curveValue13 (G k) (w k) - v k * w k) atTop
        (𝓝 (curveValue13 g z - m * z)) := by
    have ht : Tendsto (fun k => (⟨w k, hw' k⟩ : Icc a b)) atTop (𝓝 ⟨z, hz⟩) :=
      tendsto_subtype_rng.mpr h
    simp only [curveValue13, hw', hz, dif_pos]
    exact (hG.eval ht).sub (hv.mul h)
  have hcenter := eval hu hI hx
  constructor
  · rintro t ht ⟨hl, hr⟩
    apply le_of_tendsto_of_tendsto (eval (w := fun _ => t) tendsto_const_nhds (fun _ => ht) ht)
      hcenter
    filter_upwards [hu.eventually_const_lt hr, hu.eventually_lt_const
      (show x < t + r by linarith)] with k hk hk'
    exact (hw k).1 t ht ⟨by linarith, hk⟩
  · rintro t ht ⟨hl, hr⟩
    apply le_of_tendsto_of_tendsto hcenter
      (eval (w := fun _ => t) tendsto_const_nhds (fun _ => ht) ht)
    filter_upwards [hu.eventually_lt_const hl, hu.eventually_const_lt
      (show t - r < x by linarith)] with k hk hk'
    exact (hw k).2 t ht ⟨hk, by linarith⟩

abbrev BothTiltedInequalitiesPassToTheLimit := @exercise_13_14_1

theorem p939_l30 {n : ℕ} {u v : ℕ → ℝ} (hu : ∀ k, u k ∈ Icc a b)
    (hv : ∀ k, v k ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :
    ∃ x ∈ Icc a b, ∃ m ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) ∧
        Tendsto (v ∘ φ) atTop (𝓝 m) := by
  obtain ⟨x, hx, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hu
  obtain ⟨m, hm, ψ, hψ, ht'⟩ := isCompact_Icc.tendsto_subseq (x := v ∘ φ) (fun k => hv (φ k))
  exact ⟨x, hx, m, hm, φ ∘ ψ, hφ.comp hψ, ht.comp hψ.tendsto_atTop, ht'⟩

abbrev ExtractJointSubsequenceOfPointsAndSlopes := @p939_l30

theorem p940_l10 (a b : ℝ) (n : ℕ) : IsClosed (BoundedRisingCrossings a b n) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro G g hG h
  change ∀ k, ∃ m ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ∃ x ∈ Icc a b,
    RisingWindow13 (Icc a b) (curveValue13 (G k)) x m (1 / ((n : ℝ) + 1)) at hG
  choose v hv u hu hw using hG
  obtain ⟨x, hx, m, hm, φ, hφ, ht, ht'⟩ := p939_l30 hu hv
  exact ⟨m, hm, x, hx, exercise_13_14_1 (h.comp hφ.tendsto_atTop) ht ht'
    (fun k => hu (φ k)) hx (fun k => hw (φ k))⟩

abbrev BoundedRisingCrossingSetsAreClosed := p940_l10

end Bruckner.ElementaryRealAnalysis.Chapter13
