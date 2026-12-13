import Bruckner.ElementaryRealAnalysis.Chapter05.LimitAlgebra
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitDomains
import Bruckner.ElementaryRealAnalysis.Chapter02.LimitOrder
import Mathlib.Topology.Order.Lattice

/-! §5.2.4. Comparison uses the intersection of the domains. Squeezing
uses a common domain, with no comparison required at the center. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {E F : Set ℝ} {x L M : ℝ} {f g h : ℝ → ℝ}

theorem theorem_5_19 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M))
    (hfg : ∀ y ∈ E ∩ F, f y ≤ g y) : L ≤ M := by
  haveI := (p285_l11 _ _).mp hx
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  exact le_of_tendsto_of_tendsto hf' hg' (eventually_mem_nhdsWithin.mono fun y hy => hfg y hy.1)

abbrev ComparisonOfLimitsOnTheIntersection := @theorem_5_19

theorem p310_l07 :
    ∃ (s t : ℕ → ℝ) (L : ℝ), (∀ n, s n < t n) ∧
      Tendsto s atTop (𝓝 L) ∧ Tendsto t atTop (𝓝 L) := by
  exact Chapter02.p083_l22

abbrev StrictSequenceInequalityCanCollapse := p310_l07

theorem p310_l12 :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ), (0 : ℝ) ∈ derivedSet E ∧
      (∀ y ∈ E, f y < g y) ∧ Tendsto f (𝓝[E \ {0}] 0) (𝓝 0) ∧
      Tendsto g (𝓝[E \ {0}] 0) (𝓝 0) := by
  refine ⟨Ioo 0 1, fun _ => 0, fun y => y, ?_, fun _ hy => hy.1,
    tendsto_const_nhds, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩
  rw [Chapter04.example_4_6_1 zero_lt_one]
  exact ⟨le_rfl, zero_le_one⟩

abbrev StrictFunctionInequalityCanCollapse := p310_l12

theorem corollary_5_20 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    {a b : ℝ} (hb : ∀ y ∈ E, a ≤ f y ∧ f y ≤ b) : a ≤ L ∧ L ≤ b := by
  haveI := (p285_l11 _ _).mp hx
  exact ⟨ge_of_tendsto hf (eventually_mem_nhdsWithin.mono fun y hy => (hb y hy.1).1),
    le_of_tendsto hf (eventually_mem_nhdsWithin.mono fun y hy => (hb y hy.1).2)⟩

abbrev ClosedBoundsPassToTheFunctionLimit := @corollary_5_20

theorem p310_l23 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    {a b : ℝ} (hb : ∀ y ∈ E, a < f y ∧ f y < b) : a ≤ L ∧ L ≤ b := by
  exact corollary_5_20 hx hf fun y hy => ⟨(hb y hy).1.le, (hb y hy).2.le⟩

abbrev OpenBoundsGiveClosedLimitBounds := @p310_l23

theorem p310_l26 :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ), (0 : ℝ) ∈ derivedSet E ∧
      (∀ y ∈ E, f y ∈ Ioo 0 1 ∧ g y ∈ Ioo 0 1) ∧
      Tendsto f (𝓝[E \ {0}] 0) (𝓝 0) ∧ Tendsto g (𝓝[E \ {0}] 0) (𝓝 1) := by
  have ht : Tendsto (fun y : ℝ => y) (𝓝[Ioo 0 1 \ {0}] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨Ioo 0 1, fun y => y, fun y => 1 - y, ?_, ?_, ht, ?_⟩
  · rw [Chapter04.example_4_6_1 zero_lt_one]
    exact ⟨le_rfl, zero_le_one⟩
  · intro y hy
    exact ⟨hy, sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩
  · simpa only [sub_zero] using ht.const_sub 1

abbrev BothOpenBoundsCanBecomeEqualities := p310_l26

theorem theorem_5_21 (hx : x ∈ derivedSet E)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[E \ {x}] x) (𝓝 L))
    (hb : ∀ y ∈ E, y ≠ x → f y ≤ h y ∧ h y ≤ g y) :
    Tendsto h (𝓝[E \ {x}] x) (𝓝 L) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
    (eventually_mem_nhdsWithin.mono fun y hy => (hb y hy.1 hy.2).1)
    (eventually_mem_nhdsWithin.mono fun y hy => (hb y hy.1 hy.2).2)

abbrev SqueezeOnAPuncturedCommonDomain := @theorem_5_21

theorem p311_l19 :
    (∀ y : ℝ, y ≠ 0 → -|y| ≤ y * Real.sin (1 / y) ∧ y * Real.sin (1 / y) ≤ |y|) ∧
      Tendsto (fun y : ℝ => |y|) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun y : ℝ => -|y|) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ => y) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ha : Tendsto (fun y : ℝ => |y|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using ht.abs
  refine ⟨?_, ha, by simpa only [neg_zero] using ha.neg⟩
  intro y _
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg y)).trans_eq (mul_one _)

abbrev VanishingEnvelopesForTheSineProduct := p311_l19

theorem example_5_22 :
    (0 : ℝ) ∈ derivedSet ({0}ᶜ : Set ℝ) ∧
      Tendsto (fun y : ℝ => y * Real.sin (1 / y)) (𝓝[≠] 0) (𝓝 0) := by
  have he := sdiff_singleton_eq_self (by simp : (0 : ℝ) ∉ ({0}ᶜ : Set ℝ))
  have ha : (0 : ℝ) ∈ derivedSet ({0}ᶜ : Set ℝ) := by
    rw [p285_l11, he]
    infer_instance
  obtain ⟨hb, hu, hl⟩ := p311_l19
  have hs := theorem_5_21 (h := fun y => y * Real.sin (1 / y))
    (f := fun y => -|y|) (g := fun y => |y|) (L := 0) ha
  rw [he] at hs
  exact ⟨ha, hs hl hu fun y _ hn => hb y hn⟩

abbrev OscillatingSineTimesArgumentVanishes := example_5_22

theorem theorem_5_23 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => |f y|) (𝓝[E \ {x}] x) (𝓝 |L|) := by
  exact hf.abs

abbrev AbsoluteValuePreservesFunctionLimits := @theorem_5_23

theorem p312_l10 (a b : ℝ) :
    max a b = (a + b) / 2 + |a - b| / 2 ∧ min a b = (a + b) / 2 - |a - b| / 2 := by
  exact Chapter02.p087_l06 a b

abbrev ExpressBothExtremaByTheAbsoluteDifference := p312_l10

theorem corollary_5_24 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => max (f y) (g y)) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (max L M)) ∧
      Tendsto (fun y => min (f y) (g y)) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (min L M)) := by
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  exact ⟨hf'.max hg', hf'.min hg'⟩

abbrev BinaryExtremaCommuteWithLimits := @corollary_5_24

theorem exercise_5_2_17 :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ) (x L M : ℝ), x ∈ derivedSet E ∧
      (∀ y ∈ E, f y < g y) ∧ Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ∧
      Tendsto g (𝓝[E \ {x}] x) (𝓝 M) ∧ ¬ L < M := by
  obtain ⟨D, u, v, ha, hu, ht, hv⟩ := p310_l12
  exact ⟨D, u, v, 0, 0, 0, ha, hu, ht, hv, lt_irrefl _⟩

abbrev StrictComparisonNeedNotPersistAtTheLimit := exercise_5_2_17

theorem exercise_5_2_18 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M))
    (hfg : ∀ y ∈ E ∩ F, f y ≤ g y) : L ≤ M := by
  obtain ⟨u, hu, hn, ht⟩ := (p292_l04 _ _).mp hx
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  exact Chapter02.theorem_2_18 _ _ L M ((definition_5_4 hx f L).mp hf' u hu hn ht)
    ((definition_5_4 hx g M).mp hg' u hu hn ht) fun n => hfg _ (hu n)

abbrev CompareLimitsAlongACommonSequence := @exercise_5_2_18

theorem exercise_5_2_19 (hx : x ∈ derivedSet E)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[E \ {x}] x) (𝓝 L))
    (hb : ∀ y ∈ E, y ≠ x → f y ≤ h y ∧ h y ≤ g y) :
    Tendsto h (𝓝[E \ {x}] x) (𝓝 L) := by
  apply (definition_5_4 hx h L).mpr
  intro u hu hn ht
  exact Chapter02.theorem_2_20 _ (fun n => h (u n)) _ L
    ((definition_5_4 hx f L).mp hf u hu hn ht)
    ((definition_5_4 hx g L).mp hg u hu hn ht) fun n => hb _ (hu n) (hn n)

abbrev SqueezeByTheSequentialCriterion := @exercise_5_2_19

theorem exercise_5_2_20 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => |f y|) (𝓝[E \ {x}] x) (𝓝 |L|) := by
  exact exercise_5_1_11 hx hf

abbrev AbsoluteValueLimitByEpsilonDelta := @exercise_5_2_20

theorem exercise_5_2_21 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => |f y|) (𝓝[E \ {x}] x) (𝓝 |L|) := by
  exact exercise_5_1_21 hx f L hf

abbrev AbsoluteValueLimitViaSequenceCriterion := @exercise_5_2_21

theorem exercise_5_2_22 {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (D : ι → Set ℝ) (u : ι → ℝ → ℝ) (A : ι → ℝ)
    (hx : x ∈ derivedSet (⋂ i ∈ S, D i))
    (hu : ∀ i ∈ S, Tendsto (u i) (𝓝[D i \ {x}] x) (𝓝 (A i))) :
    Tendsto (fun y => S.sup' hne (fun i => u i y))
        (𝓝[(⋂ i ∈ S, D i) \ {x}] x) (𝓝 (S.sup' hne A)) ∧
      Tendsto (fun y => S.inf' hne (fun i => u i y))
        (𝓝[(⋂ i ∈ S, D i) \ {x}] x) (𝓝 (S.inf' hne A)) := by
  have ht (i : ι) (hi : i ∈ S) :
      Tendsto (u i) (𝓝[(⋂ j ∈ S, D j) \ {x}] x) (𝓝 (A i)) :=
    (hu i hi).mono_left (nhdsWithin_mono _ fun _ hy => ⟨mem_iInter₂.mp hy.1 i hi, hy.2⟩)
  exact ⟨Tendsto.finset_sup'_nhds_apply hne ht, Tendsto.finset_inf'_nhds_apply hne ht⟩

abbrev LimitsOfNonemptyFiniteExtrema := @exercise_5_2_22

end Bruckner.ElementaryRealAnalysis.Chapter05
