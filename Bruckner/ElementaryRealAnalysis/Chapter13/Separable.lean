import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetricsHausdorff
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Instances.Irrational

/-! §13.7. Countable approximation, permanence and obstructions to separability.
The Hausdorff hyperspace uses nonempty compact sets: in the compact unit interval
these are precisely the nonempty relatively closed sets. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set TopologicalSpace Chapter11
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p868_l13 :
    (range ((↑) : ℚ → ℝ)).Countable ∧ Dense (range ((↑) : ℚ → ℝ)) :=
  ⟨countable_range _, Rat.denseRange_cast⟩

abbrev RationalNumbersAreCountableAndDense := p868_l13

abbrev definition_13_46 (X : Type*) [MetricSpace X] := SeparableSpace X

abbrev SeparableMetricSpace := @definition_13_46

theorem p868_l19 :
    SeparableSpace X ↔ ∃ D : Set X, D.Countable ∧
      ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, dist x y < ε := by
  constructor
  · rintro ⟨⟨D, hc, hd⟩⟩
    exact ⟨D, hc, fun x _ hε => hd.exists_dist_lt x hε⟩
  · rintro ⟨D, hc, h⟩
    exact ⟨⟨D, hc, fun x => Metric.mem_closure_iff.mpr (h x)⟩⟩

abbrev SingleCountableSetApproximatesEveryPoint := @p868_l19

theorem example_13_47 : SeparableSpace ℝ ∧
    ∀ t : ℝ, (range fun q : ℚ => (q : ℝ) + t).Countable ∧
      Dense (range fun q : ℚ => (q : ℝ) + t) := by
  refine ⟨⟨⟨range ((↑) : ℚ → ℝ), p868_l13⟩⟩, fun t => ⟨countable_range _, ?_⟩⟩
  have hs : Function.Surjective (fun x : ℝ => x + t) :=
    fun x => ⟨x - t, sub_add_cancel _ _⟩
  exact hs.denseRange.comp Rat.denseRange_cast (continuous_id.add continuous_const)

abbrev RealSeparabilityAndTranslatedRationals := example_13_47

/- The printed set includes m = 0 even with denominator 1. -/
theorem example_13_48_zero :
    ¬ {x : ℝ | ∃ m n : ℤ, n ≠ 0 ∧ x = m * Real.sqrt 2 / n} ⊆ {x | Irrational x} := by
  intro h
  have hz : Irrational 0 := h (show (0 : ℝ) ∈
    {x : ℝ | ∃ m n : ℤ, n ≠ 0 ∧ x = m * Real.sqrt 2 / n} from
    ⟨0, 1, one_ne_zero, by simp⟩)
  exact hz.ne_zero rfl

abbrev ZeroNumeratorIsNotIrrational := example_13_48_zero

def irrationalApproximant (q : {q : ℚ // q ≠ 0}) : {x : ℝ // Irrational x} :=
  ⟨(q.val : ℝ) * Real.sqrt 2, irrational_sqrt_two.ratCast_mul q.property⟩

theorem example_13_48_corrected :
    (range irrationalApproximant).Countable ∧ Dense (range irrationalApproximant) ∧
    SeparableSpace {x : ℝ // Irrational x} := by
  have hs : Function.Surjective (fun x : ℝ => x * Real.sqrt 2) :=
    fun x => ⟨x / Real.sqrt 2, div_mul_cancel₀ _ irrational_sqrt_two.ne_zero⟩
  have hd : DenseRange (fun q : ℚ => (q : ℝ) * Real.sqrt 2) :=
    hs.denseRange.comp Rat.denseRange_cast (continuous_id.mul continuous_const)
  have h : DenseRange irrationalApproximant := by
    refine Metric.denseRange_iff.mpr fun x ε hε => ?_
    obtain ⟨q, hq⟩ := hd.exists_dist_lt x.val (lt_min hε (dist_pos.mpr x.property.ne_zero))
    have hne : q ≠ 0 := by
      intro hq0
      have hlt := (lt_min_iff.mp hq).2
      simp [hq0] at hlt
    exact ⟨⟨q, hne⟩, (lt_min_iff.mp hq).1⟩
  exact ⟨countable_range _, h, SeparableSpace.of_denseRange _ h⟩

abbrev NonzeroRationalMultiplesOfRootTwoAreDense := example_13_48_corrected

theorem note_334 :
    (range ((↑) : ℚ → ℝ)).Countable ∧ Dense (range ((↑) : ℚ → ℝ)) ∧
      ¬ range ((↑) : ℚ → ℝ) ⊆ {x | Irrational x} := by
  refine ⟨p868_l13.1, p868_l13.2, fun h => ?_⟩
  have h0 : (0 : ℝ) ∈ range ((↑) : ℚ → ℝ) := ⟨0, by simp⟩
  exact (show Irrational 0 from h h0) h0

abbrev AmbientDenseSetNeedNotLieInSubspace := note_334

def rationalTuple (n : ℕ) (q : Fin n → ℚ) : Rn n :=
  (CartesianCoordinateEquivalence n).symm (fun i => q i)

theorem example_13_49 (n : ℕ) :
    (range (rationalTuple n)).Countable ∧ Dense (range (rationalTuple n)) ∧
      SeparableSpace (Rn n) := by
  have h : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (X := fun _ : Fin n => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  have hd : DenseRange (rationalTuple n) :=
    (CartesianCoordinateEquivalence n).symm.surjective.denseRange.comp h
      (CartesianCoordinateEquivalence n).symm.continuous
  exact ⟨countable_range _, hd, SeparableSpace.of_denseRange _ hd⟩

abbrev RationalTuplesWitnessEuclideanSeparability := example_13_49

theorem example_13_50 (X : Type*) [MetricSpace X] [Countable X] :
    (Set.univ : Set X).Countable ∧ Dense (Set.univ : Set X) ∧ SeparableSpace X :=
  ⟨countable_univ, dense_univ, ⟨⟨univ, countable_univ, dense_univ⟩⟩⟩

abbrev CountableMetricSpaceIsSeparable := @example_13_50

theorem p869_l29 {ι : Type*} [Uncountable ι] (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ¬ SeparableSpace X ∧ ∀ D : Set X, Dense D →
      (∀ i, (D ∩ U i).Nonempty) ∧ ¬ D.Countable := by
  have h : ¬ SeparableSpace X := by
    intro hX
    exact not_countable (Pairwise.countable_of_isOpen_disjoint (s := U) hd ho hn)
  refine ⟨h, fun D hD => ⟨fun i => ?_, fun hc => h ⟨⟨D, hc, hD⟩⟩⟩⟩
  obtain ⟨x, hx, hu⟩ := hD.exists_mem_open (ho i) (hn i)
  exact ⟨x, hx, hu⟩

abbrev UncountablyManyDisjointOpenSetsObstructSeparability := @p869_l29

theorem example_13_53 (X : Type*) [MetricSpace X] [Uncountable X]
    (h : ∀ x y : X, x ≠ y → dist x y = 1) :
    (∀ x : X, IsOpen ({x} : Set X)) ∧ ¬ SeparableSpace X := by
  have ho : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    refine Metric.isOpen_singleton_iff.mpr ⟨1, zero_lt_one, fun y hy => ?_⟩
    by_contra hne
    exact (h y x hne).not_lt hy
  exact ⟨ho, (p869_l29 (fun x : X => {x}) ho (fun x => singleton_nonempty x)
    (fun _ _ hne => disjoint_singleton.mpr hne)).1⟩

abbrev UncountableDiscreteMetricIsNotSeparable := @example_13_53

theorem theorem_13_56 (f : X → Y) (hf : Continuous f) {D : Set X} (hD : Dense D) :
    Dense (rangeFactorization f '' D) :=
  rangeFactorization_surjective.denseRange.dense_image hf.rangeFactorization hD

abbrev ContinuousImageDenseInRange := @theorem_13_56

theorem corollary_13_57 [SeparableSpace X] (e : X ≃ₜ Y) : SeparableSpace Y :=
  e.surjective.denseRange.separableSpace e.continuous

abbrev HomeomorphismPreservesSeparability := @corollary_13_57

theorem p870_l17 (e : X ≃ₜ Y) : SeparableSpace X ↔ SeparableSpace Y := by
  constructor
  · intro hX
    exact corollary_13_57 e
  · intro hY
    exact corollary_13_57 e.symm

abbrev SeparabilityIsTopological := @p870_l17

theorem exercise_13_7_1 :
    SeparableSpace X ↔ ∀ ε : ℝ, 0 < ε → ∃ C : Set X, C.Countable ∧
      ∀ x : X, ∃ y ∈ C, dist x y < ε := by
  constructor
  · intro h ε hε
    obtain ⟨D, hc, hd⟩ := p868_l19.mp h
    exact ⟨D, hc, fun x => hd x ε hε⟩
  · intro h
    haveI : SecondCountableTopology X := Metric.secondCountable_of_almost_dense_set (by
      intro ε hε
      obtain ⟨C, hc, hd⟩ := h ε hε
      refine ⟨C, hc, fun x => ?_⟩
      obtain ⟨y, hy, hxy⟩ := hd x
      exact ⟨y, hy, hxy.le⟩)
    infer_instance

abbrev SeparabilityIffCountableEpsilonNets := @exercise_13_7_1

def unitRationals : Set ℝ := Icc 0 1 ∩ range ((↑) : ℚ → ℝ)

def finiteUnitRationals : Set ClosedUnitFamily :=
  {K | (K.val : Set ℝ).Finite ∧ (K.val : Set ℝ) ⊆ unitRationals}

theorem note_332 : finiteUnitRationals.Countable ∧ Dense finiteUnitRationals := by
  have hc : unitRationals.Countable := p868_l13.1.mono inter_subset_right
  have hd : closure unitRationals = Icc 0 1 :=
    (closure_ordConnected_inter_rat ordConnected_Icc
      ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩).trans
      isClosed_Icc.closure_eq
  constructor
  · exact (countable_setOf_finite_subset hc).preimage
      (show Function.Injective (fun K : ClosedUnitFamily => (K.val : Set ℝ)) from
        fun _ _ h => Subtype.ext (SetLike.coe_injective h))
  · let S := {K : NonemptyCompacts ℝ | (K : Set ℝ) ⊆ Icc 0 1}
    apply (Subtype.dense_iff (s := S) (t := finiteUnitRationals)).mpr
    have hsub : {K : NonemptyCompacts ℝ | (K : Set ℝ).Finite ∧ ↑K ⊆ unitRationals} ⊆
        Subtype.val '' finiteUnitRationals := by
      rintro K ⟨hf, hK⟩
      exact ⟨⟨K, hK.trans inter_subset_left⟩, ⟨hf, hK⟩, rfl⟩
    have h := closure_mono hsub
    rw [NonemptyCompacts.closure_finite_subsets, hd] at h
    exact h

abbrev FiniteRationalSetsAreHausdorffDense := note_332

theorem exercise_13_7_3 : SeparableSpace ClosedUnitFamily :=
  ⟨⟨finiteUnitRationals, note_332⟩⟩

abbrev UnitIntervalHausdorffSpaceIsSeparable := exercise_13_7_3

theorem exercise_13_7_5 [SeparableSpace X] (S : Set X) : SeparableSpace S := by
  haveI := UniformSpace.secondCountable_of_separable X
  infer_instance

abbrev MetricSubspacesInheritSeparability := @exercise_13_7_5

abbrev p871_l28 (x : X) : Set X := Metric.sphere x 1

abbrev UnitSphereAbout := @p871_l28

theorem exercise_13_7_8_a :
    SeparableSpace (Metric.sphere (0 : PiLp 1 (fun _ : Fin 2 => ℝ)) 1) ∧
    SeparableSpace (Metric.sphere (0 : Rn 2) 1) ∧
    SeparableSpace (Metric.sphere (0 : PiLp ∞ (fun _ : Fin 2 => ℝ)) 1) :=
  ⟨exercise_13_7_5 _, exercise_13_7_5 _, exercise_13_7_5 _⟩

abbrev ThreeSeparablePlanarUnitSpheres := exercise_13_7_8_a

theorem exercise_13_7_9 :
    SeparableSpace X ↔ ∃ B : Set (Set X), B.Countable ∧ (∀ V ∈ B, IsOpen V) ∧
      ∀ U : Set X, IsOpen U → ∃ S ⊆ B, U = ⋃₀ S := by
  constructor
  · intro h
    haveI := UniformSpace.secondCountable_of_separable X
    obtain ⟨B, hc, _, hb⟩ := exists_countable_basis X
    exact ⟨B, hc, fun _ hv => hb.isOpen hv, fun _ hu => hb.open_eq_sUnion hu⟩
  · rintro ⟨B, hc, ho, hu⟩
    have hb : IsTopologicalBasis B := by
      apply isTopologicalBasis_of_isOpen_of_nhds ho
      intro x U hx hU
      obtain ⟨S, hs, rfl⟩ := hu U hU
      obtain ⟨V, hv, hxv⟩ := mem_sUnion.mp hx
      exact ⟨V, hs hv, hxv, subset_sUnion_of_mem hv⟩
    haveI := hb.secondCountableTopology hc
    infer_instance

abbrev SeparabilityIffCountableOpenUnionBasis := @exercise_13_7_9

/- Exercise 13.2.9 takes the sum, not Mathlib's default maximum. -/
theorem exercise_13_7_10 (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [SeparableSpace X] [SeparableSpace Y] :
    SeparableSpace (WithLp 1 (X × Y)) ∧
    ∀ u v : WithLp 1 (X × Y), dist u v = dist u.fst v.fst + dist u.snd v.snd := by
  refine ⟨corollary_13_57 (WithLp.homeomorphProd 1 X Y).symm, fun u v => ?_⟩
  rw [WithLp.prod_dist_eq_add (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp

abbrev SumMetricProductOfSeparableSpaces := @exercise_13_7_10

end Bruckner.ElementaryRealAnalysis.Chapter13
