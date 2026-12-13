import Bruckner.ElementaryRealAnalysis.Chapter13.SeparableFunctions
import Bruckner.ElementaryRealAnalysis.Chapter13.SeparableSequences
import Mathlib.Analysis.Real.Cardinality

/-! §13.7. Two uncountable families of characteristic functions and the
discrete real line. On `M[a,b]` the topology is always that of the sup
distance of Example 13.11, not the ambient topology of pointwise convergence. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set TopologicalSpace

variable {ι X : Type*} {a b : ℝ}

private theorem apartBalls [MetricSpace X] {F : ι → X}
    (h : ∀ i j, i ≠ j → dist (F i) (F j) = 1) :
    Pairwise fun i j => Disjoint (Metric.ball (F i) (1 / 2)) (Metric.ball (F j) (1 / 2)) := by
  intro i j hij
  apply Metric.ball_disjoint_ball
  rw [h i j hij]
  norm_num

private theorem apartObstruction [MetricSpace X] [Uncountable ι] {F : ι → X}
    (h : ∀ i j, i ≠ j → dist (F i) (F j) = 1) : ¬ SeparableSpace X :=
  (p869_l29 (fun i => Metric.ball (F i) (1 / 2)) (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num)) (apartBalls h)).1

private theorem apartForLaws [Uncountable ι] {d : X → X → ℝ} (hd : MetricLaws d)
    (F : ι → X) (h : ∀ i j, i ≠ j → d (F i) (F j) = 1) :
    (Pairwise fun i j => Disjoint {x | d x (F i) < 1 / 2} {x | d x (F j) < 1 / 2}) ∧
    ¬ @SeparableSpace X (metricOfLaws hd).toUniformSpace.toTopologicalSpace := by
  letI := metricOfLaws hd
  exact ⟨apartBalls (F := F) h, apartObstruction (F := F) h⟩

private theorem bitBound (S : Set ι) (i : ι) : |S.indicator (fun _ => (1 : ℝ)) i| ≤ 1 := by
  by_cases hi : i ∈ S <;> simp [hi]

private theorem indicatorSup {S T : Set ι} (hne : S ≠ T) :
    IsLUB (range fun i => |S.indicator (fun _ => (1 : ℝ)) i -
        T.indicator (fun _ => (1 : ℝ)) i|) 1 := by
  constructor
  · rintro _ ⟨i, rfl⟩
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht]
  · intro c hc
    by_contra! hlt
    apply hne
    ext i
    have hu := hc (mem_range_self i)
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht] at hu ⊢ <;> linarith

def boundedCharacteristic (S : Set ι) : ↥(BoundedRealMaps ι) :=
  ⟨S.indicator (fun _ => 1), 1, bitBound S⟩

theorem p870_l06 [Nonempty ι] (S T : Set ι) (hne : S ≠ T) :
    BoundedSupDistance (boundedCharacteristic S) (boundedCharacteristic T) = 1 :=
  (p828_l29_lub (boundedCharacteristic S) (boundedCharacteristic T)).unique (indicatorSup hne)

abbrev DifferentIndicatorsHaveUnitSupDistance := @p870_l06

private theorem realIntervalEquiv (hab : a < b) : Nonempty (ℝ ≃ Icc a b) :=
  Cardinal.eq.mp (Cardinal.mk_real.trans (Cardinal.mk_Icc_real hab).symm)

theorem example_13_54 (hab : a < b) :
    Uncountable (Set (Icc a b)) ∧
    (Pairwise fun (S T : Set (Icc a b)) =>
      Disjoint {f | BoundedSupDistance f (boundedCharacteristic S) < 1 / 2}
        {f | BoundedSupDistance f (boundedCharacteristic T) < 1 / 2}) ∧
    ¬ @SeparableSpace (↥(BoundedRealMaps (Icc a b)))
      (metricOfLaws (example_13_11 hab.le)).toUniformSpace.toTopologicalSpace := by
  obtain ⟨e⟩ := realIntervalEquiv hab
  haveI : Nonempty (Icc a b) := ⟨e 0⟩
  haveI : Uncountable (Icc a b) := e.injective.uncountable
  haveI : Uncountable (Set (Icc a b)) := Set.singleton_injective.uncountable
  exact ⟨inferInstance, apartForLaws (example_13_11 hab.le) boundedCharacteristic p870_l06⟩

abbrev BoundedIntervalMapsAreNotSeparable := @example_13_54

private theorem ontoPreservesSeparability [MetricSpace ι] [SeparableSpace ι]
    {d : X → X → ℝ} (hd : MetricLaws d) (f : ι → X)
    (hf : ∀ x y, d (f x) (f y) = dist x y) (hs : Function.Surjective f) :
    @SeparableSpace X (metricOfLaws hd).toUniformSpace.toTopologicalSpace := by
  letI := metricOfLaws hd
  have hiso : Isometry f := isometry_iff_dist_eq.mpr hf
  exact hs.denseRange.separableSpace hiso.continuous

theorem p870_l05 (hab : a < b) :
    SeparableSpace C(Icc a b, ℝ) ∧
    Function.Injective (p829_l16 (a := a) (b := b)) ∧
    (∀ f g : C(Icc a b, ℝ), BoundedSupDistance (p829_l16 f) (p829_l16 g) = dist f g) ∧
    ¬ Function.Surjective (p829_l16 (a := a) (b := b)) := by
  haveI := (example_13_51 a b).2.2
  exact ⟨inferInstance, (p829_l10 hab.le).1, (p829_l10 hab.le).2, fun hs =>
    (example_13_54 hab).2.2 (ontoPreservesSeparability (example_13_11 hab.le) p829_l16
      (p829_l10 hab.le).2 hs)⟩

abbrev ContinuousIntervalMapsFormProperSeparableSubspace := @p870_l05

def binarySequence (S : Set ℕ) : BoundedRealSequences :=
  ⟨S.indicator (fun _ => 1), (p827_l27_iff _).mpr ⟨1, bitBound S⟩⟩

def p870_l11 : Set BoundedRealSequences := {x | ∀ k, x k = 0 ∨ x k = 1}

abbrev ZeroOneSequences := p870_l11

theorem p870_l12 (S T : Set ℕ) (hne : S ≠ T) :
    dist (binarySequence S) (binarySequence T) = 1 := by
  rw [← p827_l29_value]
  exact (p827_l29_lub (binarySequence S) (binarySequence T)).unique (indicatorSup hne)

abbrev DistinctBinarySequencesAreOneApart := p870_l12

private theorem binaryRange : range binarySequence = ZeroOneSequences := by
  ext x
  constructor
  · rintro ⟨S, rfl⟩ k
    change S.indicator (fun _ => (1 : ℝ)) k = 0 ∨ S.indicator (fun _ => (1 : ℝ)) k = 1
    by_cases hk : k ∈ S <;> simp [hk]
  · intro hx
    refine ⟨{k | x k = 1}, lp.ext (funext fun k => ?_)⟩
    change ({k | x k = 1} : Set ℕ).indicator (fun _ => (1 : ℝ)) k = x k
    rcases hx k with h | h <;> simp [Set.indicator, h]

private theorem realBinaryEquiv : Nonempty (ℝ ≃ Set ℕ) :=
  Cardinal.eq.mp (Cardinal.mk_real.trans Cardinal.mk_set_nat.symm)

theorem example_13_55 :
    Uncountable ZeroOneSequences ∧
    (∀ x y : ZeroOneSequences, x ≠ y → dist x.val y.val = 1) ∧
    (Pairwise fun x y : ZeroOneSequences =>
      Disjoint (Metric.ball x.val (1 / 2)) (Metric.ball y.val (1 / 2))) ∧
    ¬ SeparableSpace BoundedRealSequences ∧
    ∀ D : Set BoundedRealSequences, Dense D →
      (∀ x : ZeroOneSequences, (D ∩ Metric.ball x.val (1 / 2)).Nonempty) ∧ ¬ D.Countable := by
  obtain ⟨e⟩ := realBinaryEquiv
  haveI : Uncountable (Set ℕ) := e.injective.uncountable
  have hi : Function.Injective binarySequence := by
    intro S T h
    by_contra hne
    have h1 := p870_l12 S T hne
    rw [h, dist_self] at h1
    exact zero_ne_one h1
  haveI : Uncountable ZeroOneSequences := by
    rw [← binaryRange]
    exact (Equiv.ofInjective _ hi).injective.uncountable
  have hu : ∀ x y : ZeroOneSequences, x ≠ y → dist x.val y.val = 1 := by
    intro x y hne
    obtain ⟨S, hs⟩ := show x.val ∈ range binarySequence by rw [binaryRange]; exact x.property
    obtain ⟨T, ht⟩ := show y.val ∈ range binarySequence by rw [binaryRange]; exact y.property
    rw [← hs, ← ht]
    exact p870_l12 S T fun h => hne (Subtype.ext (hs.symm.trans ((congrArg _ h).trans ht)))
  have hp := apartBalls (F := fun x : ZeroOneSequences => x.val) hu
  exact ⟨inferInstance, hu, hp, p869_l29 (fun x : ZeroOneSequences => Metric.ball x.val (1 / 2))
    (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num)) hp⟩

abbrev BinarySequencesObstructSupremumSeparability := example_13_55

theorem exercise_13_7_8_b :
    ¬ SeparableSpace (Metric.sphere (0 : BoundedRealSequences) 1) := by
  obtain ⟨e⟩ := realBinaryEquiv
  haveI : Uncountable (Set ℕ) := e.injective.uncountable
  let mark (S : Set ℕ) := insert 0 (Nat.succ '' S)
  have hi : Function.Injective mark := by
    intro S T h
    ext k
    have he : k.succ ∈ mark S ↔ k.succ ∈ mark T := by rw [h]
    simpa [mark] using he
  have h0 : binarySequence ∅ = 0 := by
    apply lp.ext
    funext k
    change (∅ : Set ℕ).indicator (fun _ => (1 : ℝ)) k = 0
    simp
  have hm (S : Set ℕ) : binarySequence (mark S) ∈ Metric.sphere (0 : BoundedRealSequences) 1 := by
    rw [Metric.mem_sphere, ← h0]
    exact p870_l12 _ _ (Set.insert_nonempty 0 _).ne_empty
  let F : Set ℕ → Metric.sphere (0 : BoundedRealSequences) 1 :=
    fun S => ⟨binarySequence (mark S), hm S⟩
  exact apartObstruction (F := F) fun S T hne => p870_l12 _ _ (hi.ne hne)

abbrev BoundedSequenceUnitSphereIsNotSeparable := exercise_13_7_8_b

theorem note_335 (X : Type*) [MetricSpace X] [Uncountable X]
    (h : ∀ x y : X, x ≠ y → dist x y = 1) (x : X) :
    ¬ SeparableSpace (Metric.sphere x 1) := by
  haveI : Uncountable (Metric.sphere x 1) := by
    apply not_countable_iff.mp
    intro hc
    have hs : (Metric.sphere x 1).Countable := hc
    apply (not_countable_univ (α := X))
    apply (hs.insert x).mono
    intro y _
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr (Metric.mem_sphere.mpr (h _ _ he))
  exact (example_13_53 (Metric.sphere x 1) fun y z hyz =>
    h y.val z.val (fun e => hyz (Subtype.ext e))).2

abbrev UncountableDiscreteSphereIsAnotherCounterexample := @note_335

def containsDiscreteReals (d : X → X → ℝ) : Prop :=
  ∃ F : ℝ → X, Function.Injective F ∧ ∀ x y : ℝ, d (F x) (F y) = if x = y then 0 else 1

private theorem discreteCopy {d : X → X → ℝ} (hd : MetricLaws d) (F : ℝ → X)
    (h : ∀ x y, x ≠ y → d (F x) (F y) = 1) : containsDiscreteReals d := by
  have hz (x : ℝ) := (hd.2.1 (F x) (F x)).mpr rfl
  refine ⟨F, ?_, fun x y => ?_⟩
  · intro x y he
    by_contra hne
    have h1 := h x y hne
    rw [he, hz] at h1
    exact zero_ne_one h1
  · by_cases he : x = y
    · rw [he, hz, if_pos rfl]
    · rw [if_neg he, h x y he]

theorem note_336 (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ¬ containsDiscreteReals (dist : X → X → ℝ) := by
  rintro ⟨F, _, h⟩
  exact apartObstruction (F := F) (fun x y hne => (h x y).trans (if_neg hne)) inferInstance

abbrev NoSeparableMetricSpaceContainsTheDiscreteReals := @note_336

theorem exercise_13_7_11 :
    containsDiscreteReals (dist : BoundedRealSequences → BoundedRealSequences → ℝ) ∧
    ¬ containsDiscreteReals (dist : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) → ℝ) ∧
    containsDiscreteReals (p828_l29 (X := Icc (0 : ℝ) 1)) := by
  obtain ⟨e⟩ := realBinaryEquiv
  obtain ⟨j⟩ := realIntervalEquiv (show (0 : ℝ) < 1 from zero_lt_one)
  haveI := (example_13_51 0 1).2.2
  haveI : Nonempty (Icc (0 : ℝ) 1) := ⟨j 0⟩
  exact ⟨discreteCopy p819_l09 (fun x => binarySequence (e x))
      (fun _ _ h => p870_l12 _ _ (e.injective.ne h)),
    note_336 _, discreteCopy (example_13_11 zero_le_one)
      (fun x => boundedCharacteristic {j x})
      (fun _ _ h => p870_l06 _ _ (Set.singleton_injective.ne (j.injective.ne h)))⟩

abbrev DiscreteRealEmbeddingsIntoTheThreeSupSpaces := exercise_13_7_11

end Bruckner.ElementaryRealAnalysis.Chapter13
