import Zorich.MathematicalAnalysis2.Chapter09.Completeness
import Zorich.MathematicalAnalysis2.Chapter09.Density
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Sequences

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

-- In both Example 7 and Proposition 1 we need an approximating
-- sequence in the source, with its limit taken in the target.
omit [MetricSpace X] in
lemma denseApproximation {i : X → Y} (dense : DenseRange i) (y : Y) :
    ∃ u : ℕ → X, Tendsto (i ∘ u) atTop (𝓝 y) := by
  obtain ⟨v,inside,limit⟩ := mem_closure_iff_seq_limit.mp (dense y)
  choose u equals using inside
  exact ⟨u, (show i ∘ u = v from funext equals).symm ▸ limit⟩

lemma cauchyUnderIsometry {i : X → Y} (preserves : Isometry i) (u : ℕ → X) :
    CauchySeq (i ∘ u) ↔ CauchySeq u := by
  simp only [definition_9_5_1,Function.comp_apply,preserves.dist_eq]

-- PDF 41:22–27. The same sequence has no rational limit.
theorem p041_l24 (u : ℕ → ℚ)
    (limit : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (Real.sqrt 2))) :
    CauchySeq u ∧ ¬ p038_l17 u := by
  have preserves : Isometry (fun q : ℚ => (q : ℝ)) :=
    isometry_iff_dist_eq.mpr Rat.dist_cast
  refine ⟨(cauchyUnderIsometry preserves u).mp (p038_l24 ⟨_,limit⟩),?_⟩
  rintro ⟨a,rationalLimit⟩
  have other : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (a : ℝ)) :=
    (preserves.continuous.tendsto a).comp rationalLimit
  exact irrational_sqrt_two.ne_rat a (tendsto_nhds_unique limit other)

theorem example_9_5_7 : ¬ CompleteSpace ℚ := by
  obtain ⟨u,limit⟩ := denseApproximation
    (show DenseRange (fun q : ℚ => (q : ℝ)) from example_9_2_6) (Real.sqrt 2)
  obtain ⟨cauchy,noLimit⟩ := p041_l24 u limit
  exact fun complete => noLimit ((definition_9_5_3 ℚ).mp complete u cauchy)

-- PDF 41:28–29. The image misses every point off the first axis
-- even after taking its closure.
def rationalAxis (q : ℚ) : EuclideanSpace ℝ (Fin 2) := (q : ℝ) • EuclideanSpace.single 0 (1 : ℝ)

theorem p041_l28 : CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧ Isometry rationalAxis ∧
    ¬ DenseRange rationalAxis := by
  refine ⟨(example_9_5_3 2 2).2, isometry_iff_dist_eq.mpr ?_, ?_⟩
  · intro a b
    rw [Rat.dist_eq]
    simp [rationalAxis,dist_eq_norm,← sub_smul,norm_smul]
  intro dense
  have coordinate : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have vanishes := dense.equalizer coordinate
    (continuous_const (y := (0 : ℝ))) (by
      funext q
      simp [rationalAxis])
  have impossible := congrFun vanishes (EuclideanSpace.single 1 (1 : ℝ))
  simp at impossible

-- PDF 41:30–35. "Smallest" means no proper complete subspace
-- of the proposed extension still contains the given space.
def definition_9_5_4 (i : X → Y) : Prop :=
  Isometry i ∧ CompleteSpace Y ∧ ∀ A : Set Y, range i ⊆ A → IsComplete A → A = univ

-- PDF 41:36–38. Keep the printed density condition separate
-- from the completeness used later on PDF 42:40.
def definition_9_5_5 (i : X → Y) : Prop := Isometry i ∧ DenseRange i

def CompleteExtension (i : X → Y) : Prop := definition_9_5_5 i ∧ CompleteSpace Y

theorem p041_l32 (i : X → Y) : definition_9_5_4 i ↔ CompleteExtension i := by
  constructor
  · rintro ⟨preserves,complete,smallest⟩
    have full := smallest _ subset_closure isClosed_closure.isComplete
    exact ⟨⟨preserves,dense_iff_closure_eq.mpr full⟩,complete⟩
  rintro ⟨⟨preserves,dense⟩,complete⟩
  refine ⟨preserves,complete,fun A contains closed => eq_univ_of_forall fun y => ?_⟩
  exact closure_minimal contains closed.isClosed (dense y)

theorem p041_l26 : CompleteExtension (fun q : ℚ => (q : ℝ)) :=
  ⟨⟨isometry_iff_dist_eq.mpr Rat.dist_cast,example_9_2_6⟩,example_9_5_1⟩

-- PDF 41:39–43. Here an isometry is required to be onto.
def definition_9_5_6 (X Y : Type*) [MetricSpace X] [MetricSpace Y] : Prop :=
  Nonempty (X ≃ᵢ Y)

theorem p041_l41 : definition_9_5_6 X Y ↔
    ∃ f : X → Y, Function.Bijective f ∧ ∀ a b, dist (f a) (f b) = dist a b := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e,e.bijective,e.isometry.dist_eq⟩
  rintro ⟨f,bijective,preserves⟩
  exact ⟨⟨Equiv.ofBijective f bijective,isometry_iff_dist_eq.mpr preserves⟩⟩

-- PDF 42:3–7. Identity, inverse and composition.
theorem p042_l03 (X : Type*) [MetricSpace X] : definition_9_5_6 X X :=
  ⟨IsometryEquiv.refl X⟩

theorem p042_l04 (h : definition_9_5_6 X Y) : definition_9_5_6 Y X :=
  h.elim fun e => ⟨e.symm⟩

theorem p042_l05 (h : definition_9_5_6 X Y) (k : definition_9_5_6 Y Z) :
    definition_9_5_6 X Z :=
  h.elim fun e => k.elim fun f => ⟨e.trans f⟩

-- PDF 42:8–11. Restrict the plane motion realizing congruence.
theorem example_9_5_8 (A B : Set (EuclideanSpace ℝ (Fin 2)))
    (motion : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (onto : motion '' A = B) : definition_9_5_6 A B := by
  subst B
  let f : A → motion '' A := fun a => ⟨motion a, a, a.property, rfl⟩
  have preserves : Isometry f := isometry_iff_dist_eq.mpr fun a b =>
    motion.isometry.dist_eq a.val b.val
  have surjective : Function.Surjective f := by
    rintro ⟨_,a,member,rfl⟩
    exact ⟨⟨a,member⟩,rfl⟩
  exact p041_l41.mpr ⟨f,⟨preserves.injective,surjective⟩,preserves.dist_eq⟩

abbrev RationalApproximationToRootTwo := @p041_l24
abbrev IncompleteRationalLine := @example_9_5_7
abbrev RationalAxisNotDense := @p041_l28
abbrev SmallestCompleteExtension := @definition_9_5_4
abbrev DenseExtension := @definition_9_5_5
abbrev MinimalityAndDensity := @p041_l32
abbrev RealCompletionOfRationals := @p041_l26
abbrev IsometricSpaces := @definition_9_5_6
abbrev BijectiveDistancePreservation := @p041_l41
abbrev IsometricReflexive := @p042_l03
abbrev IsometricSymmetric := @p042_l04
abbrev IsometricTransitive := @p042_l05
abbrev CongruentPlanarFigures := @example_9_5_8

end
end Zorich.MathematicalAnalysis2.Chapter09
