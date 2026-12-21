import OSearcoid.MetricSpaces.Chapter01.Geometry
import Mathlib.Topology.Instances.Rat
import Mathlib.Logic.Equiv.Set

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable {X Y Z : Type*}

def definition_1_3_1 (S : Set Y) (d : S → S → ℝ) (e : Y → Y → ℝ) : Prop :=
  IsMetric e ∧ d = fun a b => e a.val b.val
abbrev MetricSubspace {Y : Type*} := @definition_1_3_1 Y

theorem p029_l21 (S : Set Y) {e : Y → Y → ℝ} (metric : IsMetric e) :
    ∃! d, MetricSubspace S d e ∧ IsMetric d :=
  ⟨_, ⟨⟨metric, rfl⟩, pullMetric metric Subtype.val Subtype.val_injective⟩,
    fun _ specification => specification.1.2⟩
abbrev UniqueRestriction := @p029_l21

theorem example_1_3_2 :
    Isometry ((↑) : ℝ → ℂ) ∧ Isometry ((↑) : ℚ → ℝ) ∧
    (∀ m n : ℕ+, dist ((m : ℕ) : ℝ) ((n : ℕ) : ℝ) = dist (m : ℕ) (n : ℕ)) ∧
    (∀ S : Set ℝ, MetricSubspace S dist dist) ∧
    MetricSubspace (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 4 6) dist dist :=
  ⟨Complex.isometry_ofReal, isometry_iff_dist_eq.mpr fun _ _ => Rat.dist_cast _ _,
    fun m n => Nat.dist_cast_real _ _, fun _ => ⟨metricDist _, rfl⟩, ⟨metricDist _, rfl⟩⟩
abbrev StandardSubspaces := example_1_3_2

def bridge (d : X → X → ℝ) (e : Y → Y → ℝ) (a : X) (b : Y) :
    X ⊕ Y → X ⊕ Y → ℝ
  | .inl x, .inl y => d x y
  | .inr x, .inr y => e x y
  | .inl x, .inr y => d x a + 1 + e b y
  | .inr y, .inl x => d x a + 1 + e b y

theorem exercise_1_19 {d : X → X → ℝ} {e : Y → Y → ℝ}
    (left : IsMetric d) (right : IsMetric e) (a : X) (b : Y) :
    IsMetric (bridge d e a b) := by
  have positive (x y) : 0 < d x a + 1 + e b y := by
    linarith [left.nonneg x a, right.nonneg b y]
  constructor
  · rintro (x | x) (y | y)
    exacts [left.nonneg _ _, (positive _ _).le, (positive _ _).le, right.nonneg _ _]
  · rintro (x | x) (y | y)
    · simp [bridge, left.zero]
    · simp [bridge, (positive x y).ne']
    · simp [bridge, (positive y x).ne']
    simp [bridge, right.zero]
  · rintro (x | x) (y | y)
    exacts [left.symm _ _, rfl, rfl, right.symm _ _]
  rintro (x | x) (y | y) (z | z) <;> simp only [bridge]
  · exact left.triangle _ _ _
  · linarith [left.triangle x y a]
  · linarith [left.triangle x a z, left.symm a z, right.nonneg b y]
  · linarith [right.triangle b y z]
  · linarith [left.triangle z y a, left.symm z y]
  · linarith [right.triangle x b z, right.symm x b, left.nonneg y a]
  · linarith [right.triangle b y x, right.symm y x]
  · exact right.triangle _ _ _
abbrev TwoAnchorBridge := @exercise_1_19

theorem extendWithComplement (S : Set Y) {d : S → S → ℝ} (metric : IsMetric d)
    {r : (Sᶜ : Set Y) → (Sᶜ : Set Y) → ℝ} (outside : IsMetric r)
    (a : S) (b : (Sᶜ : Set Y)) :
    ∃ e : Y → Y → ℝ, MetricSubspace S d e ∧ MetricSubspace Sᶜ r e ∧
      ∀ x : S, ∀ y : (Sᶜ : Set Y), e x.val y.val = d x a + 1 + r b y := by
  classical
  let partition := Equiv.Set.sumCompl S
  have extended := pullMetric (exercise_1_19 metric outside a b) partition.symm
    partition.symm.injective
  refine ⟨_, ⟨extended, ?_⟩, ⟨extended, ?_⟩, ?_⟩
  · funext x y
    simp [partition, bridge]
  · funext x y
    simp [partition, bridge]
  intro x y
  simp [partition, bridge]

theorem question_1_3_3 (S : Set Y) {d : S → S → ℝ} (metric : IsMetric d)
    (a : S) (b : (Sᶜ : Set Y)) :
    ∃ e : Y → Y → ℝ, MetricSubspace S d e ∧ MetricSubspace Sᶜ discrete e ∧
      ∀ x : S, ∀ y : (Sᶜ : Set Y), e x.val y.val = d x a + 1 + discrete b y :=
  extendWithComplement S metric (example_1_1_7 _) a b
abbrev ExtendToSuperset := @question_1_3_3

section Isometries
variable [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

abbrev definition_1_4_1 (f : X → Y) := Isometry f
abbrev IsometricMap := @definition_1_4_1

theorem p030_l42 {f : X → Y} (preserves : Isometry f) :
    Function.Injective f ∧ ∃ inverse : Set.range f → X, Isometry inverse ∧
      (∀ x, inverse ⟨f x, x, rfl⟩ = x) ∧ ∀ y, f (inverse y) = y.val := by
  let copy := preserves.isometryEquivOnRange
  exact ⟨preserves.injective, copy.symm, copy.symm.isometry, copy.symm_apply_apply,
    fun y => congrArg Subtype.val (copy.apply_symm_apply y)⟩
abbrev InverseOnTheImage := @p030_l42

theorem example_1_4_2 :
    Isometry (fun x : Euclidean 2 => (x 0 : ℂ) + x 1 * Complex.I) ∧
    Function.Bijective (fun x : Euclidean 2 => (x 0 : ℂ) + x 1 * Complex.I) :=
  ⟨Complex.orthonormalBasisOneI.repr.symm.isometry, Complex.orthonormalBasisOneI.repr.symm.bijective⟩
abbrev ComplexPlaneCoordinates := example_1_4_2

def axis (t : ℝ) : Euclidean 3 := WithLp.toLp 2 ![t, 0, 0]
def coordinatePlane (x : Euclidean 2) : Euclidean 3 := WithLp.toLp 2 ![x 0, x 1, 0]

theorem example_1_4_3 :
    Isometry axis ∧ Set.range axis = {x | x 1 = 0 ∧ x 2 = 0} ∧
    Isometry coordinatePlane ∧ Set.range coordinatePlane = {x | x 2 = 0} := by
  refine ⟨isometry_iff_dist_eq.mpr ?_, ?_, isometry_iff_dist_eq.mpr ?_, ?_⟩
  · intro s t
    simp [axis, EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.sqrt_sq (dist_nonneg (x := s) (y := t))]
  · ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩
    rintro ⟨second, third⟩
    refine ⟨x 0, ?_⟩
    apply WithLp.ofLp_injective
    funext i; fin_cases i
    exacts [rfl, second.symm, third.symm]
  · intro x y
    simp [coordinatePlane, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  ext x
  constructor
  · rintro ⟨v, rfl⟩; rfl
  intro third
  refine ⟨WithLp.toLp 2 ![x 0, x 1], ?_⟩
  apply WithLp.ofLp_injective
  funext i; fin_cases i
  exacts [rfl, rfl, Eq.symm (show x 2 = 0 from third)]
abbrev CoordinateCopies := example_1_4_3

theorem p031_l28 (origin : Euclidean 3) (plane : Submodule ℝ (Euclidean 3))
    (dimension : Module.finrank ℝ plane = 2) :
    ∃ f : Euclidean 2 → Euclidean 3, Isometry f ∧
      Set.range f = Set.range (fun v : plane => origin + v.val) := by
  let basis := (stdOrthonormalBasis ℝ plane).reindex (finCongr dimension)
  refine ⟨fun x => origin + (basis.repr.symm x).val, isometry_iff_dist_eq.mpr ?_, ?_⟩
  · intro x y
    rw [dist_add_left]
    exact basis.repr.symm.isometry.dist_eq _ _
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨basis.repr.symm x, rfl⟩
  rintro ⟨v, rfl⟩
  exact ⟨basis.repr v, by simp⟩
abbrev AffinePlaneCopy := p031_l28

theorem example_1_4_4 {A : Type*} (f : A → X) (injective : Function.Injective f) :
    ∃ metric : IsMetric (fun a b => dist (f a) (f b)),
      letI := metric.toSpace; Isometry f ∧ Nonempty (A ≃ᵢ Set.range f) := by
  let metric := pullMetric (metricDist X) f injective
  refine ⟨metric, ?_⟩
  letI := metric.toSpace
  have preserves : Isometry f := isometry_iff_dist_eq.mpr fun _ _ => rfl
  exact ⟨preserves, ⟨preserves.isometryEquivOnRange⟩⟩
abbrev InducedIsometricCopy := @example_1_4_4

theorem exercise_1_21 {f : X → Y} (preserves : Isometry f) : Function.Injective f :=
  preserves.injective
abbrev IsometryInjective := @exercise_1_21

theorem exercise_1_23_i (X : Type*) [MetricSpace X] : Nonempty (X ≃ᵢ X) :=
  ⟨IsometryEquiv.refl X⟩
abbrev IsometricReflexive := @exercise_1_23_i

theorem exercise_1_23_ii : Nonempty (X ≃ᵢ Y) → Nonempty (Y ≃ᵢ X)
  | ⟨equivalence⟩ => ⟨equivalence.symm⟩
abbrev IsometricSymmetric := @exercise_1_23_ii

theorem exercise_1_23_iii : Nonempty (X ≃ᵢ Y) → Nonempty (Y ≃ᵢ Z) → Nonempty (X ≃ᵢ Z)
  | ⟨first⟩, ⟨second⟩ => ⟨first.trans second⟩
abbrev IsometricTransitive := @exercise_1_23_iii

end Isometries
end OSearcoid.MetricSpaces.Chapter01
