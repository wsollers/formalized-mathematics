import Zoerich.MathematicalAnalysis1.Chapter01.Sets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! §1.3.1. Physical models specify functions, not deductions of empirical laws. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

noncomputable section

open Set Function

variable {X Y : Type*}

abbrev p033_l13 (A B : Type*) := A → B

theorem p033_l24 (f : X → Y) (y : Y) : y ∈ range f ↔ ∃ x, y = f x := by
  simp [eq_comm]

abbrev p033_l35 (f : X → Y) (x : X) := f x

theorem p033_l47 (f g : X → Y) : f = g ↔ ∀ x, f x = g x := ⟨congrFun, funext⟩

theorem p034_l04 (A : Set X) (f : X → Y) (g : A → Y) :
    A.restrict f = g ↔ ∀ x : A, f x = g x := p033_l47 _ _

theorem p034_l08 (A : Set X) (B : Set Y) (f : A → Y) (h : range f ⊆ B) :
    ∃ g : A → B, ∀ a, (g a : Y) = f a := ⟨fun a => ⟨f a, h ⟨a,rfl⟩⟩, fun _ => rfl⟩

abbrev Radius := {r : ℝ // 0 < r}

def example_1_3_1_l (r : Radius) : Radius :=
  ⟨2 * Real.pi * r.val, by have := r.property; positivity⟩

def example_1_3_1_v (r : Radius) : Radius :=
  ⟨4/3 * Real.pi * r.val^3, by have := r.property; positivity⟩

abbrev example_1_3_2 (Frame : Type*) (c : ℝ) := Function.const Frame c

def example_1_3_3_g (v : ℝ) (p : ℝ × ℝ) := (p.1 - v*p.2, p.2)

def example_1_3_3_l (v c : ℝ) (p : ℝ × ℝ) :=
  ((p.1 - v*p.2) / Real.sqrt (1 - (v/c)^2),
   (p.2 - v/c^2*p.1) / Real.sqrt (1 - (v/c)^2))

theorem example_1_3_4 (x : X) (y : Y) :
    (p032_l04 X Y).1 (x,y) = x ∧ (p032_l04 X Y).2 (x,y) = y := ⟨rfl,rfl⟩

abbrev example_1_3_5 (A : Set X) := Aᶜ

theorem example_1_3_6 (E : Set X) (x : X) :
    (x ∈ E → E.indicator (fun _ => (1 : ℝ)) x = 1) ∧
    (x ∈ Eᶜ → E.indicator (fun _ => (1 : ℝ)) x = 0) := by
  constructor <;> intro h <;> simp_all [Set.indicator]

abbrev example_1_3_7 (x : X) (f : X → Y) := f x

abbrev Curve {S : Type*} [MetricSpace S] (a b : S) :=
  {γ : ℝ → S // ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧
    BoundedVariationOn γ (Icc 0 1) ∧
    (∀ t, t ≤ 0 → γ t = a) ∧ (∀ t, 1 ≤ t → γ t = b)}

def example_1_3_8 {S : Type*} [MetricSpace S] {a b : S} (γ : Curve a b) : ℝ :=
  (eVariationOn γ.val (Icc 0 1)).toReal

abbrev p035_l34 {S : Type*} [MetricSpace S] {a b : S} (γ : Curve a b) :=
  IsMinOn example_1_3_8 univ γ

def example_1_3_9 (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+a)

abbrev p036_l04 (Input Output : Type*) := (ℝ → Input) → (ℝ → Output)

abbrev example_1_3_10_particle := ℝ → Fin 3 → ℝ

abbrev example_1_3_10 (n : ℕ) := ℝ → Fin n → Fin 3 → ℝ

abbrev Config (n : ℕ) := Fin n → Fin 3 → ℝ

abbrev example_1_3_11 {n : ℕ} (Q : Set (Config n)) := Q → ℝ

def example_1_3_12 {n : ℕ} {Q : Set (Config n)} (U : example_1_3_11 Q)
    (K : Config n → ℝ) (Φ : Set (Q × Config n)) (s : Φ) := K s.val.2 + U s.val.1

theorem p036_l17 (n : ℕ) :
    Fintype.card (Fin n × Fin 3) = 3*n ∧
    Fintype.card ((Fin n × Fin 3) ⊕ (Fin n × Fin 3)) = 6*n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  constructor <;> ring

theorem example_1_3_12_obstruction :
    let E : ℝ × ℝ → ℝ := fun p => p.2^2 / 2
    (∀ x v t : ℝ, E (x+t*v,v) = E (x,v)) ∧ E (0,0) ≠ E (0,1) := by
  exact ⟨fun _ _ _ => rfl, by norm_num⟩

theorem example_1_3_12_orbit (E : X → ℝ) (s : ℝ → X)
    (h : ∀ t, E (s t) = E (s 0)) : E '' range s = {E (s 0)} := by
  ext y
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact h t
  · rintro (rfl : y = E (s 0)); exact ⟨_,⟨0,rfl⟩,rfl⟩

abbrev MappingSpace := @p033_l13
abbrev AttainedValues := @p033_l24
abbrev ValueAt := @p033_l35
abbrev PointwiseEquality := @p033_l47
abbrev RestrictionExtension := @p034_l04
abbrev DepartureAndArrival := @p034_l08
abbrev Circumference := @example_1_3_1_l
abbrev BallVolume := @example_1_3_1_v
abbrev FrameIndependentSpeed := @example_1_3_2
abbrev GalileanChange := @example_1_3_3_g
abbrev LorentzChange := @example_1_3_3_l
abbrev ProjectionValues := @example_1_3_4
abbrev ComplementOperator := @example_1_3_5
abbrev CharacteristicValues := @example_1_3_6
abbrev EvaluationFunctional := @example_1_3_7
abbrev LengthFunctional := @example_1_3_8
abbrev ShortestCurve := @p035_l34
abbrev ShiftOperator := @example_1_3_9
abbrev SignalOperator := @p036_l04
abbrev ParticleMotion := @example_1_3_10_particle
abbrev ConfigurationMotion := @example_1_3_10
abbrev PotentialEnergy := @example_1_3_11
abbrev MechanicalEnergy := @example_1_3_12
abbrev ConfigurationAndPhaseCounts := @p036_l17
abbrev DifferentEnergyLevels := @example_1_3_12_obstruction
abbrev EnergyOnReachableStates := @example_1_3_12_orbit

end

end Zoerich.MathematicalAnalysis1.Chapter01
