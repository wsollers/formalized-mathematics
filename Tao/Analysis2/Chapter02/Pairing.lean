import Tao.Analysis2.Chapter02.Restrictions
import Tao.Analysis2.Chapter01.FiniteConvergence

/-! §2.2. Euclidean coordinate tests and real operations (PDF 40–42). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Filter Set Topology
open scoped Classical

variable {X Y Z : Type*} {d : X → X → ℝ} {n : ℕ}

def p040_l30 (f : X → Y) (g : X → Z) : X → Y × Z := fun x => (f x, g x)
abbrev Pairing := @p040_l30

def realPair (f g : X → ℝ) (x : X) : Coordinates 2 := ![f x, g x]

theorem p040_l33 (x : ℝ) :
    realPair (fun t => t ^ 2 + 3) (fun t => 4 * t) x = ![x ^ 2 + 3, 4 * x] := rfl
abbrev PolynomialPairing := p040_l33

theorem euclideanLimit (u : ℕ → Coordinates n) (a : Coordinates n) :
    ConvergesIn euclideanDistance 1 u a ↔
      ∀ i, ConvergesIn RealDistance 1 (fun k => u k i) (a i) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ i => Fin.elim0 i, fun _ ε hε =>
      ⟨1, by simp, fun k _ => by simpa [euclideanDistance] using hε.le⟩⟩
  · letI : NeZero n := ⟨hn⟩
    obtain ⟨he, ht, hs⟩ := proposition_1_1_18 1 u a
    exact he.trans (ht.trans (hs.trans (forall_congr' fun i => (remark_1_1_15 ..).symm)))

theorem coordinateContinuityAt (hd : MetricLaws d) (f : X → Coordinates n) (x : X) :
    ContinuousAtIn d euclideanDistance f x ↔
      ∀ i, ContinuousAtIn d RealDistance (fun y => f y i) x := by
  rw [(theorem_2_1_4 hd (example_1_1_6 n) f x).1]
  simp_rw [(theorem_2_1_4 hd example_1_1_4 _ x).1]
  exact ⟨fun h i u hu => (euclideanLimit _ _).mp (h u hu) i,
    fun h u hu => (euclideanLimit _ _).mpr fun i => h i u hu⟩

theorem coordinateContinuity (hd : MetricLaws d) (f : X → Coordinates n) :
    ContinuousIn d euclideanDistance f ↔
      ∀ i, ContinuousIn d RealDistance (fun y => f y i) :=
  ⟨fun h i x => (coordinateContinuityAt hd f x).mp (h x) i,
    fun h x => (coordinateContinuityAt hd f x).mpr fun i => h i x⟩

theorem lemma_2_2_1_a (hd : MetricLaws d) (f g : X → ℝ) (x : X) :
    (ContinuousAtIn d RealDistance f x ∧ ContinuousAtIn d RealDistance g x) ↔
      ContinuousAtIn d euclideanDistance (realPair f g) x := by
  rw [coordinateContinuityAt hd]
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2, fun h => ⟨h 0, h 1⟩⟩

abbrev PairContinuousAt := @lemma_2_2_1_a
abbrev exercise_2_2_1_a := @lemma_2_2_1_a
abbrev VerifyPairContinuousAt := @exercise_2_2_1_a

theorem lemma_2_2_1_b (hd : MetricLaws d) (f g : X → ℝ) :
    (ContinuousIn d RealDistance f ∧ ContinuousIn d RealDistance g) ↔
      ContinuousIn d euclideanDistance (realPair f g) :=
  ⟨fun h x => (lemma_2_2_1_a hd f g x).mp ⟨h.1 x, h.2 x⟩,
    fun h => ⟨fun x => ((lemma_2_2_1_a hd f g x).mpr (h x)).1,
      fun x => ((lemma_2_2_1_a hd f g x).mpr (h x)).2⟩⟩

abbrev PairContinuous := @lemma_2_2_1_b
abbrev exercise_2_2_1_b := @lemma_2_2_1_b
abbrev VerifyPairContinuous := @exercise_2_2_1_b

theorem binaryOperation (op : ℝ → ℝ → ℝ)
    (preservesLimits : ∀ {a b : ℕ → ℝ} {x y : ℝ},
      Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 y) →
      Tendsto (fun k => op (a k) (b k)) atTop (𝓝 (op x y))) :
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates 2 => op (z 0) (z 1)) := by
  apply (theorem_2_1_5 (example_1_1_6 _) example_1_1_4 _).1.mpr
  intro z u converges
  have coordinates := (euclideanLimit _ _).mp converges
  have first := convergenceBridge.mp (coordinates 0)
  have second := convergenceBridge.mp (coordinates 1)
  exact convergenceBridge.mpr (preservesLimits first second)

abbrev DivisionDomain := {z : Coordinates 2 | z 1 ≠ 0}
abbrev divisionMetric (z w : DivisionDomain) := euclideanDistance z.val w.val

theorem lemma_2_2_2 (c : ℝ) :
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates 2 => z 0 + z 1) ∧
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates 2 => z 0 - z 1) ∧
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates 2 => z 0 * z 1) ∧
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates 2 => max (z 0) (z 1)) ∧
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates 2 => min (z 0) (z 1)) ∧
    ContinuousIn divisionMetric RealDistance (fun z => z.val 0 / z.val 1) ∧
    ContinuousIn RealDistance RealDistance (fun x => c * x) := by
  refine ⟨binaryOperation (· + ·) (fun left right => left.add right),
    binaryOperation (· - ·) (fun left right => left.sub right),
    binaryOperation (· * ·) (fun left right => left.mul right),
    binaryOperation max (fun left right => left.max right),
    binaryOperation min (fun left right => left.min right), ?_, ?_⟩
  · apply (theorem_2_1_5 (example_1_1_5 (example_1_1_6 _) DivisionDomain) example_1_1_4 _).1.mpr
    intro z u converges
    have coordinates := (euclideanLimit (fun k => (u k).val) z.val).mp converges
    have numerator := convergenceBridge.mp (coordinates 0)
    have denominator := convergenceBridge.mp (coordinates 1)
    exact convergenceBridge.mpr (numerator.div denominator z.property)
  · apply (theorem_2_1_5 example_1_1_4 example_1_1_4 _).1.mpr
    intro x u converges
    exact convergenceBridge.mpr ((convergenceBridge.mp converges).const_mul c)

abbrev RealOperationsContinuous := lemma_2_2_2
abbrev exercise_2_2_2 := lemma_2_2_2
abbrev VerifyRealOperationsContinuous := exercise_2_2_2

end

end Tao.Analysis2.Chapter02
