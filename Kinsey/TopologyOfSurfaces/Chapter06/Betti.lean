import Kinsey.TopologyOfSurfaces.Chapter06.Orientation
import Kinsey.TopologyOfSurfaces.Chapter06.Components
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

open Module

theorem p147_l11 (I : Type) [Fintype I] :
    finrank ℤ (Chain I) = Fintype.card I := by simp [Chain,definition_6_2]
abbrev ChainRankCountsCells := p147_l11

theorem p147_l14 (V E F : Type) [Fintype V] [Fintype E] [Fintype F] :
    Chapter05.euler (Fintype.card V) (Fintype.card E) (Fintype.card F) =
      (finrank ℤ (Chain V) : ℤ) - finrank ℤ (Chain E) + finrank ℤ (Chain F) := by
  rw [p147_l11,p147_l11,p147_l11] <;> rfl
abbrev TwoDimensionalChainEuler := p147_l14

def alternatingRanks (n : ℕ) (c : ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), (-1 : ℤ)^i * c i

theorem p147_l16 (I : ℕ → Type) [∀ i, Fintype (I i)] (n : ℕ) :
    alternatingRanks n (fun i => Fintype.card (I i)) =
      alternatingRanks n (fun i => finrank ℤ (Chain (I i))) := by
  simp only [p147_l11]
abbrev ChainEulerSum := p147_l16

variable {U C L : Type} [AddCommGroup U] [AddCommGroup C] [AddCommGroup L]
  (d : C →ₗ[ℤ] L) (b : U →ₗ[ℤ] C)

theorem p148_l10 [Module.Finite ℤ C] :
    finrank ℤ C = finrank ℤ (LinearMap.ker d) + finrank ℤ (LinearMap.range d) := by
  rw [add_comm,← d.quotKerEquivRange.finrank_eq]
  exact (Submodule.finrank_quotient_add_finrank _).symm
abbrev IntegralRankNullity := @p148_l10

def definition_6_23 := finrank ℤ (Homology d b)
abbrev Betti := @definition_6_23

theorem p148_l13 [Module.Finite ℤ C] (sq : ∀ y, d (b y) = 0) :
    finrank ℤ (LinearMap.ker d) = Betti d b + finrank ℤ (LinearMap.range b) := by
  have e : relations d b ≃ₗ[ℤ] LinearMap.range b :=
    Submodule.submoduleOfEquivOfLe (exercise_6_8 d b sq)
  rw [← e.finrank_eq]
  exact (Submodule.finrank_quotient_add_finrank (relations d b)).symm
abbrev BettiPlusBoundaryRank := @p148_l13

lemma telescopeRanks (c h r : ℕ → ℕ) (n : ℕ)
    (hc : ∀ k, c k = h k + r (k+1) + r k) :
    alternatingRanks n c = alternatingRanks n h + r 0 + (-1 : ℤ)^n * r (n+1) := by
  induction n with
  | zero => simp [alternatingRanks,hc] <;> ring
  | succ n ih =>
    unfold alternatingRanks at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f := fun i => (-1 : ℤ)^i * h i),ih,
      hc (n+1),pow_succ]
    push_cast
    ring

theorem theorem_6_24 (I : ℕ → Type) [∀ k, Fintype (I k)] (n : ℕ)
    [IsEmpty (I (n+1))] (D : ∀ k, Chain (I k) →ₗ[ℤ] Chain (I (k-1)))
    (bottom : D 0 = 0) (sq : ∀ k x, D k (D (k+1) x) = 0) :
    alternatingRanks n (fun k => Fintype.card (I k)) =
      alternatingRanks n (fun k => Betti (D k) (D (k+1))) := by
  haveI : Subsingleton (Chain (I (n+1))) :=
    ⟨fun x y => Finsupp.ext fun j => isEmptyElim j⟩
  rw [p147_l16]
  have eq (k) : finrank ℤ (Chain (I k)) =
      Betti (D k) (D (k+1)) + finrank ℤ (LinearMap.range (D (k+1))) +
        finrank ℤ (LinearMap.range (D k)) := by
    exact (p148_l10 (D k)).trans (congrArg (fun r => r + finrank ℤ (LinearMap.range (D k)))
      (p148_l13 (D k) (D (k+1)) (sq k)))
  have h := telescopeRanks (fun k => finrank ℤ (Chain (I k)))
    (fun k => Betti (D k) (D (k+1))) (fun k => finrank ℤ (LinearMap.range (D k))) n eq
  have rankZero (k : ℕ) (emptyRange : LinearMap.range (D k) = ⊥) :
      finrank ℤ (LinearMap.range (D k)) = 0 := by
    rw [emptyRange]
    exact finrank_bot _ _
  have bottomRank := rankZero 0 (LinearMap.range_eq_bot.mpr bottom)
  have topRank := rankZero (n+1) (computation_6_15_4a (D (n+1)))
  simpa only [bottomRank,topRank,Nat.cast_zero,mul_zero,add_zero] using h
abbrev IntegralEulerPoincare := theorem_6_24

theorem p148_l30 {U' C' L' : Type} [AddCommGroup U'] [AddCommGroup C'] [AddCommGroup L']
    (d' : C' →ₗ[ℤ] L') (b' : U' →ₗ[ℤ] C') (e : Homology d b ≃ₗ[ℤ] Homology d' b') :
    Betti d b = Betti d' b' := e.finrank_eq
abbrev BettiRespectsIsomorphisms := @p148_l30

theorem p148_l32 {I E : Type} (s : Sides I E) (i : I) (hc : s.connected) :
    (Betti s.boundary (0 : Null →ₗ[ℤ] (I → ℤ)) = 1 ↔ s.coherent) ∧
    (Betti s.boundary (0 : Null →ₗ[ℤ] (I → ℤ)) = 0 ↔ ¬ s.coherent) := by
  by_cases ho : s.coherent
  · obtain ⟨e⟩ := (s.theorem_6_20_coherent i hc ho).2
    have h : Betti s.boundary (0 : Null →ₗ[ℤ] (I → ℤ)) = 1 :=
      e.finrank_eq.trans (by simp)
    simp [h,ho]
  · obtain ⟨e⟩ := (s.theorem_6_20_incoherent hc ho).2
    have h : Betti s.boundary (0 : Null →ₗ[ℤ] (I → ℤ)) = 0 :=
      e.finrank_eq.trans (by simp [Null])
    simp [h,ho]
abbrev SecondBettiDetectsCoherentSigns := @p148_l32

theorem p149_l02 {V E R : Type} [Fintype E] [Fintype R] (L : Chapter05.Links V E)
    (label : V → R) (onto : Function.Surjective label)
    (hc : ∀ x y, label x = label y ↔ Chapter05.Reach L Finset.univ x y) :
    Betti (0 : Chain V →ₗ[ℤ] Null) (incidence L) = Fintype.card R := by
  obtain ⟨e⟩ := (p142_l20 L label onto hc).2
  exact e.finrank_eq.trans (p147_l11 R)
abbrev ZerothBettiCountsComponents := @p149_l02

theorem exercise_6_16_17_3 :
    Chapter05.euler 7 6 1 = 2 ∧
      Nonempty (Quotient (Setoid.ker Chapter04.zipper) ≃ₜ Chapter01.Globe) :=
  Chapter05.exercise_5_10_17_3
abbrev NestedPolygonIsSphere := exercise_6_16_17_3

/-- Cell dimensions with repetitions, including both vertices of S⁰. -/
def sphereDegrees (n : ℕ) : List ℕ := [0,n]
def ballDegrees : ℕ → List ℕ
  | 0 => [0]
  | n+1 => sphereDegrees n ++ [n+1]
def degreeEuler (l : List ℕ) : ℤ := (l.map fun k => (-1 : ℤ)^k).sum

theorem exercise_6_17 (n : ℕ) : degreeEuler (ballDegrees n) = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [degreeEuler,ballDegrees,sphereDegrees,pow_succ] <;> ring
abbrev BallEuler := exercise_6_17

theorem exercise_6_18_odd {n : ℕ} (h : Odd n) : degreeEuler (sphereDegrees n) = 0 := by
  simp [degreeEuler,sphereDegrees,h.neg_one_pow]
abbrev OddSphereEuler := @exercise_6_18_odd

theorem exercise_6_18_even {n : ℕ} (h : Even n) : degreeEuler (sphereDegrees n) = 2 := by
  norm_num [degreeEuler,sphereDegrees,h.neg_one_pow]
abbrev EvenSphereEuler := @exercise_6_18_even

end
end Kinsey.TopologyOfSurfaces.Chapter06
