import Mathlib.Analysis.Complex.Exponential
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Ring

/-! §13.15.15, PDF 949–950. The reflexive transitive closure allows just finite
forward words, including the empty word. Missing powers have coefficient zero;
the coefficients on the support are positive integers. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Polynomial Set

def exercise_13_15_15_orbit (u : ℂ) : Set ℂ :=
  {z | Relation.ReflTransGen (fun x y : ℂ => y = x + 1 ∨ y = u * x) 0 z}

abbrev TranslationRotationOrbit := exercise_13_15_15_orbit

private theorem orbitOrigin (u : ℂ) : 0 ∈ TranslationRotationOrbit u :=
  Relation.ReflTransGen.refl

private theorem orbitTranslate {u z : ℂ} (hz : z ∈ TranslationRotationOrbit u) :
    z + 1 ∈ TranslationRotationOrbit u :=
  Relation.ReflTransGen.tail hz (Or.inl rfl)

private theorem orbitRotate {u z : ℂ} (hz : z ∈ TranslationRotationOrbit u) :
    u * z ∈ TranslationRotationOrbit u :=
  Relation.ReflTransGen.tail hz (Or.inr rfl)

private theorem shiftCoefficientsNonnegative {p : ℤ[X]} (hp : ∀ n, 0 ≤ p.coeff n) :
    ∀ n, 0 ≤ (X * p).coeff n := by
  rintro (_ | n)
  · exact le_of_eq (coeff_X_mul_zero p).symm
  · rw [coeff_X_mul]
    exact hp n

theorem exercise_13_15_15_representation (u z : ℂ) (hz : z ∈ TranslationRotationOrbit u) :
    ∃ p : ℤ[X], (∀ n, 0 ≤ p.coeff n) ∧ aeval u p = z := by
  change Relation.ReflTransGen (fun x y : ℂ => y = x + 1 ∨ y = u * x) 0 z at hz
  induction hz with
  | refl => exact ⟨0, by simp, map_zero _⟩
  | tail _ h ih =>
    obtain ⟨p, hp, he⟩ := ih
    rcases h with rfl | rfl
    · refine ⟨p + 1, ?_, by rw [map_add, map_one, he]⟩
      intro n
      rw [coeff_add, coeff_one]
      exact add_nonneg (hp n) (by split <;> simp)
    · exact ⟨X * p, shiftCoefficientsNonnegative hp, by rw [map_mul, aeval_X, he]⟩

abbrev OrbitPointsHaveNonnegativePolynomialRepresentations := exercise_13_15_15_representation

theorem exercise_13_15_15_example :
    let u := Complex.exp Complex.I
    let w := u * (u * ((0 : ℂ) + 1 + 1 + 1 + 1 + 1)) + 1
    w ∈ TranslationRotationOrbit u ∧ w = 5 * Complex.exp (2 * Complex.I) + 1 := by
  dsimp only
  have h₂ := orbitTranslate (orbitTranslate (orbitOrigin (Complex.exp Complex.I)))
  have h₅ := orbitTranslate (orbitTranslate (orbitTranslate h₂))
  refine ⟨orbitTranslate (orbitRotate (orbitRotate h₅)), ?_⟩
  have h : Complex.exp (2 * Complex.I) = Complex.exp Complex.I ^ 2 := by
    simpa using Complex.exp_nat_mul Complex.I 2
  rw [h]
  ring

abbrev FiveTranslationsTwoRotationsAndAnotherTranslation := exercise_13_15_15_example

theorem exercise_13_15_15_unique {u : ℂ} (hu : Transcendental ℤ u)
    (z : ℂ) (hz : z ∈ TranslationRotationOrbit u) :
    ∃! p : ℤ[X], (∀ n, 0 ≤ p.coeff n) ∧ aeval u p = z := by
  obtain ⟨p, hp, he⟩ := exercise_13_15_15_representation u z hz
  exact ⟨p, ⟨hp, he⟩, fun _ hq => transcendental_iff_injective.mp hu (hq.2.trans he.symm)⟩

abbrev TranscendentalOrbitRepresentationsAreUnique := @exercise_13_15_15_unique

def exercise_13_15_15_R (u : ℂ) : Set ℂ :=
  {z ∈ TranslationRotationOrbit u | ∃ p : ℤ[X],
    (∀ n, 0 ≤ p.coeff n) ∧ p.coeff 0 = 0 ∧ aeval u p = z}

abbrev ZeroConstantOrbitPart := exercise_13_15_15_R

def exercise_13_15_15_T (u : ℂ) : Set ℂ :=
  TranslationRotationOrbit u \ ZeroConstantOrbitPart u

abbrev RemainingOrbitPart := exercise_13_15_15_T

private theorem rotateIntoZeroConstantPart {u z : ℂ} (hz : z ∈ TranslationRotationOrbit u) :
    u * z ∈ ZeroConstantOrbitPart u := by
  obtain ⟨p, hp, he⟩ := exercise_13_15_15_representation u z hz
  exact ⟨orbitRotate hz, X * p, shiftCoefficientsNonnegative hp, coeff_X_mul_zero _,
    by rw [map_mul, aeval_X, he]⟩

private theorem translateIntoRemainingPart {u z : ℂ} (hu : Transcendental ℤ u)
    (hz : z ∈ TranslationRotationOrbit u) : z + 1 ∈ RemainingOrbitPart u := by
  refine ⟨orbitTranslate hz, ?_⟩
  rintro ⟨_, q, _, hq0, hq⟩
  obtain ⟨p, hp, he⟩ := exercise_13_15_15_representation u z hz
  have h : p + 1 = q := transcendental_iff_injective.mp hu (by rw [map_add, map_one, he, hq])
  have hpos : 0 < q.coeff 0 := by
    rw [← h, coeff_add, coeff_one_zero]
    exact add_pos_of_nonneg_of_pos (hp 0) zero_lt_one
  exact hpos.ne' hq0

theorem exercise_13_15_15_images {u : ℂ} (hu : Transcendental ℤ u) :
    (fun z => z + 1) '' TranslationRotationOrbit u = RemainingOrbitPart u ∧
    (fun z => u * z) '' TranslationRotationOrbit u = ZeroConstantOrbitPart u ∧
    Disjoint (ZeroConstantOrbitPart u) (RemainingOrbitPart u) ∧
    TranslationRotationOrbit u = ZeroConstantOrbitPart u ∪ RemainingOrbitPart u := by
  have lastStep (z : ℂ) (hz : z ∈ TranslationRotationOrbit u) :
      z ∈ (fun w => w + 1) '' TranslationRotationOrbit u ∨
      z ∈ (fun w => u * w) '' TranslationRotationOrbit u := by
    change Relation.ReflTransGen (fun x y : ℂ => y = x + 1 ∨ y = u * x) 0 z at hz
    rcases hz.cases_tail with rfl | ⟨w, hw, rfl | rfl⟩
    · exact Or.inr ⟨0, orbitOrigin u, mul_zero _⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact translateIntoRemainingPart hu hz
  · intro z hz
    rcases lastStep z hz.1 with h | ⟨w, hw, rfl⟩
    · exact h
    · exact (hz.2 (rotateIntoZeroConstantPart hw)).elim
  · rintro _ ⟨z, hz, rfl⟩
    exact rotateIntoZeroConstantPart hz
  · intro z hz
    rcases lastStep z hz.1 with ⟨w, hw, rfl⟩ | h
    · exact ((translateIntoRemainingPart hu hw).2 hz).elim
    · exact h
  · exact fun _ hz ht => ht.2 hz
  · ext z
    constructor
    · intro hz
      by_cases hr : z ∈ ZeroConstantOrbitPart u
      · exact Or.inl hr
      · exact Or.inr ⟨hz, hr⟩
    · rintro (hr | ht)
      · exact hr.1
      · exact ht.1

abbrev TranslationAndRotationPartitionTheOrbit := @exercise_13_15_15_images

end Bruckner.ElementaryRealAnalysis.Chapter13
