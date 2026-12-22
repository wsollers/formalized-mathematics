import Mathlib.InformationTheory.Hamming
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter31
variable {F : Type*} [Field F] [Finite F] {n : ℕ}

def p538_l13 (K : Type*) [Field K] [Finite K] (m k : ℕ) :=
  {C : Submodule K (Fin m → K) // Module.finrank K C = k}
abbrev LinearCode := @p538_l13

theorem p538_l23 {k : ℕ} (C : Submodule F (Fin n → F)) (h : Module.finrank F C = k) :
    Nat.card C = Nat.card F ^ k := by rw [Module.natCard_eq_pow_finrank (K := F), h]
abbrev CodeCardinality := @p538_l23

theorem p538_l26 (C : Submodule F (Fin n → F)) (x y : Fin n → F) (hx : x ∈ C) (hy : y ∈ C) (a : F) :
    x + y ∈ C ∧ a • x ∈ C := ⟨C.add_mem hx hy, C.smul_mem a hx⟩
abbrev CodeClosure := @p538_l26

variable [DecidableEq F]

abbrev p539_l13 (u v : Fin n → F) := hammingDist u v
abbrev WordDistance := @p539_l13

abbrev p539_l15 (v : Fin n → F) := hammingNorm v
abbrev WordWeight := @p539_l15

def p539_l16 (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  IsLeast {k | ∃ v ∈ C, v ≠ (0 : Fin n → F) ∧ hammingNorm v = k} d
abbrev MinimumCodeWeight := @p539_l16

theorem example_31_5  :
    let s : Fin 7 → ZMod 2 := ![0, 0, 1, 0, 1, 1, 1]
    let t : Fin 7 → ZMod 2 := ![0, 1, 0, 1, 0, 1, 1]
    let u : Fin 7 → ZMod 2 := ![1, 0, 0, 1, 1, 0, 1]
    let v : Fin 7 → ZMod 2 := ![1, 1, 0, 1, 1, 0, 1]
    hammingDist s t = 4 ∧ hammingDist s u = 4 ∧ hammingDist s v = 5 ∧ hammingDist u v = 1 ∧
    hammingNorm s = 4 ∧ hammingNorm t = 4 ∧ hammingNorm u = 4 ∧ hammingNorm v = 5 := by decide
abbrev SevenBitDistances := @example_31_5

theorem theorem_31_1 (u v w : Fin n → F) : hammingDist u v ≤ hammingDist u w + hammingDist w v ∧
    hammingDist u v = hammingNorm (u - v) := by
  refine ⟨hammingDist_triangle u w v, ?_⟩
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_add_neg, add_comm]
abbrev HammingMetricLaws := @theorem_31_1

theorem theorem_31_2 (C : Submodule F (Fin n → F)) (t : ℕ)
    (h : ∀ c ∈ C, c ≠ (0 : Fin n → F) → 2 * t + 1 ≤ hammingNorm c)
    (u v : Fin n → F) (hu : u ∈ C) :
    (hammingDist u v ≤ t → ∀ w ∈ C, w ≠ u → hammingDist u v < hammingDist w v) ∧
    (0 < hammingDist u v → hammingDist u v ≤ 2 * t → v ∉ C) := by
  constructor
  · intro ht w hw hne
    have hlo := h _ (C.sub_mem hw hu) (sub_ne_zero.mpr hne)
    have hhi := hammingDist_triangle_right w u v
    rw [(theorem_31_1 w u v).2] at hhi
    omega
  · intro hp ht hv
    have hlo := h _ (C.sub_mem hu hv) (sub_ne_zero.mpr (hammingDist_pos.mp hp))
    rw [← (theorem_31_1 u v v).2] at hlo
    omega
abbrev CorrectionAndDetection := @theorem_31_2

def p546_l29 (C : Submodule F (Fin n → F)) (w e : Fin n → F) : Prop :=
  w - e ∈ C ∧ ∀ v : Fin n → F, w - v ∈ C → hammingNorm e ≤ hammingNorm v
abbrev CosetLeader := @p546_l29

theorem theorem_31_4 (C : Submodule F (Fin n → F)) (w e : Fin n → F) (h : p546_l29 C w e) :
    w - e ∈ C ∧ ∀ c ∈ C, hammingDist w (w - e) ≤ hammingDist w c := by
  refine ⟨h.1, fun c hc => ?_⟩
  rw [(theorem_31_1 w (w - e) w).2, sub_sub_cancel, (theorem_31_1 w c w).2]
  exact h.2 (w - c) (by simpa using hc)
abbrev CosetLeaderNearest := @theorem_31_4

abbrev p548_l10 {m : ℕ} (H : (Fin n → F) →ₗ[F] (Fin m → F)) (u : Fin n → F) := H u
abbrev Syndrome := @p548_l10

theorem theorem_31_5 {m : ℕ} (C : Submodule F (Fin n → F)) (H : (Fin n → F) →ₗ[F] (Fin m → F))
    (h : LinearMap.ker H = C) (u v : Fin n → F) : u - v ∈ C ↔ p548_l10 H u = p548_l10 H v := by
  change u - v ∈ C ↔ H u = H v
  rw [← h, LinearMap.mem_ker, map_sub, sub_eq_zero]
abbrev EqualSyndromes := @theorem_31_5

theorem exercise_31_2  :
    hammingDist (![1, 1, 0, 1] : Fin 4 → ℕ) ![0, 1, 1, 1] = 2 ∧
    hammingDist (![0, 2, 2, 0] : Fin 4 → ℕ) ![1, 1, 2, 2] = 3 ∧
    hammingDist (![1, 1, 1, 0, 1] : Fin 5 → ℕ) ![0, 0, 1, 1, 1] = 3 := by decide
abbrev ThreeDistanceComputations := @exercise_31_2

theorem exercise_31_4_a (u v : Fin n → F) : hammingDist u v = hammingDist v u := hammingDist_comm u v
abbrev DistanceSymmetric := @exercise_31_4_a

theorem exercise_31_4_b (u v : Fin n → F) : hammingDist u v = 0 ↔ u = v := hammingDist_eq_zero
abbrev DistanceSeparates := @exercise_31_4_b

theorem exercise_31_4_c (u v w : Fin n → F) : hammingDist u v = hammingDist (u + w) (v + w) := by
  rw [(theorem_31_1 u v w).2, (theorem_31_1 (u + w) (v + w) w).2, add_sub_add_right_eq_sub]
abbrev DistanceTranslationInvariant := @exercise_31_4_c

theorem exercise_31_4 (u v w : Fin n → F) :
    hammingDist u v = hammingDist v u ∧ (hammingDist u v = 0 ↔ u = v) ∧
    hammingDist u v = hammingDist (u + w) (v + w) :=
  ⟨exercise_31_4_a u v, exercise_31_4_b u v, exercise_31_4_c u v w⟩
abbrev HammingDistanceProperties := @exercise_31_4

theorem exercise_31_15 (C : Submodule F (Fin n → F)) (u v : Fin n → F) :
    (∃ e, p546_l29 C u e ∧ u - e = v) ↔ p546_l29 C u (u - v) := by
  constructor
  · rintro ⟨e, he, rfl⟩
    rwa [sub_sub_cancel]
  · exact fun h => ⟨_, h, sub_sub_cancel _ _⟩
abbrev DecodingWithChosenLeader := @exercise_31_15

end Gallian.ContemporaryAbstractAlgebra.Chapter31
