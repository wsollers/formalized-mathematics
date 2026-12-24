import Tao.Analysis2.Chapter08.SimpleFunctions

/-! Lemma 8.1.4. Fibres on Ω form a finite measurable partition.
The optional zero coefficient can be retained when refining two
partitions for the proof of additivity. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical Function

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ}

def level (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) (c : ℝ) :=
  {x ∈ Ω | f x = c}

theorem measurableLevel (hf : MeasurableOnDomain Ω f) (c : ℝ) :
    Lebesgue (level Ω f c) := by
  have he : level Ω f c = Ω \ (Ω ∩ f ⁻¹' ({c} : Set ℝ)ᶜ) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [level,hx]
  rw [he]
  exact measurableDifference (measurableDomain hf) (hf _ isClosed_singleton.isOpen_compl)

structure Pieces (Ω : Set (Coordinates n)) (I : Type) where
  sets : I → Set (Coordinates n)
  measurable : ∀ i, Lebesgue (sets i)
  subset : ∀ i, sets i ⊆ Ω
  disjoint : Pairwise (Disjoint on sets)

variable {I : Type}

def levelPieces (hf : SimpleOn Ω f) : Pieces Ω (f '' Ω) where
  sets a := level Ω f a
  measurable _ := measurableLevel hf.1 _
  subset _ _ hx := hx.1
  disjoint := by
    intro i j h
    exact disjoint_left.mpr fun _ hi hj => h (Subtype.ext (hi.2.symm.trans hj.2))

theorem coverByLevels (hf : SimpleOn Ω f) (x) (hx : x ∈ Ω) :
    ∃ i, x ∈ (levelPieces hf).sets i :=
  ⟨⟨f x,mem_image_of_mem _ hx⟩,hx,rfl⟩

variable [Fintype I]

def Pieces.sum (P : Pieces Ω I) (c : I → ℝ) (x : Coordinates n) : ℝ :=
  ∑ i, c i * characteristic (P.sets i) x

theorem Pieces.sumOnPiece (P : Pieces Ω I) (c : I → ℝ) {x : Coordinates n}
    {i : I} (hx : x ∈ P.sets i) : P.sum c x = c i := by
  unfold Pieces.sum
  rw [Finset.sum_eq_single i]
  · simp [characteristic,hx]
  · intro j _ hj
    have h : x ∉ P.sets j := disjoint_left.mp (P.disjoint hj.symm) hx
    simp [characteristic,h]
  · simp

theorem Pieces.sumOutside (P : Pieces Ω I) (c : I → ℝ) {x : Coordinates n}
    (hx : ∀ i, x ∉ P.sets i) : P.sum c x = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [characteristic,hx i]

theorem lemma_8_1_4 (hf : SimpleOn Ω f) :
    letI := hf.2.fintype
    EqOn f ((levelPieces hf).sum Subtype.val) Ω := by
  letI := hf.2.fintype
  intro x hx
  exact ((levelPieces hf).sumOnPiece Subtype.val
    (i := ⟨f x,mem_image_of_mem _ hx⟩) ⟨hx,rfl⟩).symm

abbrev SimpleAsDisjointSum := @lemma_8_1_4
abbrev exercise_8_1_2 := @lemma_8_1_4
abbrev VerifyDisjointSum := @exercise_8_1_2

end

end Tao.Analysis2.Chapter08
