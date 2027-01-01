import Mathlib.Topology.Instances.CantorSet
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set

abbrev definition_6_1_1 {n : ℕ} (X : Fin n → Type*) := ∀ i, X i
abbrev FiniteProduct := @definition_6_1_1

abbrev p208_l21 (X : ℕ → Type*) := ∀ i, X i
abbrev CountableProduct := p208_l21

variable {ι : Type*} {X : ι → Type*}

abbrev p208_l27 (i : ι) (x : ∀ j, X j) := x i
abbrev FactorProjection := @p208_l27

theorem example_6_1_2_i {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    p208_l27 k x = x k := rfl
abbrev RealTupleCoordinate := @example_6_1_2_i

theorem example_6_1_2_ii_singleton (X : ℕ → Type*) [∀ i, Unique (X i)] :
    ∃! x : p208_l21 X, True :=
  ⟨fun i => default, trivial, fun _ _ => funext fun _ => Subsingleton.elim _ _⟩
abbrev SingletonFactorsGiveOnePoint := @example_6_1_2_ii_singleton

theorem example_6_1_2_ii_empty (X : ℕ → Type*) (i : ℕ) [IsEmpty (X i)] :
    IsEmpty (p208_l21 X) :=
  ⟨fun x => isEmptyElim (x i)⟩
abbrev EmptyFactorGivesEmptyProduct := @example_6_1_2_ii_empty

def digit (bit : Bool) : Fin 3 := cond bit 2 0

def ternary (bits : ℕ → Bool) : ℝ :=
  ∑' i, ((digit (bits i)).val : ℝ) / 3 ^ (i+1)

lemma ternary_eq (bits : ℕ → Bool) :
    ternary bits = (cantorSetEquivNatToBool.symm bits).val := by
  change _ = Real.ofDigits (digit ∘ bits)
  simp [ternary, Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv, Function.comp_def]

theorem example_6_1_2_iii :
    (∀ bits, ternary bits ∈ Icc (0 : ℝ) 1) ∧ Function.Injective ternary ∧
      range ternary = cantorSet := by
  refine ⟨?_, ?_, ?_⟩
  · intro bits
    rw [ternary_eq]
    exact cantorSet_subset_unitInterval (cantorSetEquivNatToBool.symm bits).property
  · intro left right same
    rw [ternary_eq, ternary_eq] at same
    exact cantorSetEquivNatToBool.symm.injective (Subtype.ext same)
  · ext x
    constructor
    · rintro ⟨bits, rfl⟩
      rw [ternary_eq]
      exact Subtype.property _
    · intro member
      exact ⟨cantorSetEquivNatToBool ⟨x, member⟩, by rw [ternary_eq, Equiv.symm_apply_apply]⟩
abbrev TernaryEmbeddingAndRange := example_6_1_2_iii

variable (A B : ∀ i, Set (X i))

theorem p209_l20_inter :
    (univ.pi A ∩ univ.pi B) = univ.pi (fun i => A i ∩ B i) := by
  ext x
  simp [Set.mem_pi, forall_and]
abbrev ProductIntersection := @p209_l20_inter

theorem p209_l20_union :
    (univ.pi A ∪ univ.pi B) ⊆ univ.pi (fun i => A i ∪ B i) := by
  rintro x (left | right) i inside
  · exact Or.inl (left i inside)
  · exact Or.inr (right i inside)
abbrev ProductUnionInclusion := @p209_l20_union

def p209_l40 (i : ι) (S : Set (X i)) : Set (∀ j, X j) := p208_l27 i ⁻¹' S
abbrev Cylinder := @p209_l40

theorem p209_l42 (i : ι) : p209_l40 i (A i) = ({i} : Set ι).pi A := by
  ext x
  simp [p209_l40, p208_l27, Set.mem_pi]
abbrev CylinderRestrictsOneCoordinate := @p209_l42

-- One shared product of free factors, because of Errata Vasudeva-047.
theorem p209_l46 (indices : Finset ι) :
    (indices : Set ι).pi A = ⋂ i ∈ indices, p209_l40 i (A i) := by
  ext x
  simp [Set.mem_pi, p209_l40, p208_l27]
abbrev FiniteCylinderIntersection := @p209_l46

-- The free coordinates are one Boolean and an infinite tail of singletons.
theorem p209_l52_counterexample :
    let free := Bool × (ℕ → Unit)
    ¬ Nonempty ((Unit × Unit × free) ≃ ((Unit × free) × (Unit × free))) := by
  intro free
  letI : Fintype (ℕ → Unit) := Fintype.ofEquiv Unit (Equiv.ofUnique _ _)
  rintro ⟨bijective⟩
  have equal := Fintype.card_congr bijective
  have tailSize : Fintype.card (ℕ → Unit) = 1 :=
    (Fintype.card_congr (Equiv.ofUnique _ Unit)).trans Fintype.card_unit
  norm_num [free, tailSize] at equal
abbrev DuplicatingFreeCoordinatesChangesCardinality := p209_l52_counterexample

theorem p209_l62 : univ.pi A = ⋂ i, p209_l40 i (A i) := by
  ext x
  simp [Set.mem_pi, p209_l40, p208_l27]
abbrev ProductAsCylinderIntersection := @p209_l62

theorem p209_l64 (i : ι) (S : Set (X i)) :
    (p209_l40 i S)ᶜ = p209_l40 i Sᶜ := rfl
abbrev CylinderComplement := @p209_l64

theorem p209_l65 : (univ.pi A)ᶜ = ⋃ i, p209_l40 i (A i)ᶜ := by
  rw [p209_l62, compl_iInter] <;> rfl
abbrev ProductComplement := @p209_l65

end Vasudeva.MetricSpaces.Chapter06
