import Mathlib.Data.PNat.Interval
import Mathlib.Data.PNat.Order
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology
variable {X : Type*}

def definition_2_1_1 (family : Set (Set X)) : Prop :=
  ∅ ∈ family ∧ univ ∈ family ∧
  (∀ U ∈ family, ∀ V ∈ family, U ∩ V ∈ family) ∧
  (∀ parts ⊆ family, parts.Nonempty → ⋃₀ parts ∈ family)
abbrev IsTopology := @definition_2_1_1

theorem p029_l20 (family : Set (Set X)) :
    IsTopology family ↔ ∃ topology : TopologicalSpace X, ∀ U, U ∈ family ↔ IsOpen[topology] U := by
  constructor
  · rintro ⟨empty, whole, binary, unions⟩
    refine ⟨{ IsOpen := (· ∈ family), isOpen_univ := whole
              isOpen_inter := fun U V first second => binary U first V second
              isOpen_sUnion := ?_ }, fun _ => Iff.rfl⟩
    intro parts members
    rcases parts.eq_empty_or_nonempty with rfl | inhabited
    · simpa using empty
    exact unions parts (fun U member => members U member) inhabited
  · rintro ⟨topology, agrees⟩
    letI := topology
    exact ⟨(agrees _).2 isOpen_empty, (agrees _).2 isOpen_univ,
      fun U first V second => (agrees _).2 (((agrees U).1 first).inter ((agrees V).1 second)),
      fun _ included _ => (agrees _).2 (isOpen_sUnion fun U member => (agrees U).1 (included member))⟩
abbrev OpenFamilyCharacterization := @p029_l20

theorem p029_l22 [TopologicalSpace X] (parts : Set (Set X)) (finite : parts.Finite)
    (members : ∀ U ∈ parts, IsOpen U) : IsOpen (⋂₀ parts) :=
  finite.isOpen_sInter members
abbrev FiniteOpenIntersection := @p029_l22

theorem example_2_1_1 (X : Type*) : IsTopology ({∅, univ} : Set (Set X)) :=
  (p029_l20 _).2 ⟨⊤, fun U => (TopologicalSpace.isOpen_top_iff U).symm⟩
abbrev IndiscreteFamily := example_2_1_1

theorem p030_l17 : IsTopology ({∅, univ} : Set (Set (Fin 4))) := example_2_1_1 _
abbrev FourPointIndiscrete := p030_l17

theorem example_2_1_2 (X : Type*) : IsTopology (univ : Set (Set X)) :=
  (p029_l20 _).2 ⟨⊥, fun _ => Iff.rfl⟩
abbrev DiscreteFamily := example_2_1_2

theorem example_2_1_3 (U : Set X) :
    IsOpen[.cofinite] U ↔ U = ∅ ∨ Uᶜ.Finite := by
  change (U.Nonempty → Uᶜ.Finite) ↔ _
  rw [nonempty_iff_ne_empty, or_iff_not_imp_left]
abbrev CofiniteOpens := @example_2_1_3

theorem p030_l42 (X : Type*) [Finite X] : (TopologicalSpace.cofinite : TopologicalSpace X) = ⊥ :=
  bot_unique fun U _ => (example_2_1_3 U).2 (.inr (toFinite _))
abbrev FiniteCofiniteDiscrete := p030_l42

theorem example_2_1_4 :
    let tails := fun n : ℕ+ => insert (1 : ℕ+) (Ici n)
    (∀ n, IsOpen[.cofinite] (tails n)) ∧ (⋂ n, tails n) = {1} ∧
      ¬ IsOpen[.cofinite] ({1} : Set ℕ+) := by
  intro tails
  refine ⟨fun n => (example_2_1_3 _).2 (.inr ((finite_Icc (1 : ℕ+) n).subset ?_)), ?_, ?_⟩
  · intro point outside
    exact ⟨point.property, le_of_not_ge fun above => outside (.inr above)⟩
  · ext point
    simp only [mem_iInter, tails, mem_insert_iff, mem_Ici, mem_singleton_iff]
    obtain ⟨larger, above⟩ := exists_gt point
    exact ⟨fun every => (every larger).resolve_right (not_le.mpr above), fun equal _ => .inl equal⟩
  · exact fun opened => (finite_singleton (1 : ℕ+)).infinite_compl (opened (singleton_nonempty _))
abbrev CofiniteInfiniteIntersection := example_2_1_4

theorem example_2_1_5 (X : Type*) [Infinite X] :
    ¬ IsTopology {U : Set X | U.Finite ∨ U = univ} := by
  intro family
  obtain ⟨topology, agrees⟩ := (p029_l20 _).1 family
  have discrete := eq_bot_of_singletons_open (t := topology)
    (fun x => (agrees {x}).1 (.inl (finite_singleton _)))
  obtain ⟨point⟩ := (inferInstance : Nonempty X)
  have opened : IsOpen[topology] ({point}ᶜ : Set X) := by rw [discrete]; trivial
  rcases (agrees _).2 opened with finite | whole
  · exact (finite_singleton point).infinite_compl finite
  · exact (show point ∈ ({point}ᶜ : Set X) by rw [whole]; trivial) rfl
abbrev FiniteOrWholeFails := example_2_1_5

abbrev definition_2_1_2 (X : Type*) := TopologicalSpace X
abbrev TopologyOn := definition_2_1_2
abbrev p030_l60 [TopologicalSpace X] (U : Set X) := IsOpen U
abbrev OpenSubset := @p030_l60

theorem example_2_1_6 (U : Set X) (inhabited : U.Nonempty) :
    (IsOpen[⊤] U ↔ U = univ) ∧ IsOpen[⊥] U ∧ (IsOpen[.cofinite] U ↔ Uᶜ.Finite) := by
  exact ⟨(TopologicalSpace.isOpen_top_iff _).trans (or_iff_right inhabited.ne_empty),
    trivial, (example_2_1_3 _).trans (or_iff_right inhabited.ne_empty)⟩
abbrev NonemptyOpenTests := @example_2_1_6

theorem example_2_1_7 (U : Set ℝ) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, Ioo (x - r) (x + r) ⊆ U := by
  simp only [Metric.isOpen_iff, Real.ball_eq_Ioo]
abbrev EuclideanIntervalTest := example_2_1_7

theorem example_2_1_8 [IsEmpty X] [TopologicalSpace X] :
    {U : Set X | IsOpen U} = {∅} := by
  ext U
  rw [Subsingleton.elim U ∅]
  simp
abbrev EmptyCarrierOpens := @example_2_1_8

abbrev p031_l43 (finer coarser : TopologicalSpace X) := finer ≤ coarser
abbrev FinerThan := @p031_l43

theorem p031_l48 {first second : TopologicalSpace X}
    (forward : FinerThan first second) (backward : FinerThan second first) : first = second :=
  le_antisymm forward backward
abbrev MutualRefinement := @p031_l48

theorem p031_l49 [TopologicalSpace X] (F : Set X) : IsClosed F ↔ IsOpen Fᶜ :=
  isOpen_compl_iff.symm
abbrev ClosedComplementTest := @p031_l49

theorem example_2_1_9 (F : Set X) : IsClosed[.cofinite] F ↔ F = univ ∨ F.Finite := by
  rw [← @isOpen_compl_iff X F .cofinite, example_2_1_3, compl_empty_iff, compl_compl]
abbrev CofiniteClosedSets := @example_2_1_9

theorem p031_l56 :
    let evens := {n : ℕ+ | n.val % 2 = 0}
    ¬ IsClosed[.cofinite] evens ∧ ¬ IsOpen[.cofinite] evens := by
  intro evens
  have infiniteParity (offset : ℕ) : (range (fun n : ℕ => (2*n + offset).succPNat)).Infinite := by
    apply infinite_range_of_injective
    intro m n equal
    have values := Nat.succPNat_injective equal
    omega
  have evenInfinite : evens.Infinite := (infiniteParity 1).mono (by
    rintro _ ⟨n,rfl⟩
    change (2*n+1+1) % 2 = 0
    omega)
  have oddInfinite : evensᶜ.Infinite := (infiniteParity 0).mono (by
    rintro _ ⟨n,rfl⟩
    change (2*n+0+1) % 2 ≠ 0
    omega)
  exact ⟨fun closed => evenInfinite (by simpa using closed.isOpen_compl oddInfinite.nonempty),
    fun opened => oddInfinite (opened evenInfinite.nonempty)⟩
abbrev EvenPositivesNeither := p031_l56

theorem p031_l56_whole : @IsClopen ℕ+ .cofinite univ := by
  letI : TopologicalSpace ℕ+ := .cofinite
  exact ⟨isClosed_univ, isOpen_univ⟩
abbrev PositiveIntegersClopen := p031_l56_whole

end Wilansky.TopologyForAnalysis.Chapter02
