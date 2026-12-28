import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Balls
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Connected.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*} [MetricSpace X]

/-- Definition A.2.12. Work in the subspace S. A clopen set
and its complement give a disjoint open cover. Conversely, if
the two members of an open cover are disjoint, each is the
complement of the other and hence clopen. -/
theorem definition_A_2_12 (S : Set X) :
    IsConnected S ↔ S.Nonempty ∧ ∀ V : Set S, IsClopen V → V = ∅ ∨ V = Set.univ := by
  rw [IsConnected, isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_univ]
  constructor
  · rintro ⟨nonempty, connected⟩
    refine ⟨nonempty, ?_⟩
    intro V clopen
    by_cases empty : V = ∅
    · exact Or.inl empty
    right
    obtain ⟨x, member⟩ := Set.nonempty_iff_ne_empty.mpr empty
    apply Set.eq_univ_of_forall
    intro y
    by_contra outside
    have cover : (Set.univ : Set S) ⊆ V ∪ Vᶜ := by
      intro z _
      exact Classical.em (z ∈ V)
    obtain ⟨z, _, inside, missing⟩ := connected V Vᶜ clopen.2 clopen.1.isOpen_compl cover
      ⟨x, Set.mem_univ _, member⟩ ⟨y, Set.mem_univ _, outside⟩
    exact missing inside
  · rintro ⟨nonempty, trivialClopens⟩
    refine ⟨nonempty, ?_⟩
    rintro U V openU openV cover ⟨x, _, inU⟩ ⟨y, _, inV⟩
    by_contra disjoint
    have complement : Uᶜ = V := by
      ext z
      constructor
      · intro outside
        exact (cover (Set.mem_univ z)).resolve_left outside
      · intro member inside
        exact disjoint ⟨z, Set.mem_univ _, inside, member⟩
    have closedU : IsClosed U := by
      rw [(OpenAndClosedCriteria U).2, complement]
      exact openV
    rcases trivialClopens U ⟨closedU, openU⟩ with empty | full
    · exact (Set.nonempty_iff_ne_empty.mp ⟨x, inU⟩) empty
    · exact disjoint ⟨y, Set.mem_univ _, full.symm ▸ Set.mem_univ y, inV⟩
abbrev ClopenCharacterization := @definition_A_2_12 -- 241:12-17

/-- On p. 241 Lebl calls a nonempty set disconnected when it
fails to be connected in the subspace topology. -/
def p241_l15 (S : Set X) : Prop := S.Nonempty ∧ ¬IsConnected S
abbrev DisconnectedNonempty := @p241_l15 -- 241:14-17

/-- Definition A.2.12 detects disconnection by a nontrivial
clopen subset. Such a subset supplies a point of S, so the
criterion does not classify the empty set as disconnected. -/
theorem disconnected_iff_exists_nontrivial_clopen (S : Set X) :
    DisconnectedNonempty S ↔ ∃ V : Set S, IsClopen V ∧ V ≠ ∅ ∧ V ≠ Set.univ := by
  constructor
  · rintro ⟨nonempty, disconnected⟩
    by_contra missing
    apply disconnected
    apply (ClopenCharacterization S).mpr
    refine ⟨nonempty, ?_⟩
    intro V clopen
    by_cases empty : V = ∅
    · exact Or.inl empty
    · right
      by_contra proper
      exact missing ⟨V, clopen, empty, proper⟩
  · rintro ⟨V, clopen, nonempty, proper⟩
    obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr nonempty
    refine ⟨⟨x.val, x.property⟩, ?_⟩
    intro connected
    exact ((ClopenCharacterization S).mp connected).2 V clopen |>.elim nonempty proper

/-- Page 241, before Proposition A.2.13. For a cover of the whole space,
nonempty traces are just nonempty sets, and an empty common
trace means that the two open sets are disjoint. -/
theorem p241_l18 [Nonempty X] :
    DisconnectedNonempty (Set.univ : Set X) ↔
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∩ V = ∅ ∧
        U.Nonempty ∧ V.Nonempty ∧ Set.univ = U ∪ V := by
  constructor
  · rintro ⟨nonempty, disconnected⟩
    by_contra noPartition
    apply disconnected
    refine ⟨nonempty, ?_⟩
    rintro U V openU openV cover ⟨x, _, inU⟩ ⟨y, _, inV⟩
    by_contra noOverlap
    have disjoint : U ∩ V = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z both
      exact noOverlap ⟨z, Set.mem_univ _, both⟩
    exact noPartition ⟨U, V, openU, openV, disjoint, ⟨x, inU⟩, ⟨y, inV⟩,
      Set.Subset.antisymm cover (Set.subset_univ _)⟩
  · rintro ⟨U, V, openU, openV, disjoint, ⟨x, inU⟩, ⟨y, inV⟩, cover⟩
    refine ⟨Set.univ_nonempty, ?_⟩
    intro connected
    obtain ⟨z, _, both⟩ := connected.2 U V openU openV cover.subset
      ⟨x, Set.mem_univ _, inU⟩ ⟨y, Set.mem_univ _, inV⟩
    exact Set.nonempty_iff_ne_empty.mp ⟨z, both⟩ disjoint
abbrev SpacePartition := @p241_l18 -- 241:18-21

/-- Proposition A.2.13. Apply the partition criterion in the
subspace S. Lebl uses Proposition A.2.10 to lift the two relative
open sets to ambient open sets and to restrict them in the reverse
direction. They need only be disjoint on S. -/
theorem proposition_A_2_13 {S : Set X} (nonempty : S.Nonempty) :
    DisconnectedNonempty S ↔ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      U ∩ V ∩ S = ∅ ∧ (U ∩ S).Nonempty ∧ (V ∩ S).Nonempty ∧
      S = (U ∩ S) ∪ (V ∩ S) := by
  letI : Nonempty S := nonempty.to_subtype
  have transfer : DisconnectedNonempty S ↔ DisconnectedNonempty (Set.univ : Set S) := by
    change S.Nonempty ∧ ¬IsConnected S ↔
      (Set.univ : Set S).Nonempty ∧ ¬IsConnected (Set.univ : Set S)
    rw [isConnected_iff_connectedSpace, connectedSpace_iff_univ]
    exact ⟨fun h => ⟨Set.univ_nonempty, h.2⟩, fun h => ⟨nonempty, h.2⟩⟩
  rw [transfer, SpacePartition]
  constructor
  · rintro ⟨A, B, openA, openB, disjoint, ⟨x, inA⟩, ⟨y, inB⟩, cover⟩
    obtain ⟨U, openU, traceU⟩ := (RelativeOpenness S A).mp openA
    obtain ⟨V, openV, traceV⟩ := (RelativeOpenness S B).mp openB
    have first (z : S) : z.val ∈ U ↔ z ∈ A := by
      change z ∈ Subtype.val ⁻¹' U ↔ _
      rw [traceU]
    have second (z : S) : z.val ∈ V ↔ z ∈ B := by
      change z ∈ Subtype.val ⁻¹' V ↔ _
      rw [traceV]
    refine ⟨U, V, openU, openV, ?_, ⟨x.val, (first x).mpr inA, x.property⟩,
      ⟨y.val, (second y).mpr inB, y.property⟩, ?_⟩
    · apply Set.eq_empty_of_forall_notMem
      rintro z ⟨⟨inU, inV⟩, member⟩
      let point : S := ⟨z, member⟩
      have both : point ∈ A ∩ B := ⟨(first point).mp inU, (second point).mp inV⟩
      exact Set.nonempty_iff_ne_empty.mp ⟨point, both⟩ disjoint
    · ext z
      constructor
      · intro member
        let point : S := ⟨z, member⟩
        rcases cover.subset (Set.mem_univ point) with left | right
        · exact Or.inl ⟨(first point).mpr left, member⟩
        · exact Or.inr ⟨(second point).mpr right, member⟩
      · rintro (left | right)
        · exact left.2
        · exact right.2
  · rintro ⟨U, V, openU, openV, disjoint, ⟨x, inU, xInS⟩, ⟨y, inV, yInS⟩, cover⟩
    refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
      (RelativeOpenness S _).mpr ⟨U, openU, rfl⟩,
      (RelativeOpenness S _).mpr ⟨V, openV, rfl⟩, ?_,
      ⟨⟨x, xInS⟩, inU⟩, ⟨⟨y, yInS⟩, inV⟩, ?_⟩
    · apply Set.eq_empty_of_forall_notMem
      intro z both
      have overlap : z.val ∈ U ∩ V ∩ S := ⟨⟨both.1, both.2⟩, z.property⟩
      exact Set.nonempty_iff_ne_empty.mp ⟨z.val, overlap⟩ disjoint
    · symm
      apply Set.eq_univ_of_forall
      intro z
      rcases cover.subset z.property with left | right
      · exact Or.inl left.1
      · exact Or.inr right.1
abbrev RelativeSeparation := @proposition_A_2_13 -- 241:22-242:11

/-- Supplied example for Figure A.5. The rays below one and
above zero overlap at one half, but each contains just one
point of the pair {0,1}. -/
theorem p241_l36 :
    ∃ U V S : Set ℝ, IsOpen U ∧ IsOpen V ∧ (U ∩ V).Nonempty ∧
      U ∩ V ∩ S = ∅ ∧ (U ∩ S).Nonempty ∧ (V ∩ S).Nonempty ∧
      S = (U ∩ S) ∪ (V ∩ S) := by
  obtain ⟨_, aboveZero, belowOne, _⟩ := RealIntervalsAndRays (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨Set.Iio 1, Set.Ioi 0, {0, 1}, belowOne, aboveZero,
    ⟨1 / 2, Set.mem_Iio.mpr (half_lt_self zero_lt_one),
      Set.mem_Ioi.mpr (half_pos zero_lt_one)⟩, ?_,
    ⟨0, Set.mem_Iio.mpr zero_lt_one, Set.mem_insert _ _⟩,
    ⟨1, Set.mem_Ioi.mpr zero_lt_one, Set.mem_insert_of_mem _ (Set.mem_singleton 1)⟩, ?_⟩
  · apply Set.eq_empty_of_forall_notMem
    rintro x ⟨⟨below, above⟩, member⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at member
    rcases member with rfl | rfl
    · exact lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp above)
    · exact lt_irrefl (1 : ℝ) (Set.mem_Iio.mp below)
  · ext x
    constructor
    · intro member
      have cases := member
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at cases
      rcases cases with rfl | rfl
      · exact Or.inl ⟨Set.mem_Iio.mpr zero_lt_one, member⟩
      · exact Or.inr ⟨Set.mem_Ioi.mpr zero_lt_one, member⟩
    · rintro (left | right)
      · exact left.2
      · exact right.2
abbrev AmbientOverlapAllowed := @p241_l36 -- 241:30-36

/-- Lebl's footnote on p. 241. The empty subspace has exactly
one clopen subset because it has just one subset at all. -/
theorem emptySubspace_unique_clopen (X : Type*) [MetricSpace X] :
    ∃! V : Set (∅ : Set X), IsClopen V := by
  refine ⟨∅, ⟨isClosed_empty, isOpen_empty⟩, ?_⟩
  intro V _
  apply Set.eq_empty_of_forall_notMem
  intro x _
  exact x.property

/-- Without a nonemptiness requirement the empty set satisfies
the open cover criterion vacuously. Under Lebl's convention it
is neither connected nor disconnected. -/
theorem p241_l37 (X : Type*) [MetricSpace X] :
    IsPreconnected (∅ : Set X) ∧ ¬IsConnected (∅ : Set X) ∧
      ¬DisconnectedNonempty (∅ : Set X) := by
  have noPoint : ¬(∅ : Set X).Nonempty := by
    rintro ⟨x, member⟩
    exact member
  refine ⟨?_, fun connected => noPoint ((ClopenCharacterization _).mp connected).1,
    fun disconnected => noPoint disconnected.1⟩
  rintro U V _ _ _ ⟨x, empty, _⟩
  exact False.elim empty
abbrev EmptySetConventions := @p241_l37 -- 241:37-40

/-- The arithmetic comparison in the footnote on p. 241.
Every prime exceeds one, and a natural divisor of one must
itself be one. -/
theorem p241_l38 :
    ¬Nat.Prime 1 ∧ ¬∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = 1 := by
  constructor
  · intro prime
    exact lt_irrefl 1 prime.one_lt
  · rintro ⟨a, b, larger, _, product⟩
    have divides : a ∣ 1 := ⟨b, product.symm⟩
    exact larger.ne' (Nat.eq_one_of_dvd_one divides)
abbrev UnitIsNeitherPrimeNorComposite := @p241_l38 -- 241:38-39

/-- The count in the footnote on p. 241. The empty space has
one subset. In a nonempty subspace the two trivial clopen sets
are distinct, and disconnection gives a further one. -/
theorem p241_l39 {S : Set X} :
    (∀ U : Set Empty, U = ∅) ∧
    (S.Nonempty → (∅ : Set S) ≠ Set.univ ∧
      IsClopen (∅ : Set S) ∧ IsClopen (Set.univ : Set S)) ∧
    (DisconnectedNonempty S ↔ S.Nonempty ∧
      ∃ V : Set S, IsClopen V ∧ V ≠ ∅ ∧ V ≠ Set.univ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U
    exact Set.eq_empty_of_forall_notMem fun x => Empty.elim x
  · rintro ⟨x, member⟩
    refine ⟨?_, ⟨isClosed_empty, isOpen_empty⟩, ⟨isClosed_univ, isOpen_univ⟩⟩
    intro equal
    have impossible : (⟨x, member⟩ : S) ∈ (∅ : Set S) := by
      rw [equal]
      exact Set.mem_univ _
    exact impossible
  · constructor
    · intro disconnected
      exact ⟨disconnected.1, (disconnected_iff_exists_nontrivial_clopen S).mp disconnected⟩
    · intro more
      exact (disconnected_iff_exists_nontrivial_clopen S).mpr more.2
abbrev CountClopenSubsets := @p241_l39 -- 241:39-40

/-- In the connected case these two distinct sets exhaust the
clopen subsets of the subspace. -/
theorem connected_clopen_pair {S : Set X} (connected : IsConnected S) :
    (∅ : Set S) ≠ Set.univ ∧ {V : Set S | IsClopen V} = {∅, Set.univ} := by
  obtain ⟨nonempty, trivial⟩ := (ClopenCharacterization S).mp connected
  obtain ⟨distinct, empty, full⟩ := (CountClopenSubsets (S := S)).2.1 nonempty
  refine ⟨distinct, ?_⟩
  ext V
  rw [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨trivial V, ?_⟩
  rintro (rfl | rfl)
  · exact empty
  · exact full

/-- Example A.2.14. The missing point z separates S into its
traces on the two open rays at z. The points x and y witness
that neither trace is empty. -/
theorem example_A_2_14 {S : Set ℝ} {x y z : ℝ}
    (leftMember : x ∈ S) (rightMember : y ∈ S)
    (left : x < z) (right : z < y) (missing : z ∉ S) :
    DisconnectedNonempty S := by
  have lowerOpen := (RealIntervalsAndRays left).2.2.1
  have upperOpen := (RealIntervalsAndRays right).2.1
  apply (RelativeSeparation (S := S) ⟨x, leftMember⟩).mpr
  refine ⟨Set.Iio z, Set.Ioi z, lowerOpen, upperOpen, ?_,
    ⟨x, Set.mem_Iio.mpr left, leftMember⟩, ⟨y, Set.mem_Ioi.mpr right, rightMember⟩, ?_⟩
  · apply Set.eq_empty_of_forall_notMem
    rintro t ⟨⟨below, above⟩, _⟩
    exact lt_asymm (Set.mem_Iio.mp below) (Set.mem_Ioi.mp above)
  · ext t
    constructor
    · intro member
      rcases lt_trichotomy t z with below | rfl | above
      · exact Or.inl ⟨Set.mem_Iio.mpr below, member⟩
      · exact (missing member).elim
      · exact Or.inr ⟨Set.mem_Ioi.mpr above, member⟩
    · rintro (lower | upper)
      · exact lower.2
      · exact upper.2
abbrev GapSeparatesRealSet := @example_A_2_14 -- 242:12-18

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
