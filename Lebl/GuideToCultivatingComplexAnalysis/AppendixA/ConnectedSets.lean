import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Balls
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat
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

/-- In Proposition A.2.15 Lebl lists a single point separately.
Thus the bounded intervals here have distinct endpoints. -/
def RealInterval (S : Set ℝ) : Prop :=
  (∃ a b : ℝ, a < b ∧ (S = Set.Icc a b ∨ S = Set.Ioo a b ∨
    S = Set.Ioc a b ∨ S = Set.Ico a b)) ∨
  (∃ a : ℝ, S = Set.Ici a ∨ S = Set.Ioi a) ∨
  (∃ b : ℝ, S = Set.Iic b ∨ S = Set.Iio b) ∨ S = Set.univ

/-- Make explicit the step from "no gaps" to an interval. The
points at or above some member form an upper ray or the whole
line, and dually for those at or below some member. The two rays
determine all endpoint choices. -/
private theorem interval_of_no_gaps {S : Set ℝ} (many : S.Nontrivial)
    (noGaps : S.OrdConnected) : RealInterval S := by
  obtain ⟨x, xIn, y, yIn, ordered⟩ := many.exists_lt
  have nonempty : S.Nonempty := ⟨x, xIn⟩
  let lower := {t : ℝ | ∃ u ∈ S, u ≤ t}
  let upper := {t : ℝ | ∃ v ∈ S, t ≤ v}
  have recover : S = lower ∩ upper := by
    ext t
    constructor
    · intro member
      exact ⟨⟨t, member, le_rfl⟩, ⟨t, member, le_rfl⟩⟩
    · rintro ⟨⟨u, uIn, left⟩, ⟨v, vIn, right⟩⟩
      exact noGaps.out uIn vIn ⟨left, right⟩
  have leftEnd (bounded : BddBelow S) :
      lower = Set.Ici (sInf S) ∨ lower = Set.Ioi (sInf S) := by
    by_cases included : sInf S ∈ S
    · left
      ext t
      constructor
      · rintro ⟨u, member, before⟩
        exact (csInf_le bounded member).trans before
      · exact fun after => ⟨sInf S, included, after⟩
    · right
      ext t
      constructor
      · rintro ⟨u, member, before⟩
        have strict : sInf S < u := lt_of_le_of_ne (csInf_le bounded member)
          (fun equal => included (equal.symm ▸ member))
        exact strict.trans_le before
      · intro after
        obtain ⟨u, member, before⟩ := exists_lt_of_csInf_lt nonempty (Set.mem_Ioi.mp after)
        exact ⟨u, member, before.le⟩
  have rightEnd (bounded : BddAbove S) :
      upper = Set.Iic (sSup S) ∨ upper = Set.Iio (sSup S) := by
    by_cases included : sSup S ∈ S
    · left
      ext t
      constructor
      · rintro ⟨v, member, after⟩
        exact after.trans (le_csSup bounded member)
      · exact fun before => ⟨sSup S, included, before⟩
    · right
      ext t
      constructor
      · rintro ⟨v, member, after⟩
        have strict : v < sSup S := lt_of_le_of_ne (le_csSup bounded member)
          (fun equal => included (equal ▸ member))
        exact after.trans_lt strict
      · intro before
        obtain ⟨v, member, after⟩ := exists_lt_of_lt_csSup nonempty (Set.mem_Iio.mp before)
        exact ⟨v, member, after.le⟩
  have leftInfinite (unbounded : ¬BddBelow S) : lower = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨u, member, before⟩ := not_bddBelow_iff.mp unbounded t
    exact ⟨u, member, before.le⟩
  have rightInfinite (unbounded : ¬BddAbove S) : upper = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨v, member, after⟩ := not_bddAbove_iff.mp unbounded t
    exact ⟨v, member, after.le⟩
  by_cases below : BddBelow S
  · by_cases above : BddAbove S
    · have distinct := (csInf_le below xIn).trans_lt (ordered.trans_le (le_csSup above yIn))
      refine Or.inl ⟨sInf S, sSup S, distinct, ?_⟩
      rcases leftEnd below with left | left <;>
        rcases rightEnd above with right | right <;> rw [left, right] at recover
      · exact Or.inl recover
      · exact Or.inr (Or.inr (Or.inr recover))
      · exact Or.inr (Or.inr (Or.inl recover))
      · exact Or.inr (Or.inl recover)
    · rw [rightInfinite above, Set.inter_univ] at recover
      exact Or.inr (Or.inl ⟨sInf S, (leftEnd below).imp (recover.trans ·) (recover.trans ·)⟩)
  · rw [leftInfinite below, Set.univ_inter] at recover
    by_cases above : BddAbove S
    · exact Or.inr (Or.inr (Or.inl
        ⟨sSup S, (rightEnd above).imp (recover.trans ·) (recover.trans ·)⟩))
    · exact Or.inr (Or.inr (Or.inr (recover.trans (rightInfinite above))))

/-- On p. 242 Lebl uses the first contact level z with V in
[x,y]. It belongs to U, and every ball about z contained in U
contains a point w of V with z ≤ w < z + δ. -/
theorem p242_l32 {x y : ℝ} (ordered : x < y) {U V : Set ℝ}
    (_openU : IsOpen U) (openV : IsOpen V) (left : x ∈ U) (right : y ∈ V)
    (cover : Set.Icc x y ⊆ U ∪ V) :
    let z := sInf (V ∩ Set.Icc x y)
    z ∈ U ∧ ∀ δ : ℝ, 0 < δ → Metric.ball z δ ⊆ U →
      ∃ w ∈ U ∩ V ∩ Set.Icc x y, z ≤ w ∧ w < z + δ := by
  let points := V ∩ Set.Icc x y
  have endpoint : y ∈ points := ⟨right, ordered.le, le_rfl⟩
  have nonempty : points.Nonempty := ⟨y, endpoint⟩
  have bounded : BddBelow points := ⟨x, fun _ member => member.2.1⟩
  let z := sInf points
  have lower : x ≤ z := le_csInf nonempty (fun _ member => member.2.1)
  have upper : z ≤ y := csInf_le bounded endpoint
  have first : z ∈ U := by
    rcases lower.eq_or_lt with equal | strict
    · exact equal ▸ left
    have outside : z ∉ V := by
      intro second
      obtain ⟨r, positive, ball⟩ := (OpenAndClosedCriteria V).1.mp openV z second
      obtain ⟨t, before, after⟩ := exists_between (max_lt strict (sub_lt_self z positive))
      have near : t ∈ Metric.ball z r := by
        rw [(SymmetricIntervals z r).1]
        exact ⟨(max_lt_iff.mp before).2, after.trans (lt_add_of_pos_right _ positive)⟩
      have member : t ∈ points :=
        ⟨ball near, (max_lt_iff.mp before).1.le, after.le.trans upper⟩
      exact (not_lt_of_ge (csInf_le bounded member)) after
    rcases cover ⟨lower, upper⟩ with inFirst | inSecond
    · exact inFirst
    · exact (outside inSecond).elim
  refine ⟨first, ?_⟩
  intro δ positive ball
  obtain ⟨w, member, close⟩ :=
    exists_lt_of_csInf_lt nonempty (show z < z + δ from lt_add_of_pos_right _ positive)
  have lowerBound : z ≤ w := csInf_le bounded member
  have near : w ∈ Metric.ball z δ := by
    rw [(SymmetricIntervals z δ).1]
    exact ⟨(sub_lt_self z positive).trans_le lowerBound, close⟩
  exact ⟨w, ⟨⟨ball near, member.1⟩, member.2⟩, lowerBound, close⟩
abbrev ContactWithSecondOpenSet := @p242_l32 -- 242:32-47

/-- Apply the contact argument to a segment in the set being
covered. If the endpoints coincide they already witness overlap. -/
private theorem interval_cover_overlap {S U V : Set ℝ} (openU : IsOpen U) (openV : IsOpen V)
    (cover : S = (U ∩ S) ∪ (V ∩ S)) {x y : ℝ}
    (left : x ∈ U) (right : y ∈ V) (ordered : x ≤ y)
    (inside : Set.Icc x y ⊆ S) : (U ∩ V ∩ S).Nonempty := by
  rcases ordered.eq_or_lt with equal | strict
  · subst y
    exact ⟨x, ⟨left, right⟩, inside ⟨le_rfl, le_rfl⟩⟩
  have covered : Set.Icc x y ⊆ U ∪ V := by
    intro t member
    rcases cover.subset (inside member) with first | second
    · exact Or.inl first.1
    · exact Or.inr second.1
  obtain ⟨first, contact⟩ := ContactWithSecondOpenSet strict openU openV left right covered
  obtain ⟨radius, positive, ball⟩ := (OpenAndClosedCriteria U).1.mp openU _ first
  obtain ⟨w, ⟨both, onSegment⟩, _⟩ := contact radius positive ball
  exact ⟨w, both, inside onSegment⟩

/-- Proposition A.2.15. Example A.2.14 rules out any missing
intermediate point. Conversely, the infimum argument shows that
an open cover of an interval by two sets meeting it must overlap
on the interval. -/
theorem proposition_A_2_15 {S : Set ℝ} (nonempty : S.Nonempty) :
    IsConnected S ↔ RealInterval S ∨ ∃ x, S = {x} := by
  constructor
  · intro connected
    by_cases single : S.Subsingleton
    · obtain ⟨x, member⟩ := nonempty
      exact Or.inr ⟨x, single.eq_singleton_of_mem member⟩
    left
    apply interval_of_no_gaps (Set.not_subsingleton_iff.mp single)
    apply Set.ordConnected_of_Ioo
    intro x xIn y yIn _ z between
    by_contra gap
    exact (GapSeparatesRealSet xIn yIn between.1 between.2 gap).2 connected
  · rintro (interval | ⟨x, rfl⟩)
    · have noGaps : S.OrdConnected := by
        rcases interval with ⟨a, b, _, rfl | rfl | rfl | rfl⟩ |
          ⟨a, rfl | rfl⟩ | ⟨b, rfl | rfl⟩ | rfl
        · exact Set.ordConnected_Icc
        · exact Set.ordConnected_Ioo
        · exact Set.ordConnected_Ioc
        · exact Set.ordConnected_Ico
        · exact Set.ordConnected_Ici
        · exact Set.ordConnected_Ioi
        · exact Set.ordConnected_Iic
        · exact Set.ordConnected_Iio
        · exact Set.ordConnected_univ
      by_contra disconnected
      obtain ⟨U, V, openU, openV, disjoint, ⟨x, left, xIn⟩, ⟨y, right, yIn⟩, cover⟩ :=
        (RelativeSeparation nonempty).mp ⟨nonempty, disconnected⟩
      apply Set.nonempty_iff_ne_empty.mp _ disjoint
      rcases le_total x y with ordered | ordered
      · exact interval_cover_overlap openU openV cover left right ordered (noGaps.out xIn yIn)
      · rw [Set.inter_comm U V]
        rw [Set.union_comm] at cover
        exact interval_cover_overlap openV openU cover right left ordered (noGaps.out yIn xIn)
    · exact isConnected_singleton
abbrev ConnectedRealSubsets := @proposition_A_2_15 -- 242:19-47

/-- Example A.2.16. In the discrete metric every point other
than the center is at distance one. The two open unit balls
separate the ball of radius two. -/
theorem example_A_2_16 (unitDistance : ∀ x y : X, x ≠ y → dist x y = 1)
    (a b : X) (distinct : a ≠ b) (pair : ∀ x : X, x = a ∨ x = b) :
    Metric.ball a 2 = {a, b} ∧ Metric.ball a 1 = {a} ∧ Metric.ball b 1 = {b} ∧
      DisconnectedNonempty (Metric.ball a 2) := by
  have unit (x : X) : Metric.ball x 1 = {x} := by
    ext y
    rw [Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · intro near
      by_contra different
      rw [unitDistance y x different] at near
      exact lt_irrefl _ near
    · rintro rfl
      rw [dist_self]
      exact zero_lt_one
  have entire : Metric.ball a 2 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [Metric.mem_ball]
    by_cases equal : y = a
    · rw [equal, dist_self]
      exact zero_lt_two
    · rw [unitDistance y a equal]
      exact one_lt_two
  have twoPoints : (Set.univ : Set X) = {a, b} := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact pair x
  refine ⟨entire.trans twoPoints, unit a, unit b, ?_⟩
  rw [entire]
  letI : Nonempty X := ⟨a⟩
  apply SpacePartition.mpr
  refine ⟨Metric.ball a 1, Metric.ball b 1, (BallMarginAndClosedBall a zero_lt_one).1,
    (BallMarginAndClosedBall b zero_lt_one).1, ?_, ⟨a, Metric.mem_ball_self zero_lt_one⟩,
    ⟨b, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  · rw [unit a, unit b]
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨first, second⟩
    exact distinct ((Set.mem_singleton_iff.mp first).symm.trans (Set.mem_singleton_iff.mp second))
  · rw [unit a, unit b, Set.singleton_union, twoPoints]
abbrev DiscretePairBall := @example_A_2_16 -- 242:48-50

/-- Exercise A.2.11. A singleton and its complement are open
in the discrete topology. If there is a second point, these
two sets separate the space. -/
theorem exercise_A_2_11 [Nonempty X] [DiscreteTopology X] :
    ConnectedSpace X ↔ ∃ x : X, ∀ y : X, y = x := by
  rw [connectedSpace_iff_univ]
  constructor
  · intro connected
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨x, ?_⟩
    intro y
    by_contra different
    have outside : y ∈ ({x} : Set X)ᶜ := fun member => different (Set.mem_singleton_iff.mp member)
    have disjoint : ({x} : Set X) ∩ {x}ᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun _ both => both.2 both.1
    have cover : (Set.univ : Set X) = {x} ∪ {x}ᶜ := by
      symm
      exact Set.eq_univ_of_forall fun z => Classical.em (z ∈ ({x} : Set X))
    have disconnected := (SpacePartition (X := X)).mpr
      ⟨{x}, {x}ᶜ, isOpen_discrete _, isOpen_discrete _, disjoint,
        ⟨x, Set.mem_singleton x⟩, ⟨y, outside⟩, cover⟩
    exact disconnected.2 connected
  · rintro ⟨x, unique⟩
    have whole : (Set.univ : Set X) = {x} := by
      symm
      exact Set.eq_univ_of_forall fun y => Set.mem_singleton_iff.mpr (unique y)
    rw [whole]
    exact isConnected_singleton
abbrev DiscreteConnectivity := @exercise_A_2_11 -- 243:3-4

/-- Exercise A.2.12. Separate the two rational points by an
irrational cut. The open rays on either side pull back to
open sets in ℚ, and no rational point lies on the cut. -/
theorem exercise_A_2_12 (x y : ℚ) (different : x ≠ y) :
    ∃ U V : Set ℚ, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      U ∩ V = ∅ ∧ U ∪ V = Set.univ := by
  have ordered (a b : ℚ) (before : a < b) :
      ∃ U V : Set ℚ, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
        U ∩ V = ∅ ∧ U ∪ V = Set.univ := by
    have realOrder : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr before
    obtain ⟨cut, irrational, left, right⟩ := exists_irrational_btwn realOrder
    have lower := (RealIntervalsAndRays left).2.2.1
    have upper := (RealIntervalsAndRays right).2.1
    refine ⟨((↑) : ℚ → ℝ) ⁻¹' Set.Iio cut, ((↑) : ℚ → ℝ) ⁻¹' Set.Ioi cut,
      lower.preimage Rat.continuous_coe_real, upper.preimage Rat.continuous_coe_real,
      Set.mem_Iio.mpr left, Set.mem_Ioi.mpr right, ?_, ?_⟩
    · apply Set.eq_empty_of_forall_notMem
      rintro q ⟨below, above⟩
      exact lt_asymm (show (q : ℝ) < cut from below) above
    · apply Set.eq_univ_of_forall
      intro q
      exact lt_or_gt_of_ne (irrational.ne_rat q).symm
  rcases lt_or_gt_of_ne different with before | after
  · exact ordered x y before
  · obtain ⟨U, V, openU, openV, first, second, disjoint, cover⟩ := ordered y x after
    refine ⟨V, U, openV, openU, second, first, ?_, ?_⟩
    · rw [Set.inter_comm, disjoint]
    · rw [Set.union_comm, cover]
abbrev RationalSeparation := @exercise_A_2_12 -- 243:5-7

/-- Exercise A.2.13. Index the sequence from zero, with S 0
as the first set. Whichever open set contains the common point,
choose a member of the family meeting the other open set. Its
connectedness supplies a point of overlap. -/
theorem exercise_A_2_13 (S : ℕ → Set X) (connected : ∀ i, IsConnected (S i))
    (x : X) (common : ∀ i, x ∈ S i) : IsConnected (⋃ i, S i) := by
  have member : x ∈ ⋃ i, S i := Set.mem_iUnion.mpr ⟨0, common 0⟩
  refine ⟨⟨x, member⟩, ?_⟩
  rintro U V openU openV cover ⟨u, inUnionU, inU⟩ ⟨v, inUnionV, inV⟩
  have overlap (i : ℕ) (first : (S i ∩ U).Nonempty) (second : (S i ∩ V).Nonempty) :
      ((⋃ j, S j) ∩ (U ∩ V)).Nonempty := by
    have covered := (Set.subset_iUnion S i).trans cover
    obtain ⟨z, inSet, both⟩ := (connected i).2 U V openU openV covered first second
    exact ⟨z, Set.mem_iUnion.mpr ⟨i, inSet⟩, both⟩
  rcases cover member with first | second
  · obtain ⟨i, inSet⟩ := Set.mem_iUnion.mp inUnionV
    exact overlap i ⟨x, common i, first⟩ ⟨v, inSet, inV⟩
  · obtain ⟨i, inSet⟩ := Set.mem_iUnion.mp inUnionU
    exact overlap i ⟨u, inSet, inU⟩ ⟨x, common i, second⟩
abbrev CommonPointUnion := @exercise_A_2_13 -- 243:8-11

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
