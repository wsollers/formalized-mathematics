import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter02 Sum

-- Adjacent layers of countably many rows share an uncountable bank
-- of columns. An extra point sees all sufficiently high layers.
namespace Tower
abbrev Row := ℕ × ℕ
abbrev Column := ℕ × ℝ
abbrev End := Row ⊕ Column
abbrev Cell := Row × Column
abbrev Point := Option (End ⊕ Cell)
def vertex (a : End) : Point := some (inl a)
def cell (p : Cell) : Point := some (inr p)
def height : End ⊕ Cell → ℕ
  | inl (inl row) => row.1
  | inl (inr column) => column.1
  | inr pair => pair.1.1
def adjacent : End → Cell → Prop
  | inl row, p => p.1 = row
  | inr column, p => p.2 = column ∧ (p.1.1 = column.1 ∨ p.1.1 = column.1 + 1)

theorem heightBounds {a : End} {p : Cell} (touch : adjacent a p) :
    height (inl a) ≤ height (inr p) ∧ height (inr p) ≤ height (inl a) + 1 := by
  cases a <;> simp only [adjacent,height] at * <;> grind

def topology : TopologicalSpace Point where
  IsOpen U := (∀ a, vertex a ∈ U → ∀ᶠ p in Filter.cofinite, adjacent a p → cell p ∈ U) ∧
    (none ∈ U → ∃ n, ∀ q, n ≤ height q → some q ∈ U)
  isOpen_univ := ⟨fun _ _ => Eventually.of_forall fun _ _ => trivial,
    fun _ => ⟨0,fun _ _ => trivial⟩⟩
  isOpen_inter U V left right := by
    refine ⟨fun a member => ((left.1 a member.1).and (right.1 a member.2)).mono
      fun _ both touch => ⟨both.1 touch,both.2 touch⟩,fun member => ?_⟩
    obtain ⟨i,first⟩ := left.2 member.1
    obtain ⟨j,second⟩ := right.2 member.2
    exact ⟨max i j,fun q high => ⟨first q (max_le_iff.1 high).1,second q (max_le_iff.1 high).2⟩⟩
  isOpen_sUnion family opened := by
    constructor
    · rintro a ⟨U,belongs,inside⟩
      exact ((opened U belongs).1 a inside).mono fun _ nearby touch =>
        subset_sUnion_of_mem belongs (nearby touch)
    · rintro ⟨U,belongs,inside⟩
      obtain ⟨n,tail⟩ := (opened U belongs).2 inside
      exact ⟨n,fun q high => subset_sUnion_of_mem belongs (tail q high)⟩

local instance : TopologicalSpace Point := topology

theorem avoidBounded {S : Set Point} (bound : ℕ)
    (low : ∀ q, some q ∈ S → height q ≤ bound)
    (sparse : ∀ a, vertex a ∉ S → {p | adjacent a p ∧ cell p ∈ S}.Finite) :
    IsClosed S := by
  apply isOpen_compl_iff.mp
  refine ⟨fun a absent => ?_,fun _ => ⟨bound + 1,fun q high member =>
    (Nat.not_succ_le_self bound) (high.trans (low q member))⟩⟩
  filter_upwards [show {p | adjacent a p ∧ cell p ∈ S}ᶜ ∈ Filter.cofinite by
    simpa [Filter.mem_cofinite] using sparse a absent] with p outside touch inside
  exact outside ⟨touch,inside⟩

theorem closedPoint (x : Point) : IsClosed {x} := by
  cases x with
  | none =>
    exact ⟨⟨fun _ _ => Eventually.of_forall fun _ _ impossible => (by cases impossible),
      fun impossible => (impossible rfl).elim⟩⟩
  | some q =>
    apply avoidBounded (height q)
    · intro p same; rw [Option.some.inj same]
    · intro a _
      cases q with
      | inl b => exact finite_empty.subset fun _ h => by cases h.2
      | inr p => exact (finite_singleton p).subset fun _ h => Sum.inr.inj (Option.some.inj h.2)

def star (a : End) (U : Set Point) := insert (vertex a) (cell '' {p | adjacent a p ∧ cell p ∈ U})
theorem closedStar (a : End) (U : Set Point) : IsClosed (star a U) := by
  apply avoidBounded (height (inl a) + 1)
  · rintro q (same | ⟨p,member,same⟩)
    · rw [Option.some.inj same]; exact Nat.le_succ _
    · rw [← Option.some.inj same]; exact (heightBounds member.1).2
  · intro b outside
    have different : b ≠ a := fun same => outside (by rw [same]; exact .inl rfl)
    have overlap : {p | adjacent b p ∧ adjacent a p}.Finite := by
      cases b with
      | inl row =>
        cases a with
        | inl other => exact finite_empty.subset fun p h =>
            (different (congrArg inl ((show p.1 = row from h.1).symm.trans h.2))).elim
        | inr column => exact (finite_singleton (row,column)).subset fun p h => Prod.ext h.1 h.2.1
      | inr column =>
        cases a with
        | inl row => exact (finite_singleton (row,column)).subset fun p h => Prod.ext h.2 h.1.1
        | inr other => exact finite_empty.subset fun p h =>
            (different (congrArg inr (h.1.1.symm.trans h.2.1))).elim
    apply overlap.subset
    rintro p ⟨touch,impossible | ⟨q,member,same⟩⟩
    · cases impossible
    · exact ⟨touch,Sum.inr.inj (Option.some.inj same) ▸ member.1⟩

def tail (n : ℕ) : Set Point := insert none (some '' {q | n ≤ height q})
theorem openTail (n : ℕ) : IsOpen (tail n) := by
  refine ⟨?_,fun _ => ⟨n,fun q high => .inr ⟨q,high,rfl⟩⟩⟩
  rintro a (impossible | ⟨q,high,same⟩)
  · cases impossible
  · have large : n ≤ height (inl a) := Option.some.inj same ▸ high
    exact Eventually.of_forall fun p touch => .inr ⟨_,large.trans (heightBounds touch).1,rfl⟩

theorem regular : RegularSpace Point := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x S near
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.1 near
  match x with
  | none =>
    obtain ⟨n,high⟩ := opened.2 member
    let V := tail (n+1) ∪ vertex '' {a | n ≤ height (inl a)}
    refine ⟨V,mem_of_superset ((openTail (n+1)).mem_nhds (.inl rfl)) subset_union_left,
      isOpen_compl_iff.mp ⟨?_,fun absent => (absent (.inl (.inl rfl))).elim⟩,?_⟩
    · intro a absent
      have low : height (inl a) < n := lt_of_not_ge fun large => absent (.inr ⟨a,large,rfl⟩)
      refine Eventually.of_forall fun p touch => ?_
      rintro ((impossible | ⟨q,large,same⟩) | ⟨b,_,impossible⟩)
      · cases impossible
      · have late : n+1 ≤ height (inr p) := Option.some.inj same ▸ large
        have := (heightBounds touch).2
        omega
      · cases impossible
    · rintro _ ((rfl | ⟨q,large,rfl⟩) | ⟨a,large,rfl⟩)
      · exact inside member
      · exact inside (high q ((Nat.le_succ n).trans large))
      · exact inside (high _ large)
  | some (inr p) =>
    have isolated : IsOpen ({cell p} : Set Point) :=
      ⟨fun _ impossible => (by cases impossible),fun impossible => by cases impossible⟩
    exact ⟨_,isolated.mem_nhds rfl,closedPoint _,singleton_subset_iff.2 (inside member)⟩
  | some (inl a) =>
    have basic : IsOpen (star a U) := by
      constructor
      · rintro b (same | ⟨p,_,impossible⟩)
        · rw [Sum.inl.inj (Option.some.inj same)]
          exact (opened.1 a member).mono fun p nearby touch => .inr ⟨p,⟨touch,nearby touch⟩,rfl⟩
        · cases impossible
      · rintro (impossible | ⟨_,_,impossible⟩) <;> cases impossible
    refine ⟨_,basic.mem_nhds (.inl rfl),closedStar _ _,?_⟩
    rintro _ (rfl | ⟨_,belongs,rfl⟩)
    · exact inside member
    · exact inside belongs.2

theorem forced (f : C(Point,ℝ)) : ∃ r : ℝ, ∀ row : Row, ∀ j : ℕ,
    f (cell (row,(j,r))) = f (vertex (inl row)) := by
  let bad (a : Row) (k : ℕ) := {p : Cell | ¬ (adjacent (inl a) p →
    dist (f (cell p)) (f (vertex (inl a))) < reciprocal k)}
  have small (a : Row) (k : ℕ) : (bad a k).Finite := by
    have opened := (Metric.isOpen_ball (x := f (vertex (inl a))) (ε := reciprocal k)).preimage f.continuous
    exact opened.1 (inl a) (Metric.mem_ball_self (reciprocalPositive k))
  let missedColumns := (fun p : Cell => p.2.2) '' ⋃ a, ⋃ k, bad a k
  have countable : missedColumns.Countable :=
    (countable_iUnion fun a => countable_iUnion fun k => (small a k).countable).image
      (fun p => p.2.2)
  obtain ⟨r,outside⟩ := (ne_univ_iff_exists_notMem missedColumns).mp
    (fun full => not_countable_univ (α := ℝ) (full ▸ countable))
  refine ⟨r,fun row j => ?_⟩
  by_contra different
  obtain ⟨k,smallGap⟩ := smallReciprocal (dist_pos.2 different)
  exact outside ⟨(row,(j,r)),mem_iUnion.2 ⟨row,mem_iUnion.2 ⟨k,fun control =>
    smallGap.not_gt (control rfl)⟩⟩,rfl⟩

end Tower
open Tower
local instance : TopologicalSpace Point := Tower.topology

theorem p081_l31_t3 : T3Space Point ∧ ¬ T35Space Point := by
  refine ⟨p068_l63.2 ⟨Tower.regular,⟨closedPoint⟩⟩,fun separated => ?_⟩
  let A := range fun k : ℕ => vertex (inl (0,k))
  have closed : IsClosed A := by
    apply avoidBounded 0
    · rintro q ⟨k,same⟩; rw [← Option.some.inj same]; exact le_rfl
    · intro _ _; exact finite_empty.subset fun p h => by obtain ⟨_,impossible⟩ := h.2; cases impossible
  obtain ⟨f,zero,one,_⟩ := p081_l10.1 inferInstance none A closed (by rintro ⟨_,impossible⟩; cases impossible)
  obtain ⟨r,fixed⟩ := forced f
  have convergence (n i : ℕ) (neighbor : i = n ∨ i = n+1) :
      Tendsto (fun k => f (vertex (inl (i,k)))) atTop (𝓝 (f (vertex (inr (n,r))))) := by
    intro V near
    obtain ⟨U,smaller,opened,member⟩ := mem_nhds_iff.1 near
    let column : Column := (n,r)
    have few : {p | ¬ (adjacent (inr column) p → f (cell p) ∈ U)}.Finite :=
      (opened.preimage f.continuous).1 (inr column) member
    obtain ⟨N,bound⟩ := (few.image (fun p => p.1.2)).bddAbove
    change ∀ᶠ k : ℕ in atTop, f (vertex (inl (i,k))) ∈ V
    filter_upwards [eventually_gt_atTop N] with k late
    apply smaller
    rw [← fixed (i,k) n]
    by_contra absent
    exact late.not_ge (bound ⟨((i,k),column),fun control => absent (control ⟨rfl,neighbor⟩),rfl⟩)
  have constant (i : ℕ) : Tendsto (fun k => f (vertex (inl (i,k)))) atTop (𝓝 1) := by
    induction i with
    | zero =>
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (one (mem_range_self k)).symm)
    | succ i previous =>
      have equal := tendsto_nhds_unique (convergence i i (.inl rfl)) previous
      exact equal ▸ convergence i (i+1) (.inr rfl)
  have low : IsOpen {x | f x < 1/2} := problem_4_2_5_a f.continuous _
  have atEnd : f none = 0 := zero rfl
  obtain ⟨i,tailBound⟩ := low.2 (by change f none < 1/2; rw [atEnd]; norm_num)
  obtain ⟨k,large⟩ := ((constant i).eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  exact large.not_ge (show f (vertex (inl (i,k))) < 1/2 from tailBound _ le_rfl).le
abbrev RegularHausdorffNotCompletelyRegular := p081_l31_t3

end Wilansky.TopologyForAnalysis.Chapter04
