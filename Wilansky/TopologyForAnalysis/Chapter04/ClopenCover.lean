import Wilansky.TopologyForAnalysis.Chapter04.UniqueSequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace Chapter02
open Sum

-- A row and a column share one isolated point. At their ends the incident
-- points converge along the cofinite filter, even on an uncountable row.
abbrev Grid := (ℕ ⊕ ℝ) ⊕ (ℕ × ℝ)
def incident : ℕ ⊕ ℝ → Set (ℕ × ℝ)
  | inl row => {p | p.1 = row}
  | inr column => {p | p.2 = column}

def gridTopology : TopologicalSpace Grid where
  IsOpen U := ∀ a, inl a ∈ U → ∀ᶠ p in Filter.cofinite, p ∈ incident a → inr p ∈ U
  isOpen_univ _ _ := Eventually.of_forall fun _ _ => trivial
  isOpen_inter _ _ left right a member :=
    ((left a member.1).and (right a member.2)).mono fun _ both inside =>
      ⟨both.1 inside,both.2 inside⟩
  isOpen_sUnion _ opened a member := by
    obtain ⟨U,belongs,inside⟩ := member
    exact (opened U belongs a inside).mono fun _ included adjacent =>
      subset_sUnion_of_mem belongs (included adjacent)

section
local instance : TopologicalSpace Grid := gridTopology

theorem gridClosedSingleton (z : Grid) : IsClosed {z} := by
  apply isOpen_compl_iff.mp
  intro a _
  cases z with
  | inl b => exact Eventually.of_forall fun _ _ different => by cases different
  | inr p =>
    exact (show ∀ᶠ q in Filter.cofinite, q ≠ p from (finite_singleton p).compl_mem_cofinite).mono
      fun q different _ same => different (Sum.inr.inj same)

theorem gridPointOpen (p : ℕ × ℝ) : IsOpen ({inr p} : Set Grid) := by
  intro a impossible; cases impossible

def arm (a : ℕ ⊕ ℝ) : Set Grid := insert (inl a) (inr '' incident a)

theorem armOpenClosed (a : ℕ ⊕ ℝ) : IsClopen (arm a) := by
  constructor
  · apply isOpen_compl_iff.mp
    intro b outside
    have different : b ≠ a := fun same => outside (by rw [same]; exact .inl rfl)
    have finite : (incident b ∩ incident a).Finite := by
      cases b with
      | inl row =>
        cases a with
        | inl other =>
          exact (finite_empty).subset fun p member =>
            (different (congrArg inl ((show p.1 = row from member.1).symm.trans member.2))).elim
        | inr column =>
          exact (finite_singleton (row,column)).subset fun p member =>
            mem_singleton_iff.mpr (Prod.ext member.1 member.2)
      | inr column =>
        cases a with
        | inr other =>
          exact (finite_empty).subset fun p member =>
            (different (congrArg inr ((show p.2 = column from member.1).symm.trans member.2))).elim
        | inl row =>
          exact (finite_singleton (row,column)).subset fun p member =>
            mem_singleton_iff.mpr (Prod.ext member.2 member.1)
    filter_upwards [finite.compl_mem_cofinite] with p avoids belongs
    rintro (impossible | ⟨q,inside,same⟩)
    · cases impossible
    · exact avoids ⟨belongs,Sum.inr.inj same ▸ inside⟩
  · intro b member
    rcases member with same | ⟨p,_,impossible⟩
    · rw [Sum.inl.inj same]
      exact Eventually.of_forall fun p inside => .inr ⟨p,inside,rfl⟩
    · cases impossible

theorem armNormal (a : ℕ ⊕ ℝ) : NormalSpace (arm a) := by
  have opened (U : Set (arm a)) (absent : (⟨inl a,.inl rfl⟩ : arm a) ∉ U) : IsOpen U := by
    apply isOpen_iff_forall_mem_open.2
    rintro ⟨point,member⟩ inside
    rcases member with rfl | ⟨p,belongs,rfl⟩
    · exact (absent inside).elim
    · exact ⟨_,fun q same => (show q = ⟨inr p,.inr ⟨p,belongs,rfl⟩⟩ from
        Subtype.ext same).symm ▸ inside,(gridPointOpen p).preimage continuous_subtype_val,rfl⟩
  constructor
  intro A B left right apart
  by_cases inside : (⟨inl a,.inl rfl⟩ : arm a) ∈ A
  · exact ⟨Bᶜ,B,right.isOpen_compl,opened B (disjoint_left.1 apart inside),
      fun _ member => disjoint_left.1 apart member,Subset.rfl,disjoint_compl_left⟩
  · exact ⟨A,Aᶜ,opened A inside,left.isOpen_compl,Subset.rfl,
      fun _ member => disjoint_left.1 apart.symm member,disjoint_compl_right⟩

theorem gridNotNormal : ¬ NormalSpace Grid := by
  intro normal
  let rows : Set Grid := range fun n : ℕ => inl (inl n)
  let columns : Set Grid := range fun r : ℝ => inl (inr r)
  have rowClosed : IsClosed rows := isOpen_compl_iff.mp fun _ _ =>
    Eventually.of_forall fun _ _ ⟨_,impossible⟩ => by cases impossible
  have columnClosed : IsClosed columns := isOpen_compl_iff.mp fun _ _ =>
    Eventually.of_forall fun _ _ ⟨_,impossible⟩ => by cases impossible
  have apart : Disjoint rows columns := by
    apply disjoint_left.2; rintro _ ⟨n,rfl⟩ ⟨r,impossible⟩; cases impossible
  obtain ⟨U,V,left,right,first,second,separated⟩ := normal_separation rowClosed columnClosed apart
  let misses (n : ℕ) := {p : ℕ × ℝ | ¬ (p ∈ incident (inl n) → inr p ∈ U)}
  have small (n : ℕ) : (misses n).Finite := left (inl n) (first ⟨n,rfl⟩)
  let missedColumns := Prod.snd '' ⋃ n, misses n
  have countable : missedColumns.Countable :=
    (countable_iUnion fun n => (small n).countable).image Prod.snd
  have proper : missedColumns ≠ univ := by
    intro full
    rw [full] at countable
    exact not_countable_univ countable
  obtain ⟨r,outside⟩ := (ne_univ_iff_exists_notMem missedColumns).mp proper
  have allRows (n : ℕ) : (inr (n,r) : Grid) ∈ U := by
    by_contra absent
    exact outside ⟨(n,r),mem_iUnion.2 ⟨n,fun present => absent (present rfl)⟩,rfl⟩
  have few : {p : ℕ × ℝ | ¬ (p ∈ incident (inr r) → inr p ∈ V)}.Finite :=
    right (inr r) (second ⟨r,rfl⟩)
  obtain ⟨n,missing⟩ := (few.image Prod.fst).exists_notMem
  exact missing ⟨(n,r),fun present => disjoint_left.1 separated (allRows n) (present rfl),rfl⟩

theorem problem_4_1_123_counterexample : (∀ x : Grid, ∃ S : Set Grid, x ∈ S ∧ IsClopen S ∧
    NormalSpace S) ∧ ¬ NormalSpace Grid := by
  refine ⟨?_,gridNotNormal⟩
  rintro (a | p)
  · exact ⟨arm a,.inl rfl,armOpenClosed a,armNormal a⟩
  · exact ⟨arm (inl p.1),.inr ⟨p,rfl,rfl⟩,armOpenClosed _,armNormal _⟩
abbrev NormalClopenPiecesNeedNotGlue := problem_4_1_123_counterexample

theorem p081_l31_t35 : T35Space Grid ∧ ¬ T4Space Grid := by
  haveI : T1Space Grid := ⟨gridClosedSingleton⟩
  haveI : CompletelyRegularSpace Grid := by
    apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
    apply isTopologicalBasis_of_isOpen_of_nhds (fun _ both => both.2)
    rintro (a | p) U inside opened
    · let missing := {p : ℕ × ℝ | ¬ (p ∈ incident a → inr p ∈ U)}
      have finite : missing.Finite := opened a inside
      let leftovers : Set Grid := inr '' missing
      have both : IsClopen leftovers := ⟨(finite.image _).isClosed,by
        intro b member; obtain ⟨_,_,impossible⟩ := member; cases impossible⟩
      refine ⟨arm a ∩ leftoversᶜ,(armOpenClosed a).inter both.compl,⟨.inl rfl,?_⟩,?_⟩
      · rintro ⟨_,_,impossible⟩; cases impossible
      · rintro _ ⟨rfl | ⟨p,belongs,rfl⟩,outside⟩
        · exact inside
        · exact Classical.byContradiction fun absent => outside ⟨p,fun included => absent (included belongs),rfl⟩
    · exact ⟨{inr p},⟨gridClosedSingleton _,gridPointOpen p⟩,rfl,singleton_subset_iff.2 inside⟩
  exact ⟨⟨⟩,fun normal => gridNotNormal normal.toNormalSpace⟩
abbrev TychonoffGridNotNormal := p081_l31_t35
end

-- The pieces are pairwise disjoint because of Errata Wilansky-016.
theorem problem_4_1_123_corrected {X : Type*} [TopologicalSpace X] {ι : Type*}
    (pieces : ι → Set X) (opened : ∀ i, IsOpen (pieces i))
    (normal : ∀ i, NormalSpace (pieces i)) (apart : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (cover : ⋃ i, pieces i = univ) : NormalSpace X := by
  constructor
  intro A B left right separated
  have localSeparation (i : ι) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      A ∩ pieces i ⊆ U ∧ B ∩ pieces i ⊆ V ∧ U ⊆ pieces i ∧ V ⊆ pieces i ∧ Disjoint U V := by
    letI := normal i
    let inclusion := (Subtype.val : pieces i → X)
    obtain ⟨U,V,first,second,covers,includes,disjoint⟩ := normal_separation
      (left.preimage (continuous_subtype_val (p := (· ∈ pieces i))))
      (right.preimage continuous_subtype_val)
      (disjoint_left.2 fun _ x y => disjoint_left.1 separated x y)
    refine ⟨inclusion '' U,inclusion '' V,(opened i).isOpenMap_subtype_val _ first,
      (opened i).isOpenMap_subtype_val _ second,fun x h => ⟨⟨x,h.2⟩,covers h.1,rfl⟩,
      fun x h => ⟨⟨x,h.2⟩,includes h.1,rfl⟩,?_,?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩; exact x.property
    · rintro _ ⟨x,_,rfl⟩; exact x.property
    · apply disjoint_left.2
      rintro _ ⟨x,inside,rfl⟩ ⟨y,member,equal⟩
      exact disjoint_left.1 disjoint inside (Subtype.ext equal ▸ member)
  choose U V first second covers includes inside withinPieces localApart using localSeparation
  have index (x : X) := mem_iUnion.1 (show x ∈ ⋃ i, pieces i by rw [cover]; trivial)
  refine ⟨_,_,isOpen_iUnion first,isOpen_iUnion second,?_,?_,disjoint_left.2 ?_⟩
  · intro x member; obtain ⟨i,belongs⟩ := index x; exact mem_iUnion.2 ⟨i,covers i ⟨member,belongs⟩⟩
  · intro x member; obtain ⟨i,belongs⟩ := index x; exact mem_iUnion.2 ⟨i,includes i ⟨member,belongs⟩⟩
  · intro x member other
    obtain ⟨i,inU⟩ := mem_iUnion.1 member
    obtain ⟨j,inV⟩ := mem_iUnion.1 other
    by_cases same : i = j
    · subst j; exact disjoint_left.1 (localApart i) inU inV
    · exact disjoint_left.1 (apart same) (inside i inU) (withinPieces j inV)
abbrev DisjointOpenNormalPiecesGlue := @problem_4_1_123_corrected

end Wilansky.TopologyForAnalysis.Chapter04
