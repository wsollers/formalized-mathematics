import Wilansky.TopologyForAnalysis.Chapter14.Separation
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Topology.Separation.Profinite

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set TopologicalSpace Chapter02
variable {X : Type*} [TopologicalSpace X]

abbrev example_14_1_3_lattice := Lattice
abbrev PairLattice := example_14_1_3_lattice -- 322:12-14 | Binary joins and meets. | Lattice
theorem p322_l14 {A : Type*} [Lattice A] (x y : A) :
    IsLUB {x,y} (x ⊔ y) ∧ IsGLB {x,y} (x ⊓ y) := ⟨isLUB_pair,isGLB_pair⟩
abbrev PairBoundLaws := @p322_l14 -- 322:14-17 | Joins and meets are the two extremal bounds. | isLUB_pair,isGLB_pair

def example_14_1_3_complete (A : Type*) [Lattice A] :=
  ∀ S : Set A, S.Nonempty → BddAbove S → ∃ a, IsLUB S a
abbrev ConditionalJoins := example_14_1_3_complete -- 322:17-19 | Only inhabited bounded families need suprema.

theorem p322_l19 {A : Type*} [Lattice A] (complete : ConditionalJoins A)
    {S : Set A} (member : S.Nonempty) (bounded : BddBelow S) : ∃ a, IsGLB S a := by
  obtain ⟨x,hit⟩ := member
  obtain ⟨a,bound⟩ := complete (lowerBounds S) bounded ⟨x,fun _ lower => lower hit⟩
  exact ⟨a,isLUB_lowerBounds.mp bound⟩
abbrev InfimumAsJoinOfLowerBounds := @p322_l19 -- 322:19-22 | Lower bounds themselves have a supremum. | isLUB_lowerBounds

abbrev p322_l24 (X : Type*) [TopologicalSpace X] := Clopens X
abbrev ClopenAlgebra := p322_l24 -- 322:24-25 | Clopens carry their inclusion lattice and Boolean operations. | TopologicalSpace.Clopens

theorem p322_l27 [ExtremallyDisconnected X] (S : Set (Clopens X)) :
    ∃ W : Clopens X, IsLUB S W ∧ (W : Set X) = closure (⋃ U ∈ S, (U : Set X)) := by
  let V := ⋃ U ∈ S, (U : Set X)
  have opened : IsOpen V := isOpen_biUnion fun U _ => U.isOpen
  refine ⟨⟨closure V,isClosed_closure,ExtremallyDisconnected.open_closure _ opened⟩,
    ⟨fun U member x hit => subset_closure (mem_iUnion₂.mpr ⟨U,member,hit⟩),?_⟩,rfl⟩
  intro W upper
  exact closure_minimal (iUnion₂_subset fun U member => upper member) W.isClosed
abbrev JoinAsClosedUnion := @p322_l27 -- 322:27-30 | Closing the union computes the actual clopen join.

theorem example_14_1_3 (basis : ZeroDimensional X) :
    ConditionalJoins (Clopens X) ↔ ExtremallyDisconnected X := by
  constructor
  · intro complete
    constructor
    intro G opened
    let S : Set (Clopens X) := {U | (U : Set X) ⊆ G}
    obtain ⟨H,upper,least⟩ := complete S ⟨⊥,empty_subset _⟩ ⟨⊤,fun _ _ => le_top⟩
    have lower : closure G ⊆ H := by
      apply closure_minimal _ H.isClosed
      intro x member
      obtain ⟨U,both,inside,subset⟩ := clopenLocalTest.mp basis x G member opened
      exact upper (a := (⟨U,both⟩ : Clopens X)) subset inside
    have other : (H : Set X) ⊆ closure G := by
      intro x member
      by_contra outside
      obtain ⟨U,both,inside,small⟩ :=
        clopenLocalTest.mp basis x _ outside isClosed_closure.isOpen_compl
      have avoid := least (a := (⟨Uᶜ,both.compl⟩ : Clopens X))
        (fun V below y hit hy => small hy (subset_closure (below hit)))
      exact avoid member inside
    rw [Subset.antisymm lower other]
    exact H.isOpen
  intro property S _ _
  obtain ⟨W,join,_⟩ := p322_l27 S
  exact ⟨W,join⟩
abbrev CompleteClopenCriterion := @example_14_1_3 -- 322:24-45 | On a space with a clopen basis bounded completeness is equivalent to extremal disconnectedness.

theorem p322_l49 [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] : ZeroDimensional X :=
  clopenLocalTest.mpr fun _ _ member opened => compact_exists_isClopen_in_isOpen opened member
abbrev CompactTotallyDisconnectedClopenBasis := @p322_l49 -- 322:49-50 | Totally disconnected compact Hausdorff spaces have a clopen basis. | compact_exists_isClopen_in_isOpen

private theorem transferJoins {B C : Type*} [Lattice B] [Lattice C] (e : B ≃o C)
    (complete : ConditionalJoins B) : ConditionalJoins C := by
  rintro S ⟨x,hit⟩ ⟨y,bound⟩
  obtain ⟨a,upper,least⟩ := complete (e.symm '' S)
    ⟨_,mem_image_of_mem _ hit⟩ ⟨e.symm y,by rintro _ ⟨z,hz,rfl⟩; exact e.symm.monotone (bound hz)⟩
  refine ⟨e a,fun z hz => by simpa using e.monotone (upper (mem_image_of_mem _ hz)),?_⟩
  intro c high
  have le : a ≤ e.symm c := least (by rintro _ ⟨z,hz,rfl⟩; exact e.symm.monotone (high hz))
  simpa using e.monotone le

theorem p322_l51 [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {A : Type*} [BooleanAlgebra A] (repr : A ≃o Clopens X) :
    ConditionalJoins A ↔ ExtremallyDisconnected X :=
  Iff.trans ⟨transferJoins repr,transferJoins repr.symm⟩ (example_14_1_3 p322_l49)
abbrev CompletenessThroughStoneRepresentation := @p322_l51 -- 322:50-51 | An order representation transports the criterion to its Boolean algebra.

private theorem infiniteLowerSplit {B : Type*} [BooleanAlgebra B] {b : B}
    (large : (Iic b).Infinite) : ∃ a < b, (Iic a).Infinite := by
  obtain ⟨c,below,nonzero,different⟩ : ∃ c ≤ b, c ≠ ⊥ ∧ c ≠ b := by
    by_contra! small
    exact large (((finite_singleton b).insert ⊥).subset fun c below =>
      or_iff_not_imp_left.mpr fun nonzero => small c below nonzero)
  by_cases many : (Iic c).Infinite
  · exact ⟨c,lt_of_le_of_ne below different,many⟩
  refine ⟨b ⊓ cᶜ,lt_of_le_of_ne inf_le_left (fun same => nonzero ?_),fun few => ?_⟩
  · have le : c ≤ cᶜ := below.trans (same ▸ inf_le_right : b ≤ cᶜ)
    exact (inf_eq_left.mpr le).symm.trans inf_compl_eq_bot
  apply large
  apply (((not_not.mp many : (Iic c).Finite).prod few).image
    (fun pair : B × B => pair.1 ⊔ pair.2)).subset
  intro x member
  exact ⟨(x ⊓ c,x ⊓ cᶜ),⟨inf_le_right,inf_le_inf_right _ member⟩,
    by simp [← inf_sup_left]⟩

theorem problem_14_1_202 (B : Type*) [CompleteBooleanAlgebra B] [Countable B] : Finite B := by
  classical
  by_contra! infinite
  let Large := {b : B // (Iic b).Infinite}
  let next (b : Large) : Large := ⟨(infiniteLowerSplit b.property).choose,
    (infiniteLowerSplit b.property).choose_spec.2⟩
  let chain : ℕ → Large := Nat.rec ⟨⊤,by simpa using (infinite_univ (α := B))⟩
    (fun _ b => next b)
  let a (n : ℕ) := (chain n).val
  have falls : StrictAnti a := strictAnti_nat_of_succ_lt fun n =>
    (infiniteLowerSplit (chain n).property).choose_spec.1
  let piece (n : ℕ) := a n ⊓ (a (n+1))ᶜ
  have apart {m n : ℕ} (less : m < n) : Disjoint (piece m) (piece n) :=
    disjoint_compl_left.mono inf_le_right (inf_le_left.trans (falls.antitone less))
  let code (S : Set ℕ) := ⨆ n ∈ S, piece n
  have decode (S : Set ℕ) (m : ℕ) : m ∈ S ↔ ¬ Disjoint (piece m) (code S) := by
    constructor
    · intro hit separate
      have zero := separate.mono_right (le_iSup₂ (f := fun n (_ : n ∈ S) => piece n) m hit)
      have empty := disjoint_self.mp zero
      have equality : a m = a (m+1) := by
        calc
          a m = (a m ⊓ a (m+1)) ⊔ piece m := by simp [piece,← inf_sup_left]
          _ = a (m+1) := by rw [empty,sup_eq_left.mpr bot_le,inf_eq_right.mpr (falls (Nat.lt_succ_self m)).le]
      exact (falls (Nat.lt_succ_self m)).ne equality.symm
    intro notApart
    by_contra miss
    apply notApart
    exact disjoint_iSup_iff.mpr fun n => disjoint_iSup_iff.mpr fun hit =>
      (lt_or_gt_of_ne (show m ≠ n from fun equal => miss (equal ▸ hit))).elim
        apart (fun greater => (apart greater).symm)
  have injective : Function.Injective code := by
    intro S T same
    ext n
    rw [decode,decode,same]
  obtain ⟨label,distinct⟩ := Countable.exists_injective_nat B
  exact Function.cantor_injective (label ∘ code) (distinct.comp injective)
abbrev CountableCompleteBooleanAlgebraFinite := problem_14_1_202 -- 324:12-15 | Successive differences of a decreasing chain encode the full power set of the naturals. | disjoint_iSup_iff

end Wilansky.TopologyForAnalysis.Chapter14
