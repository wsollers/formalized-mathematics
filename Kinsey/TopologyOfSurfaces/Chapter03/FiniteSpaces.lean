import Kinsey.TopologyOfSurfaces.Chapter03.Bases
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Data.Fintype.Powerset

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Topology
noncomputable section

variable {X : Type*}

/-- An arrow from `x` to `y` requires the inclusion of `y` whenever `x` is included. -/
def arrowSpace (r : X → X → Prop) : TopologicalSpace X where
  IsOpen U := ∀ x y, r x y → x ∈ U → y ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun _ _ h k x y a b => ⟨h x y a b.1, k x y a b.2⟩
  isOpen_sUnion := by
    intro C h x y a b
    obtain ⟨U,hU,hx⟩ := mem_sUnion.mp b
    exact mem_sUnion.mpr ⟨U,hU,h U hU x y a hx⟩

def pairSpace (p : Bool → Prop) := arrowSpace (fun x _ => ¬ p x)

theorem figure_3_1 :
    (∀ p : Bool → Prop, ∀ U, IsOpen[pairSpace p] U ↔
      U = ∅ ∨ U = univ ∨ ∃ x, p x ∧ U = {x}) ∧
    (∀ t : TopologicalSpace Bool, ∃! p, pairSpace p = t) := by
  have spec (p : Bool → Prop) (U : Set Bool) :
      IsOpen[pairSpace p] U ↔ U = ∅ ∨ U = univ ∨ ∃ x, p x ∧ U = {x} := by
    constructor
    · intro h
      by_cases e : U = ∅
      · exact Or.inl e
      by_cases a : U = univ
      · exact Or.inr (Or.inl a)
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
      refine Or.inr (Or.inr ⟨x, Classical.byContradiction fun hn => a
        (eq_univ_iff_forall.mpr fun y => h x y hn hx), ?_⟩)
      apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
      intro y hy
      by_contra hn
      apply a
      apply eq_univ_iff_forall.mpr
      intro z
      cases x <;> cases y <;> cases z <;> simp_all
    · rintro (rfl | rfl | ⟨x,hx,rfl⟩)
      · exact @isOpen_empty Bool (pairSpace p)
      · exact @isOpen_univ Bool (pairSpace p)
      · intro a b ha h
        exact (ha ((mem_singleton_iff.mp h).symm ▸ hx)).elim
  refine ⟨spec, fun t => ?_⟩
  letI : TopologicalSpace Bool := t
  refine ⟨fun x => IsOpen[t] {x}, ?_, ?_⟩
  · apply TopologicalSpace.ext_iff.mpr
    intro U
    constructor
    · rw [spec]
      rintro (rfl | rfl | ⟨x,hx,rfl⟩)
      exacts [isOpen_empty, isOpen_univ, hx]
    · intro h x y hn hx
      by_contra hy
      apply hn
      suffices U = {x} by rwa [← this]
      ext z
      cases x <;> cases y <;> cases z <;> simp_all
  · intro q h
    funext x
    apply propext
    rw [← h, spec]
    have hne : ({x} : Set Bool) ≠ univ := by
      intro e
      have hx := eq_univ_iff_forall.mp e (!x)
      cases x <;> simp at hx
    constructor
    · exact fun hx => Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · rintro (he | hu | ⟨y, hy, he⟩)
      · exact (singleton_ne_empty x he).elim
      · exact (hne hu).elim
      · exact (singleton_eq_singleton_iff.mp he).symm ▸ hy

abbrev TwoPointTopologies := figure_3_1

def diagram [TopologicalSpace X] (x y : X) : Prop := y ⤳ x

theorem diagram_recovers [t : TopologicalSpace X] [Finite X] :
    arrowSpace (diagram (X := X)) = t := by
  apply TopologicalSpace.ext_iff.mpr
  intro U
  change (∀ x y, y ⤳ x → x ∈ U → y ∈ U) ↔ IsOpen U
  rw [isOpen_iff_forall_specializes]
  exact ⟨fun h x y => h y x, fun h x y => h y x⟩

abbrev Three := Fin 3

/-- Enumerate the open sets of a given arrow drawing by retaining subsets
closed under its arrows. The enumeration considers the empty subset too. -/
def openList (r : Three → Three → Prop) : Finset (Finset Three) := by
  classical
  exact Finset.univ.powerset.filter (fun U => ∀ x y, r x y → x ∈ U → y ∈ U)

theorem exercise_3_3 :
    (∀ r : Three → Three → Prop, ∀ U : Finset Three,
      U ∈ openList r ↔ IsOpen[arrowSpace r] (U : Set Three)) ∧
    (∀ t : TopologicalSpace Three, ∃ r : Three → Three → Prop,
      arrowSpace r = t ∧ ∀ U : Set Three,
        IsOpen[t] U ↔ ∃ V ∈ openList r, (V : Set Three) = U) := by
  classical
  have listed (r : Three → Three → Prop) (U : Finset Three) :
      U ∈ openList r ↔ IsOpen[arrowSpace r] (U : Set Three) := by
    rw [openList, Finset.mem_filter, Finset.mem_powerset, and_iff_right (Finset.subset_univ _)]
    rfl
  refine ⟨listed, fun t => ?_⟩
  letI : TopologicalSpace Three := t
  let r := diagram (X := Three)
  have e : arrowSpace r = t := diagram_recovers
  refine ⟨r,e,fun U => ?_⟩
  constructor
  · intro h
    refine ⟨U.toFinset, (listed _ _).mpr ?_, Set.coe_toFinset U⟩
    rwa [e, Set.coe_toFinset]
  · rintro ⟨V,hV,rfl⟩
    rw [← e]
    exact (listed _ _).mp hV
abbrev ThreePointDiagramsAndOpenLists := exercise_3_3

end
end Kinsey.TopologyOfSurfaces.Chapter03
