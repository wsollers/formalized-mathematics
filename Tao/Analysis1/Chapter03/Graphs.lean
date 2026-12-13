import Tao.Analysis1.Chapter03.Families
import Mathlib.Data.Set.Prod

/-! §3.5. From the ordinary subset scheme back to function sets. -/

namespace Tao.Analysis1.Chapter03

variable {X Y : Type*}

def exercise_3_5_10_graph (f : X → Y) : Set (X × Y) := Set.range fun x => (x,f x)

abbrev Graph := @exercise_3_5_10_graph

theorem exercise_3_5_10 (f g : X → Y) :
    f = g ↔ exercise_3_5_10_graph f = exercise_3_5_10_graph g := (remark_3_3_6 f g).symm

abbrev EqualityByGraphs := @exercise_3_5_10

theorem exercise_3_5_10_converse (G : Set (X × Y)) (h : ∀ x, ∃! y, (x,y) ∈ G) :
    ∃! f : X → Y, exercise_3_5_10_graph f = G := by
  obtain ⟨f,hf,_⟩ := (p067_l23 (fun x y => (x,y) ∈ G)).mp h
  have e : exercise_3_5_10_graph f = G := by
    ext ⟨x,y⟩
    rw [← hf x y]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨rfl,k⟩ := Prod.mk.inj hz
      exact k.symm
    · rintro rfl; exact ⟨x,rfl⟩
  exact ⟨f,e,fun g hg => (exercise_3_5_10 g f).mpr (hg.trans e.symm)⟩

abbrev GraphToUniqueMap := @exercise_3_5_10_converse

theorem exercise_3_5_11 (X Y : Type*) : ∃ F : Set (X → Y), ∀ f, f ∈ F := by
  -- Use the subset scheme as a premise here, not its previous derivation
  -- from a function space. Only the predicate presentation of powersets is used.
  let P := 𝒫 (Set.univ : Set (X × Y))
  obtain ⟨G,hG⟩ := axiom_3_5 P (fun R => ∀ x, ∃! y, (x,y) ∈ R)
  obtain ⟨F,hF⟩ := axiom_3_6 G (fun R f => exercise_3_5_10_graph f = R)
    (fun R h f g a b => (exercise_3_5_10_converse R ((hG _).mp h).2).unique a b)
  refine ⟨F, fun f => (hF _).mpr ⟨exercise_3_5_10_graph f, (hG _).mpr ⟨Set.subset_univ _, ?_⟩, rfl⟩⟩
  intro x
  refine ⟨f x, ⟨x,rfl⟩, ?_⟩
  rintro y ⟨z,h⟩
  obtain ⟨rfl,k⟩ := Prod.mk.inj h
  exact k.symm

abbrev MapSetByGraphReplacement := exercise_3_5_11

end Tao.Analysis1.Chapter03
