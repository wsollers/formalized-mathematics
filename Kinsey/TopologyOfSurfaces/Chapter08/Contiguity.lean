import Kinsey.TopologyOfSurfaces.Chapter08.SubdivisionMap

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07 Set
noncomputable section

variable {V W U X Y Z : Type} {K : Supports V X} {L : Supports W Y} {M : Supports U Z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev H (K : Supports V X) (j : ℕ) := ((simplices K).window j).H

lemma morph_comp (a : Morph K L) (b : Morph L M) (j : ℕ) :
    ((a.thenMap b).action.arrow j).onH =
      (b.action.arrow j).onH.comp (a.action.arrow j).onH := by
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (relations ((simplices K).window j).d
    ((simplices K).window j).b).mkQ_surjective z
  rfl

lemma morph_id (K : Supports V X) (j : ℕ) :
    ((Morph.identity K).action.arrow j).onH = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (relations ((simplices K).window j).d
    ((simplices K).window j).b).mkQ_surjective z
  rfl

lemma vertex_action {g : V → W} (h : OnFaces K L g) (j : ℕ) :
    ((Morph.vertex h).action.arrow j).onH = theorem_7_8 h j := by
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (relations ((simplices K).window j).d
    ((simplices K).window j).b).mkQ_surjective z
  rfl

variable {f : X → Y} {g h : V → W}

def between (p : Approximates K L f g) (q : Approximates K L f h) : Carrier K L where
  holds s t := t ⊆ g '' s ∪ h '' s
  mono e a := a.trans (union_subset_union (image_mono e) (image_mono e))
  valid := by
    rintro s t ⟨x,hx⟩ ht
    exact ⟨f x,ht.trans (union_subset ((image_mono hx).trans (p182_l11 p x))
      ((image_mono hx).trans (p182_l11 q x)))⟩
  base _ := empty_subset _
  apex := by
    rintro s _ ⟨v,hv⟩
    exact ⟨g v,fun _ ht => insert_subset (.inl (mem_image_of_mem _ hv)) ht⟩

theorem p188_l02 (p : Approximates K L f g) (q : Approximates K L f h)
    (x : X) (t : List V) (ht : letters t ⊆ K.face x) (i : ℕ) :
    Fits L (letters (((t.take (i+1)).map h) ++ (t.drop i).map g)) := by
  refine ⟨f x,?_⟩
  intro w hw
  rcases List.mem_append.mp hw with l|r
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp l
    have hin : v ∈ t := by
      rw [← List.take_append_drop (i+1) t]
      exact List.mem_append.mpr (.inl hv)
    exact p182_l11 q x (mem_image_of_mem _ (ht hin))
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp r
    exact p182_l11 p x (mem_image_of_mem _ (ht (List.mem_of_mem_drop hv)))
abbrev MixedPrismWordsSupported := @p188_l02

theorem theorem_8_16_chains (p : Approximates K L f g) (q : Approximates K L f h) :
    ChainHomotopic (Morph.vertex p.2.1).action (Morph.vertex q.2.1).action := by
  apply (between p q).homotopy
  · intro t _
    change push g (word t) ∈ _
    rw [pushWord]
    refine inBlock (t := t.map g) (n := t.length) (by simp) ?_
    rw [Frame.lettersMap]
    exact subset_union_left
  · intro t _
    change push h (word t) ∈ _
    rw [pushWord]
    refine inBlock (t := t.map h) (n := t.length) (by simp) ?_
    rw [Frame.lettersMap]
    exact subset_union_right
abbrev ApproximantCylinderOnChains := @theorem_8_16_chains

theorem p184_l36 (p : Approximates K L f g) (q : Approximates K L f h) (j : ℕ) :
    theorem_7_8 p.2.1 j = theorem_7_8 q.2.1 j := by
  rw [← vertex_action,← vertex_action]
  exact theorem_8_18 _ _ (theorem_8_16_chains p q) j
abbrev SameSourceChoiceIndependent := @p184_l36

lemma approximatesId (K : Supports V X) : Approximates K K id id :=
  p184_l22 continuous_id (by intro v; simp)

lemma idAction (K : Supports V X) (j : ℕ) :
    theorem_7_8 (approximatesId K).2.1 j = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (relations ((simplices K).window j).d
    ((simplices K).window j).b).mkQ_surjective x
  apply congrArg (cls ((simplices K).window j))
  apply Subtype.ext
  exact Subtype.ext (LinearMap.congr_fun pushId (z.val : supported K j).val)

theorem theorem_8_2_simplicial (P : Frame X) (j : ℕ) :
    Function.LeftInverse (theorem_7_8 P.projection.2.1 j) (P.subdivide.action.arrow j).onH ∧
    Function.RightInverse (theorem_7_8 P.projection.2.1 j) (P.subdivide.action.arrow j).onH := by
  have a := theorem_8_18 _ _ P.leftChain j
  have b := theorem_8_18 _ _ P.rightChain j
  rw [morph_comp,morph_id,Frame.project,vertex_action] at a b
  exact ⟨LinearMap.congr_fun a,LinearMap.congr_fun b⟩
abbrev SubdivisionInverseProjection := @theorem_8_2_simplicial

def p184_l33 (P : Frame X) (j : ℕ) : H P.support j ≃ₗ[ℤ] H P.sd.support j :=
  LinearEquiv.ofBijective (P.subdivide.action.arrow j).onH
    ⟨(theorem_8_2_simplicial P j).1.injective,(theorem_8_2_simplicial P j).2.surjective⟩
abbrev OneStepSubdivisionIso := @p184_l33

end
end Kinsey.TopologyOfSurfaces.Chapter08
