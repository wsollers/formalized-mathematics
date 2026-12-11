import Halmos.NaiveSetTheory.Section17.Continuation

/-! Compatible continuation chains, expressed as restrictions of their union relation. -/
namespace Halmos.NaiveSetTheory.Section17
open scoped InitialSeg PrincipalSeg
universe u v
variable {α : Type u} {ι : Type v}

theorem ContinuationUnionRelationBridge (A : ι → Set α) (hA : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i)
    (r : α → α → Prop) {x y : α} (hx : x ∈ ⋃ i, A i) (hy : y ∈ ⋃ i, A i) :
    r x y ↔ ∃ i, x ∈ A i ∧ y ∈ A i ∧ r x y := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    rcases hA i j with hij | hji
    · exact ⟨j,hij hi,hj,h⟩
    · exact ⟨i,hi,hji hj,h⟩
  · rintro ⟨_,_,_,h⟩; exact h

theorem theorem_P076L011 (A : ι → Set α) (r : α → α → Prop)
    (hA : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i)
    (hwo : ∀ i, IsWellOrder (A i) (fun x y => r x.val y.val))
    (hinit : ∀ i j x, x ∈ A i → ∀ y, y ∈ A j → r y x → y ∈ A i) :
    IsWellOrder (⋃ i, A i) (fun x y => r x.val y.val) ∧
      ∀ i, ∃ e : (fun x y : A i => r x.val y.val) ≼i
        (fun x y : (⋃ i, A i) => r x.val y.val),
        (∀ x, (e x).val = x.val) ∧ (A i ≠ (⋃ i, A i) →
          Nonempty ((fun x y : A i => r x.val y.val) ≺i (fun x y : (⋃ i, A i) => r x.val y.val))) := by
  let U : Set α := ⋃ i, A i
  have hU : IsWellOrder U (fun x y => r x.val y.val) := by
    refine { wf := ?_, trichotomous := ?_ }
    · apply WellFounded.wellFounded_iff_has_min.mpr
      intro E hE
      obtain ⟨x,hx⟩ := hE
      obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp x.property
      let inc : A i → U := fun a => ⟨a.val,Set.mem_iUnion.mpr ⟨i,a.property⟩⟩
      let F : Set (A i) := inc ⁻¹' E
      obtain ⟨a,ha,hmin⟩ := (hwo i).wf.has_min F ⟨⟨x.val,hxi⟩,hx⟩
      refine ⟨inc a,ha,fun y hy hya => ?_⟩
      obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp y.property
      have hyi := hinit i j a.val a.property y.val hyj hya
      exact hmin ⟨y.val,hyi⟩ hy hya
    · intro x y hxy hyx
      obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp x.property
      obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp y.property
      rcases hA i j with hij | hji
      · exact Subtype.ext (congrArg (fun z : A j => z.val)
          ((hwo j).trichotomous ⟨x.val,hij hxi⟩ ⟨y.val,hyj⟩ hxy hyx))
      · exact Subtype.ext (congrArg (fun z : A i => z.val)
          ((hwo i).trichotomous ⟨x.val,hxi⟩ ⟨y.val,hji hyj⟩ hxy hyx))
  refine ⟨hU,fun i => ?_⟩
  let e : (fun x y : A i => r x.val y.val) ≼i (fun x y : U => r x.val y.val) := {
    toFun := fun a => ⟨a.val,Set.mem_iUnion.mpr ⟨i,a.property⟩⟩
    inj' := fun _ _ he => Subtype.ext (congrArg (fun z : U => z.val) he)
    map_rel_iff' := Iff.rfl
    mem_range_of_rel' := by
      intro x y hyx
      obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp y.property
      exact ⟨⟨y.val,hinit i j x.val x.property y.val hyj hyx⟩,Subtype.ext rfl⟩ }
  refine ⟨e,fun _ => rfl,fun hne => ?_⟩
  letI := hU
  apply Nonempty.intro (e.toPrincipalSeg ?_)
  intro hs
  apply hne
  apply Set.Subset.antisymm (Set.subset_iUnion A i)
  intro x hx
  obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
  have he : y.val = x := congrArg Subtype.val hy
  exact he ▸ y.property
abbrev UnionOfContinuationChain := @theorem_P076L011

theorem theorem_P076L012 (A : ι → Set α) (hA : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i)
    (r s : α → α → Prop)
    (hr : ∀ x y, r x y → x ∈ (⋃ i, A i) ∧ y ∈ (⋃ i, A i))
    (hs : ∀ x y, s x y → x ∈ (⋃ i, A i) ∧ y ∈ (⋃ i, A i))
    (he : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, r x y ↔ s x y) : r = s := by
  funext x y
  apply propext
  constructor
  · intro h
    obtain ⟨i,hx,hy,h⟩ := (ContinuationUnionRelationBridge A hA r (hr x y h).1 (hr x y h).2).mp h
    exact (he i x hx y hy).mp h
  · intro h
    obtain ⟨i,hx,hy,h⟩ := (ContinuationUnionRelationBridge A hA s (hs x y h).1 (hs x y h).2).mp h
    exact (he i x hx y hy).mpr h
abbrev ContinuationUnionOrderUnique := @theorem_P076L012

theorem theorem_P076L018 :
    (∀ n : ℕ, WellOrderedSet (OrderDual (Fin n))) ∧
      (⋃ n : ℕ, Set.Iio n) = Set.univ ∧ ¬ WellOrderedSet (OrderDual ℕ) := by
  refine ⟨fun _ => inferInstance, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro n
    exact Set.mem_iUnion.mpr ⟨n+1,Nat.lt_succ_self n⟩
  · intro h
    obtain ⟨a,ha⟩ := WellOrderedSetBridge.mp h Set.univ ⟨0,Set.mem_univ _⟩
    have := ha.2 (Set.mem_univ (show OrderDual ℕ from a+1))
    change (show ℕ from a)+1 ≤ (show ℕ from a) at this
    omega
abbrev OrderPreservingUnionNeedNotWellOrder := theorem_P076L018

theorem prose_candidate_P076L033 [LinearOrder α] (U B E : Set α) (hE : E ⊆ U)
    (hinit : ∀ x ∈ B, ∀ y ∈ U, y < x → y ∈ B)
    {a : α} (ha : IsLeast (E ∩ B) a) : IsLeast E a := by
  refine ⟨ha.1.1,fun x hx => ?_⟩
  by_contra hn
  have hxa := lt_of_not_ge hn
  exact (not_lt_of_ge (ha.2 ⟨hx,hinit a ha.1.2 x (hE hx) hxa⟩)) hxa
abbrev ContinuationUnionSubsetLeast := @prose_candidate_P076L033

end Halmos.NaiveSetTheory.Section17
