import Halmos.NaiveSetTheory.Section18.Comparison

/-! The direct comparison construction by matching principal initial segments. -/
namespace Halmos.NaiveSetTheory.Section18
universe u v
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
variable [WellFoundedLT α] [WellFoundedLT β]

def definition_P081L029 (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Set α :=
  {a | ∃ b : β, Nonempty (Set.Iio a ≃o Set.Iio b)}
abbrev MatchedInitialSegmentDomain := definition_P081L029

theorem MatchedTargetUnique {a : α} {b c : β}
    (e : Set.Iio a ≃o Set.Iio b) (f : Set.Iio a ≃o Set.Iio c) : b = c := by
  let he := PrincipalSeg.relIsoTrans e.toRelIsoLT (PrincipalSeg.ofElement (· < ·) b)
  let hf := PrincipalSeg.relIsoTrans f.toRelIsoLT (PrincipalSeg.ofElement (· < ·) c)
  exact congrArg PrincipalSeg.top (Subsingleton.elim he hf)

noncomputable def MatchedMap (a : MatchedInitialSegmentDomain α β) : β :=
  Classical.choose a.property

noncomputable def MatchedSegmentIso (a : MatchedInitialSegmentDomain α β) :
    Set.Iio a.val ≃o Set.Iio (MatchedMap a) :=
  Classical.choice (Classical.choose_spec a.property)

def RestrictSegmentIso {a : α} {b : β} (e : Set.Iio a ≃o Set.Iio b) (c : Set.Iio a) :
    Set.Iio c.val ≃o Set.Iio (e c).val where
  toFun d := ⟨(e ⟨d.val,d.property.trans c.property⟩).val, e.strictMono d.property⟩
  invFun d := ⟨(e.symm ⟨d.val,d.property.trans (e c).property⟩).val, by
    have h := e.symm.strictMono (show (⟨d.val,d.property.trans (e c).property⟩ : Set.Iio b) < e c from d.property)
    rw [e.symm_apply_apply] at h
    exact h⟩
  left_inv d := by
    apply Subtype.ext
    exact congrArg (fun z : Set.Iio a => z.val) (e.symm_apply_apply ⟨d.val,d.property.trans c.property⟩)
  right_inv d := by
    apply Subtype.ext
    exact congrArg (fun z : Set.Iio b => z.val) (e.apply_symm_apply ⟨d.val,d.property.trans (e c).property⟩)
  map_rel_iff' := e.le_iff_le

theorem MatchedBelow (a : MatchedInitialSegmentDomain α β) {c : α} (h : c < a.val) :
    ∃ hc : c ∈ MatchedInitialSegmentDomain α β,
      MatchedMap ⟨c,hc⟩ = (MatchedSegmentIso a ⟨c,h⟩).val := by
  let e := RestrictSegmentIso (MatchedSegmentIso a) ⟨c,h⟩
  have hc : c ∈ MatchedInitialSegmentDomain α β := ⟨_,⟨e⟩⟩
  exact ⟨hc, MatchedTargetUnique (MatchedSegmentIso ⟨c,hc⟩) e⟩

theorem MatchedMapStrictMono : StrictMono (MatchedMap (α := α) (β := β)) := by
  intro a b hab
  obtain ⟨ha,he⟩ := MatchedBelow b hab
  exact he ▸ (MatchedSegmentIso b ⟨a.val,hab⟩).property

noncomputable def MatchedInclusion : MatchedInitialSegmentDomain α β ≤i α where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl
  mem_range_of_rel' := by
    intro a b hb
    obtain ⟨hm,_⟩ := MatchedBelow a hb
    exact ⟨⟨b,hm⟩,rfl⟩

noncomputable def MatchedInitialEmbedding : MatchedInitialSegmentDomain α β ≤i β where
  toFun := MatchedMap
  inj' := MatchedMapStrictMono.injective
  map_rel_iff' := MatchedMapStrictMono.lt_iff_lt
  mem_range_of_rel' := by
    intro a b hb
    let c := (MatchedSegmentIso a).symm ⟨b,hb⟩
    obtain ⟨hc,he⟩ := MatchedBelow a c.property
    refine ⟨⟨c.val,hc⟩,he.trans ?_⟩
    exact congrArg Subtype.val ((MatchedSegmentIso a).apply_symm_apply ⟨b,hb⟩)

theorem prose_candidate_P081L032 :
    (∃ e : MatchedInitialSegmentDomain α β ≃o Set.range (MatchedMap (α := α) (β := β)),
      ∀ a, (e a).val = MatchedMap a) ∧
    IsLowerSet (MatchedInitialSegmentDomain α β) ∧
    IsLowerSet (Set.range (MatchedMap (α := α) (β := β))) ∧
    (MatchedInitialSegmentDomain α β = Set.univ ∨
      ∃ a : α, MatchedInitialSegmentDomain α β = Set.Iio a) ∧
    (Set.range (MatchedMap (α := α) (β := β)) = Set.univ ∨
      ∃ b : β, Set.range (MatchedMap (α := α) (β := β)) = Set.Iio b) ∧
    (MatchedInitialSegmentDomain α β = Set.univ ∨
      ∃ a : α, MatchedInitialSegmentDomain α β = Set.Iio a ∧
        Set.range (MatchedMap (α := α) (β := β)) = Set.univ) := by
  classical
  let i := MatchedInclusion (α := α) (β := β)
  let j := MatchedInitialEmbedding (α := α) (β := β)
  have hi : Set.range i = MatchedInitialSegmentDomain α β := by
    ext a
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property, fun ha => ⟨⟨a,ha⟩,rfl⟩⟩
  have hj : Set.range j = Set.range (MatchedMap (α := α) (β := β)) := rfl
  have hd := i.eq_or_principal
  have hr := j.eq_or_principal
  have hdx : MatchedInitialSegmentDomain α β = Set.univ ∨
      ∃ a, MatchedInitialSegmentDomain α β = Set.Iio a := by
    rcases hd with h | ⟨a,ha⟩
    · exact Or.inl (hi.symm.trans (Set.range_eq_univ.mpr h))
    · exact Or.inr ⟨a,hi.symm.trans (Set.ext ha)⟩
  have hrx : Set.range (MatchedMap (α := α) (β := β)) = Set.univ ∨
      ∃ b, Set.range (MatchedMap (α := α) (β := β)) = Set.Iio b := by
    rcases hr with h | ⟨b,hb⟩
    · exact Or.inl (Set.range_eq_univ.mpr h)
    · exact Or.inr ⟨b,Set.ext hb⟩
  refine ⟨?_, ?_, j.isLowerSet_range, hdx, hrx, ?_⟩
  · exact ⟨{
      toEquiv := Equiv.ofInjective j j.injective
      map_rel_iff' := j.le_iff_le }, fun _ => rfl⟩
  · rw [← hi]
    exact i.isLowerSet_range
  · by_cases hs : Function.Surjective i
    · exact Or.inl (hi.symm.trans (Set.range_eq_univ.mpr hs))
    · let p := i.toPrincipalSeg hs
      have hjSurj : Function.Surjective j := by
        by_contra hn
        let q := j.toPrincipalSeg hn
        have he : Nonempty (Set.Iio p.top ≃o Set.Iio q.top) :=
          ⟨p.orderIsoIio.symm.trans q.orderIsoIio⟩
        have hm : p.top ∈ MatchedInitialSegmentDomain α β := ⟨q.top,he⟩
        have hx : p.top ∈ Set.range p := ⟨⟨p.top,hm⟩,rfl⟩
        exact lt_irrefl p.top (p.mem_range_iff_rel.mp hx)
      exact Or.inr ⟨p.top,hi.symm.trans p.range_eq,Set.range_eq_univ.mpr hjSurj⟩
abbrev MatchedInitialSegmentsExhaustOneSide := @prose_candidate_P081L032

theorem exercise_P081L034 (A : Set α) : Nonempty (A ≃o α) ∨
    ∃ a : α, Nonempty (A ≃o Set.Iio a) := by
  let f : A ≤i α := (Subrel.relEmbedding (· < ·) A).collapse
  rcases f.principalSumRelIso with p | e
  · exact Or.inr ⟨p.top,⟨p.orderIsoIio⟩⟩
  · exact Or.inl ⟨OrderIso.ofRelIsoLT e⟩
abbrev WellOrderedSubsetSimilarToWholeOrSegment := @exercise_P081L034

theorem exercise_P081L035 (e : α ≃o β) (E : Set α) :
    (∀ a, IsLUB E a ↔ IsLUB (e '' E) (e a)) ∧
    ((∃ a, IsLUB E a) ↔ ∃ b, IsLUB (e '' E) b) := by
  refine ⟨fun _ => e.isLUB_image'.symm, ?_⟩
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨e a,e.isLUB_image'.mpr ha⟩
  · rintro ⟨b,hb⟩
    exact ⟨e.symm b,e.isLUB_image.mp hb⟩
abbrev SimilarityPreservesSuprema := @exercise_P081L035

end Halmos.NaiveSetTheory.Section18
