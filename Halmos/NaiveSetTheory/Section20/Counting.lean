import Halmos.NaiveSetTheory.Section20.Ordinals

/-! Counting a well order by the ZFSet ordinals of its predecessor segments. -/
namespace Halmos.NaiveSetTheory.Section20
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

abbrev OrdinalRepresentation (X : Type u) [LinearOrder X] (A : ZFSet.{u}) :=
  A.IsOrdinal ∧ Nonempty (((· < ·) : X → X → Prop) ≃r Subrel (· ∈ ·) (· ∈ A))

def definition_P088L029 (x : X) (A : ZFSet.{u}) := OrdinalRepresentation (Set.Iio x) A
abbrev OrdinalRepresentativeFormula := @definition_P088L029

noncomputable def CountingMap (x : X) : ZFSet.{u} := (Ordinal.typein ((· < ·) : X → X → Prop) x).toZFSet

theorem CountingMapRange :
    ZFSet.range (CountingMap : X → ZFSet.{u}) = (Ordinal.type ((· < ·) : X → X → Prop)).toZFSet := by
  ext A
  rw [ZFSet.mem_range,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨Ordinal.typein ((· < ·) : X → X → Prop) x,Ordinal.typein_lt_type ((· < ·) : X → X → Prop) x,rfl⟩
  · rintro ⟨o,ho,he⟩
    obtain ⟨x,hx⟩ := Ordinal.typein_surj ((· < ·) : X → X → Prop) ho
    exact ⟨x,by change (Ordinal.typein ((· < ·) : X → X → Prop) x).toZFSet = A; rw [hx,he]⟩

noncomputable def CountingSimilarity :
    ((· < ·) : X → X → Prop) ≃r
      Subrel (· ∈ ·) (· ∈ ZFSet.range (CountingMap : X → ZFSet.{u})) := by
  let f : X → {a : ZFSet.{u} // a ∈ ZFSet.range (CountingMap : X → ZFSet.{u})} :=
    fun x => ⟨CountingMap x,ZFSet.mem_range_self x⟩
  have hi : Function.Injective f := by
    intro x y h
    apply (Ordinal.typein_injective ((· < ·) : X → X → Prop))
    apply Ordinal.toZFSet_injective
    exact congrArg (fun z : {a : ZFSet.{u} // a ∈ ZFSet.range (CountingMap : X → ZFSet.{u})} => z.val) h
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨x,hx⟩ := ZFSet.mem_range.mp a.property
    exact ⟨x,Subtype.ext hx⟩
  exact {
    toEquiv := Equiv.ofBijective f ⟨hi,hs⟩
    map_rel_iff' := fun {x y} => by
      change (Ordinal.typein ((· < ·) : X → X → Prop) x).toZFSet ∈ (Ordinal.typein ((· < ·) : X → X → Prop) y).toZFSet ↔ x < y
      rw [Ordinal.toZFSet_mem_toZFSet_iff,Ordinal.typein_lt_typein] }

theorem CanonicalOrdinalRepresentation :
    OrdinalRepresentation X (ZFSet.range (CountingMap : X → ZFSet.{u})) :=
  ⟨by rw [CountingMapRange]; exact ZFSet.isOrdinal_toZFSet _,⟨CountingSimilarity⟩⟩

theorem OrdinalRepresentationUnique {A B : ZFSet.{u}}
    (hA : OrdinalRepresentation X A) (hB : OrdinalRepresentation X B) : A = B := by
  obtain ⟨e⟩ := hA.2
  obtain ⟨f⟩ := hB.2
  exact SimilarOrdinalsEqual A B hA.1 hB.1 (e.symm.trans f)

theorem CountingMapRestriction (a : X) (x : Set.Iio a) :
    CountingMap x = CountingMap x.val :=
  congrArg Ordinal.toZFSet (Ordinal.typein_apply (Set.principalSegIio a : Set.Iio a ≤i X) x).symm

theorem CountingPredecessorRange (a : X) :
    ZFSet.range (fun x : Set.Iio a => CountingMap x.val) = CountingMap a := by
  have he : (fun x : Set.Iio a => CountingMap x.val) = CountingMap :=
    funext (fun x => (CountingMapRestriction a x).symm)
  rw [he,CountingMapRange]
  rfl

theorem CountingMapRep (a : X) : OrdinalRepresentativeFormula a (CountingMap a) := by
  change OrdinalRepresentation (Set.Iio a) (CountingMap a)
  have h := CanonicalOrdinalRepresentation (X := Set.Iio a)
  rw [CountingMapRange] at h
  exact h

theorem prose_candidate_P088L031 (a : X)
    (_h : ∀ x : Set.Iio a, ∃ A, OrdinalRepresentativeFormula x.val A) :
    (∀ x : Set.Iio a, ∃! A, OrdinalRepresentativeFormula x.val A) ∧
    ∃ F T : ZFSet.{u},
      (∀ B, B ∈ F ↔ ∃ x : Set.Iio a, B = {CountingMap x.val}) ∧
      (∀ A, A ∈ T ↔ ∃ x : Set.Iio a, OrdinalRepresentativeFormula x.val A) ∧
      ZFSet.sUnion F = T := by
  refine ⟨?_,ZFSet.range (fun x : Set.Iio a => ({CountingMap x.val} : ZFSet.{u})),
    ZFSet.range (fun x : Set.Iio a => CountingMap x.val),?_,?_,?_⟩
  · intro x
    exact ⟨CountingMap x.val,CountingMapRep x.val,fun A hA => OrdinalRepresentationUnique hA (CountingMapRep x.val)⟩
  · intro B
    simp only [ZFSet.mem_range,eq_comm]
  · intro A
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,CountingMapRep x.val⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,(OrdinalRepresentationUnique hx (CountingMapRep x.val)).symm⟩
  · ext A
    simp only [ZFSet.mem_sUnion,ZFSet.mem_range]
    constructor
    · rintro ⟨B,⟨x,rfl⟩,hx⟩
      exact ⟨x,(ZFSet.mem_singleton.mp hx).symm⟩
    · rintro ⟨x,hx⟩
      exact ⟨_,⟨x,rfl⟩,ZFSet.mem_singleton.mpr hx.symm⟩
abbrev OrdinalRepresentativesCollectOnSegment := @prose_candidate_P088L031

theorem theorem_P088L034 (a : X) (f : Set.Iio a → ZFSet.{u})
    (hf : ∀ x, OrdinalRepresentativeFormula x.val (f x)) :
    (ZFSet.range f).IsOrdinal ∧ (ZFSet.range f).IsTransitive ∧
    ∃ e : ((· < ·) : Set.Iio a → Set.Iio a → Prop) ≃r Subrel (· ∈ ·) (· ∈ ZFSet.range f),
      ∀ x, (e x).val = f x := by
  have he : f = CountingMap := funext (fun x =>
    (OrdinalRepresentationUnique (hf x) (CountingMapRep x.val)).trans (CountingMapRestriction a x).symm)
  subst f
  have h := (CanonicalOrdinalRepresentation (X := Set.Iio a)).1
  exact ⟨h,h.isTransitive,CountingSimilarity,fun _ => rfl⟩
abbrev CountingPredecessorRangeIsOrdinal := @theorem_P088L034

theorem theorem_P088L035 (a : X) : ∃ A, OrdinalRepresentativeFormula a A :=
  ⟨CountingMap a,CountingMapRep a⟩
abbrev EveryInitialSegmentHasOrdinalRepresentative := @theorem_P088L035

theorem theorem_P088L036 :
    (∀ x : X, OrdinalRepresentativeFormula x (CountingMap x)) ∧
    (ZFSet.range (CountingMap : X → ZFSet.{u})).IsOrdinal ∧
    ∃ e : ((· < ·) : X → X → Prop) ≃r
      Subrel (· ∈ ·) (· ∈ ZFSet.range (CountingMap : X → ZFSet.{u})),
      ∀ x, (e x).val = CountingMap x :=
  ⟨CountingMapRep,CanonicalOrdinalRepresentation.1,CountingSimilarity,fun _ => rfl⟩
abbrev WellOrderHasOrdinalRepresentative := @theorem_P088L036

theorem theorem_P088L024 : ∃! A : ZFSet.{u}, OrdinalRepresentation X A :=
  ⟨ZFSet.range (CountingMap : X → ZFSet.{u}),CanonicalOrdinalRepresentation,
    fun _ h => OrdinalRepresentationUnique h CanonicalOrdinalRepresentation⟩
abbrev Counting := @theorem_P088L024

end Halmos.NaiveSetTheory.Section20
