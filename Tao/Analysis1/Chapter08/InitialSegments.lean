import Tao.Analysis1.Chapter08.Maximality

/-! Exercise 8.5.19. Keep the relation on the ambient type, false outside its domain.
End extension means that every old point retains its entire lower column. -/
namespace Tao.Analysis1.Chapter08
open Set
universe u
variable {X : Type u}

structure Piece (X : Type u) where
  dom : Set X
  rel : X → X → Prop
  ends : ∀ {x y}, rel x y → x ∈ dom ∧ y ∈ dom
  refl : ∀ {x}, x ∈ dom → rel x x
  anti : ∀ {x y}, rel x y → rel y x → x = y
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  total : ∀ {x y}, x ∈ dom → y ∈ dom → rel x y ∨ rel y x
  least : ∀ S ⊆ dom, S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, rel x y

-- 226:32-34 The space of subsets equipped with their own well-orders.
abbrev exercise_8_5_19_space := Piece
abbrev WellOrderedPieces := exercise_8_5_19_space

-- 226:34-36 A proper initial segment cuts just before a point and inherits comparisons.
def exercise_8_5_19_initial (P Q : Piece X) :=
  ∃ a ∈ Q.dom, P.dom = {x | Q.rel x a ∧ x ≠ a} ∧
    ∀ x ∈ P.dom, ∀ y ∈ P.dom, P.rel x y ↔ Q.rel x y
abbrev ProperInitial := @exercise_8_5_19_initial

theorem piece_ext {P Q : Piece X} (d : P.dom = Q.dom) (r : P.rel = Q.rel) : P = Q := by
  cases P; cases Q; cases d; cases r; rfl

instance : PartialOrder (Piece X) where
  le P Q := P.dom ⊆ Q.dom ∧ ∀ y ∈ P.dom, ∀ x, P.rel x y ↔ Q.rel x y
  le_refl P := ⟨Subset.rfl,fun _ _ _ => Iff.rfl⟩
  le_trans P Q R h k := ⟨h.1.trans k.1,fun y hy x => (h.2 y hy x).trans (k.2 y (h.1 hy) x)⟩
  le_antisymm P Q h k := by
    refine piece_ext (Subset.antisymm h.1 k.1) (funext fun x => funext fun y => propext ?_)
    exact ⟨fun p => (h.2 y (P.ends p).2 x).mp p,fun q => (k.2 y (Q.ends q).2 x).mp q⟩

-- 226:36-38 The end-extension order is exactly equality or a cut at the first new point.
theorem exercise_8_5_19_cut (P Q : Piece X) : P ≤ Q ↔ P = Q ∨ ProperInitial P Q := by
  constructor
  · intro h
    by_cases sub : Q.dom ⊆ P.dom
    · exact .inl (le_antisymm h ⟨sub,fun y hy x => (h.2 y (sub hy) x).symm⟩)
    obtain ⟨b,hb,nb⟩ := Set.not_subset.mp sub
    obtain ⟨a,ha,m⟩ := Q.least (Q.dom \ P.dom) sdiff_subset ⟨b,hb,nb⟩
    refine .inr ⟨a,ha.1,Set.ext fun x => ?_,fun x _ y hy => h.2 y hy x⟩
    constructor
    · intro hx
      refine ⟨(Q.total (h.1 hx) ha.1).resolve_right ?_,fun e => ha.2 (e ▸ hx)⟩
      exact fun k => ha.2 (P.ends ((h.2 x hx a).mpr k)).1
    · intro hx
      by_contra n
      exact hx.2 (Q.anti hx.1 (m x ⟨(Q.ends hx.1).1,n⟩))
  · rintro (rfl|⟨a,ha,d,k⟩)
    · exact le_rfl
    have cut (x) : x ∈ P.dom ↔ Q.rel x a ∧ x ≠ a := by rw [d]; rfl
    refine ⟨fun x hx => (Q.ends ((cut x).mp hx).1).1,fun y hy x => ?_⟩
    refine ⟨fun p => (k x (P.ends p).1 y hy).mp p,fun q => ?_⟩
    have ya := (cut y).mp hy
    have xa : x ∈ P.dom := (cut x).mpr ⟨Q.trans q ya.1,fun e =>
      ya.2 (Q.anti ya.1 (e ▸ q))⟩
    exact (k x xa y hy).mpr q
abbrev EndExtensionCriterion := @exercise_8_5_19_cut

-- 226:35-38 An actual cut omits its boundary; adjoining equality gives a partial order.
theorem exercise_8_5_19_partial (X : Type u) :
    PosetLaws (Piece X) (fun P Q => P = Q ∨ ProperInitial P Q) ∧
    ∀ P Q : Piece X, ProperInitial P Q → P.dom ⊂ Q.dom := by
  constructor
  · simp_rw [← EndExtensionCriterion]
    infer_instance
  · intro P Q h
    refine ⟨((EndExtensionCriterion P Q).mpr (.inr h)).1,?_⟩
    obtain ⟨a,ha,d,_⟩ := h
    rw [d]
    exact fun sub => (sub ha).2 rfl
abbrev InitialSegmentPartialOrder := exercise_8_5_19_partial

def emptyPiece (X : Type u) : Piece X where
  dom := ∅
  rel := fun _ _ => False
  ends h := h.elim
  refl h := h.elim
  anti h := h.elim
  trans h := h.elim
  total h := h.elim
  least _ sub n := by obtain ⟨x,hx⟩ := n; exact (sub hx).elim

theorem emptyPiece_le (P : Piece X) : emptyPiece X ≤ P :=
  ⟨empty_subset _,fun _ h => h.elim⟩

-- 226:38-39 The empty order is the only minimal piece.
theorem exercise_8_5_19_min (P : Piece X) : IsMin P ↔ P = emptyPiece X :=
  ⟨fun h => le_antisymm (h (emptyPiece_le P)) (emptyPiece_le P),
    fun e => by subst P; exact fun Q _ => emptyPiece_le Q⟩
abbrev EmptyInitialOrder := @exercise_8_5_19_min

def appendPiece (P : Piece X) (a : X) (n : a ∉ P.dom) : Piece X where
  dom := insert a P.dom
  rel x y := P.rel x y ∨ x ∈ insert a P.dom ∧ y = a
  ends := by
    rintro x y (r|⟨hx,rfl⟩)
    · exact ⟨mem_insert_of_mem _ (P.ends r).1,mem_insert_of_mem _ (P.ends r).2⟩
    · exact ⟨hx,mem_insert _ _⟩
  refl := by
    rintro x h
    exact (mem_insert_iff.mp h).elim (fun e => .inr ⟨h,e⟩) fun k => .inl (P.refl k)
  anti := by
    rintro x y (r|⟨_,rfl⟩) (t|⟨_,e⟩)
    · exact P.anti r t
    · exact (n (e ▸ (P.ends r).1)).elim
    · exact (n (P.ends t).1).elim
    · exact e
  trans := by
    rintro x y z (r|⟨hx,rfl⟩) (t|⟨_,e⟩)
    · exact .inl (P.trans r t)
    · exact .inr ⟨mem_insert_of_mem _ (P.ends r).1,e⟩
    · exact (n (P.ends t).1).elim
    · exact .inr ⟨hx,e⟩
  total := by
    intro x y hx hy
    rcases mem_insert_iff.mp hx with e|u
    · exact .inr (.inr ⟨hy,e⟩)
    rcases mem_insert_iff.mp hy with e|v
    · exact .inl (.inr ⟨hx,e⟩)
    exact (P.total u v).imp Or.inl Or.inl
  least := by
    intro S sub ne
    by_cases h : (S ∩ P.dom).Nonempty
    · obtain ⟨x,hx,m⟩ := P.least _ inter_subset_right h
      refine ⟨x,hx.1,fun y hy => ?_⟩
      exact (mem_insert_iff.mp (sub hy)).elim (fun e => .inr ⟨sub hx.1,e⟩)
        fun k => .inl (m y ⟨hy,k⟩)
    · obtain ⟨x,hx⟩ := ne
      exact ⟨x,hx,fun y hy => .inr ⟨sub hx,(mem_insert_iff.mp (sub hy)).resolve_right
        fun k => h ⟨y,hy,k⟩⟩⟩

-- 226:39-40 A missing point can be appended; full orders cannot be extended.
theorem exercise_8_5_19_max (P : Piece X) : IsMax P ↔ P.dom = univ := by
  constructor
  · intro m
    apply eq_univ_of_forall
    intro a
    by_contra n
    have le : P ≤ appendPiece P a n := by
      refine ⟨subset_insert _ _,fun y hy x => ⟨Or.inl,?_⟩⟩
      exact fun h => h.resolve_right fun k => n (k.2 ▸ hy)
    exact n ((m le).1 (mem_insert _ _))
  · intro e Q le
    have sub : Q.dom ⊆ P.dom := by rw [e]; exact subset_univ _
    exact ⟨sub,fun y hy x => (le.2 y (sub hy) x).symm⟩
abbrev FullPiecesMaximal := @exercise_8_5_19_max

theorem pieceBound (c : Set (Piece X)) (h : TotalSubset c) : BddAbove c := by
  let D := {x | ∃ P ∈ c, x ∈ P.dom}
  let R := fun x y => ∃ P ∈ c, P.rel x y
  have col {P : Piece X} (hp : P ∈ c) {y} (hy : y ∈ P.dom) (x) :
      P.rel x y ↔ R x y := by
    refine ⟨fun k => ⟨P,hp,k⟩,?_⟩
    rintro ⟨Q,hq,r⟩
    exact (h.total hp hq).elim (fun e => (e.2 y hy x).mpr r)
      fun e => (e.2 y (Q.ends r).2 x).mp r
  have total {x y} (hx : x ∈ D) (hy : y ∈ D) : R x y ∨ R y x := by
    obtain ⟨P,hp,p⟩ := hx
    obtain ⟨Q,hq,q⟩ := hy
    rcases h.total hp hq with e|e
    · exact (Q.total (e.1 p) q).imp (fun r => ⟨Q,hq,r⟩) (fun r => ⟨Q,hq,r⟩)
    · exact (P.total p (e.1 q)).imp (fun r => ⟨P,hp,r⟩) (fun r => ⟨P,hp,r⟩)
  have tr {x y z} (r : R x y) (t : R y z) : R x z := by
    obtain ⟨P,hp,u⟩ := t
    exact ⟨P,hp,P.trans ((col hp (P.ends u).1 x).mpr r) u⟩
  have l (S : Set X) (sub : S ⊆ D) (ne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, R x y := by
    obtain ⟨a,ha⟩ := ne
    obtain ⟨P,hp,p⟩ := sub ha
    obtain ⟨x,hx,m⟩ := P.least (S ∩ P.dom) inter_subset_right ⟨a,ha,p⟩
    refine ⟨x,hx.1,fun y hy => ?_⟩
    rcases total (sub hx.1) (sub hy) with r|r
    · exact r
    · exact ⟨P,hp,m y ⟨hy,(P.ends ((col hp hx.2 y).mpr r)).1⟩⟩
  let U : Piece X :=
    { dom := D
      rel := R
      ends := by
        rintro x y ⟨P,hp,r⟩
        exact ⟨⟨P,hp,(P.ends r).1⟩,⟨P,hp,(P.ends r).2⟩⟩
      refl := by rintro x ⟨P,hp,p⟩; exact ⟨P,hp,P.refl p⟩
      anti := by
        rintro x y ⟨P,hp,r⟩ t
        exact P.anti r ((col hp (P.ends r).1 y).mpr t)
      trans := tr
      total := total
      least := l }
  exact ⟨U,fun P hp => ⟨fun x hx => ⟨P,hp,hx⟩,fun _ hy => col hp hy⟩⟩

-- 226:40-41 The well-ordering principle asks for a full piece on every type.
def exercise_8_5_19_property : Prop := ∀ X : Type u, ∃ P : Piece X, P.dom = univ
abbrev WellOrderingPrinciple := exercise_8_5_19_property.{u}

-- 226:40-41 Union of a chain of pieces gives an upper bound, so Zorn yields a full order.
theorem exercise_8_5_19_forward (z : ZornPrinciple.{u}) : WellOrderingPrinciple.{u} := by
  intro X
  letI : Nonempty (Piece X) := ⟨emptyPiece X⟩
  obtain ⟨P,hp⟩ := z (Piece X) pieceBound
  exact ⟨P,(FullPiecesMaximal P).mp hp⟩
abbrev ZornGivesWellOrder := exercise_8_5_19_forward.{u}

-- 226:42-45 Order the union; each factor then has a unique least point.
theorem exercise_8_5_19_hint (w : WellOrderingPrinciple.{u}) {I : Type u}
    (A : I → Set X) (h : ∀ i, (A i).Nonempty) :
    ∃ P : Piece ↥(⋃ i, A i), P.dom = univ ∧
      ∀ i, ∃! x : ↥(⋃ i, A i), x.val ∈ A i ∧ ∀ y : ↥(⋃ i, A i), y.val ∈ A i → P.rel x y := by
  obtain ⟨P,d⟩ := w ↥(⋃ i, A i)
  refine ⟨P,d,fun i => ?_⟩
  let S := {x : ↥(⋃ i, A i) | x.val ∈ A i}
  obtain ⟨a,ha⟩ := h i
  obtain ⟨x,hx,m⟩ := P.least S (by rw [d]; exact subset_univ _)
    ⟨⟨a,mem_iUnion.mpr ⟨i,ha⟩⟩,ha⟩
  exact ⟨x,⟨hx,m⟩,fun y hy => P.anti (hy.2 x hx) (m y hy.1)⟩
abbrev UniqueFactorMinima := @exercise_8_5_19_hint

-- 226:41-45 Take precisely those unique minima as the choice tuple.
theorem exercise_8_5_19_converse (w : WellOrderingPrinciple.{u}) : Selection.{u} := by
  intro I T A h
  obtain ⟨_,_,m⟩ := UniqueFactorMinima w A h
  exact ⟨fun i => (m i).exists.choose.val,fun i => (m i).exists.choose_spec.1⟩
abbrev WellOrderGivesChoice := exercise_8_5_19_converse.{u}

-- 226:45-46 Well ordering, choice and Zorn are equivalent.
theorem exercise_8_5_19_iff : (WellOrderingPrinciple.{u} ↔ Selection.{u}) ∧
    (Selection.{u} ↔ ZornPrinciple.{u}) :=
  ⟨⟨WellOrderGivesChoice,fun h => ZornGivesWellOrder (SelectionGivesZorn h)⟩,ZornIffSelection.symm⟩
abbrev WellOrderingEquivalences := exercise_8_5_19_iff.{u}

end Tao.Analysis1.Chapter08
