import Zorich.MathematicalAnalysis1.Chapter02.InternalNumbers
import Zorich.MathematicalAnalysis1.Chapter02.FieldLaws
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set
universe u
variable {S : Type u}

namespace SetPrinciples
variable (U : SetPrinciples S)

abbrev Elements (A : S) := {x : S // U.mem x A}

-- A graph is an object of the same universe as the inputs and outputs.
-- It has exactly the ordered pairs specified here and no extra members.
def OperationGraph (A : S) (op : U.Elements A → U.Elements A → U.Elements A) (B : S) :=
  ∀ t, U.mem t B ↔ ∃ x y : U.Elements A, U.pair (U.pair x.val y.val) (op x y).val = t

def OrderGraph (A : S) (le : U.Elements A → U.Elements A → Prop) (B : S) :=
  ∀ t, U.mem t B ↔ ∃ x y : U.Elements A, le x y ∧ U.pair x.val y.val = t

private def identityCodes (A : S) : U.Coding (U.Elements A) where
  carrier := A
  code := Subtype.val
  injective := Subtype.val_injective
  members v := ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩

theorem operation_graph (A : S) (op : U.Elements A → U.Elements A → U.Elements A) :
    ∃ B, U.OperationGraph A op B := by
  let C := U.identityCodes A
  let triples := (C.product C).product C
  refine ⟨triples.collect {p | op p.1.1 p.1.2 = p.2}, fun t => ?_⟩
  rw [triples.mem_collect]
  constructor
  · rintro ⟨⟨⟨x, y⟩, z⟩, equal, member⟩
    change op x y = z at equal
    subst z
    exact ⟨x, y, member⟩
  rintro ⟨x, y, member⟩
  exact ⟨((x, y), op x y), rfl, member⟩

theorem order_graph (A : S) (le : U.Elements A → U.Elements A → Prop) :
    ∃ B, U.OrderGraph A le B := by
  let C := U.identityCodes A
  refine ⟨(C.product C).collect {p | le p.1 p.2}, fun t => ?_⟩
  rw [Coding.mem_collect]
  exact ⟨fun ⟨p, comparison, member⟩ => ⟨p.1, p.2, comparison, member⟩,
    fun ⟨x, y, comparison, member⟩ => ⟨(x, y), comparison, member⟩⟩

namespace Coding
variable {U} {K : Type*} (C : U.Coding K)

def encode (x : K) : U.Elements C.carrier :=
  ⟨C.code x, (C.members _).mpr ⟨x, rfl⟩⟩

def decode : U.Elements C.carrier ≃ K := (Equiv.ofBijective C.encode (by
  constructor
  · exact fun _ _ same => C.injective (congrArg Subtype.val same)
  intro t
  obtain ⟨x, equal⟩ := (C.members t.val).mp t.property
  exact ⟨x, Subtype.ext equal⟩)).symm

theorem decode_encode (x : K) : C.decode (C.encode x) = x := C.decode.apply_symm_apply _

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- The algebra and comparison live on the members of the internal set.
-- The code preserves addition, multiplication and order. Axiom IV
-- asks for a separator of *any* two inhabited ordered families.
abbrev field : Field (U.Elements C.carrier) := C.decode.field

abbrev order : LinearOrder (U.Elements C.carrier) := by
  classical
  exact C.decode.linearOrder

def OrderedFieldModel :=
  letI := C.field
  letI := C.order
  IsStrictOrderedRing (U.Elements C.carrier) ∧
    (∀ x y, C.encode (x+y) = C.encode x + C.encode y) ∧
    (∀ x y, C.encode (x*y) = C.encode x * C.encode y) ∧
    (∀ x y, C.encode x ≤ C.encode y ↔ x ≤ y) ∧
    ∃ sum product comparison,
      U.OperationGraph C.carrier (· + ·) sum ∧
      U.OperationGraph C.carrier (· * ·) product ∧
      U.OrderGraph C.carrier (· ≤ ·) comparison

def CompleteFieldModel :=
  letI := C.field
  letI := C.order
  C.OrderedFieldModel ∧ ∃ strict : IsStrictOrderedRing (U.Elements C.carrier),
    @definition_2_1_1 _ C.field C.order strict

theorem model : C.OrderedFieldModel := by
  classical
  let e := C.decode
  letI : Field (U.Elements C.carrier) := e.field
  letI : LinearOrder (U.Elements C.carrier) := e.linearOrder
  have add (x y) : e (x + y) = e x + e y := e.apply_symm_apply _
  have mul (x y) : e (x * y) = e x * e y := e.apply_symm_apply _
  have strict : IsStrictOrderedRing (U.Elements C.carrier) :=
    Function.Injective.isStrictOrderedRing e (e.apply_symm_apply _) (e.apply_symm_apply _)
      add mul Iff.rfl Iff.rfl
  have encoded (x) : e (C.encode x) = x := C.decode_encode x
  obtain ⟨sum, graphAdd⟩ := U.operation_graph C.carrier (· + ·)
  obtain ⟨product, graphMul⟩ := U.operation_graph C.carrier (· * ·)
  obtain ⟨comparison, graphLe⟩ := U.order_graph C.carrier (· ≤ ·)
  refine ⟨strict, ?_, ?_, ?_, sum, product, comparison, graphAdd, graphMul, graphLe⟩
  · intro x y
    apply e.injective
    rw [add, encoded, encoded, encoded]
  · intro x y
    apply e.injective
    rw [mul, encoded, encoded, encoded]
  · intro x y
    change e (C.encode x) ≤ e (C.encode y) ↔ _
    rw [encoded, encoded]

theorem complete_model (separation : definition_2_1_1 K) : C.CompleteFieldModel := by
  let e := C.decode
  letI := C.field
  letI := C.order
  have encoded (x) : e (C.encode x) = x := C.decode_encode x
  refine ⟨C.model, C.model.1, ?_⟩
  intro X Y inhabitedX inhabitedY ordered
  have between : ∀ x ∈ e '' X, ∀ y ∈ e '' Y, x ≤ y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ordered x hx y hy
  obtain ⟨c, above, below⟩ := separation _ _ (inhabitedX.image e)
    (inhabitedY.image e) between
  refine ⟨C.encode c, ?_, ?_⟩
  · intro x hx
    change e x ≤ e (C.encode c)
    rw [encoded]
    exact above ⟨x, hx, rfl⟩
  intro y hy
  change e (C.encode c) ≤ e y
  rw [encoded]
  exact below ⟨y, hy, rfl⟩

end Coding

-- Check the pointwise arithmetic on the actual rational sequences
-- before passing to the field of classes.
theorem rational_sequence_laws (s t : CauSeq ℚ abs) :
    U.reals.code (Real.mk (s+t)) = U.reals.code (Real.mk s + Real.mk t) ∧
    U.reals.code (Real.mk (s*t)) = U.reals.code (Real.mk s * Real.mk t) ∧
    (Real.mk s ≤ Real.mk t ↔ s ≤ t) := by
  rw [Real.mk_add, Real.mk_mul]
  exact ⟨rfl, rfl, Real.mk_le⟩

end SetPrinciples

-- PDF 60:14–18, printed p. 39. Supplied model-relative construction.
-- Work uniformly in any universe satisfying the first six principles
-- as expressed in Chapter 1, starting with its own inductive witness.
theorem p060_l14 (U : SetPrinciples S) :
    (∀ x, U.mem x U.naturals.carrier ↔ ∀ I, U.InductiveSet I → U.mem x I) ∧
    (∀ q : ℚ, U.rationals.code q =
      U.pair (U.pair (U.numeral q.num.toNat) (U.numeral (-q.num).toNat)) (U.numeral q.den)) ∧
    U.rationals.OrderedFieldModel ∧
    (∀ s n q, U.mem (U.pair (U.naturals.code n) (U.rationals.code q))
      (U.sequences.code s) ↔ s n = q) ∧
    (∀ s t, U.mem (U.sequences.code s) (U.reals.code (Real.mk t)) ↔ s ≈ t) ∧
    (∀ x, U.mem x U.reals.carrier ↔ ∃ s, U.reals.code (Real.mk s) = x) ∧
    U.reals.CompleteFieldModel := by
  refine ⟨?_, fun _ => rfl, U.rationals.model, U.sequence_entry,
    U.class_member, U.real_carrier, U.reals.complete_model completeness_2_1⟩
  intro x
  change U.mem x (U.separate U.infinity.choose
    (fun v => ∀ I, U.InductiveSet I → U.mem v I)) ↔ _
  rw [U.mem_separate]
  exact ⟨And.right, fun all => ⟨all _ U.infinity_witness, all⟩⟩

abbrev NumberSystemsFromSetPrinciples := @p060_l14

-- In particular, a model of the stated set principles supplies a
-- model of the real axioms in the same universe.
theorem real_model_of_set_model (setModel : ∃ T : Type u, Nonempty (SetPrinciples T)) :
    ∃ (R : Type u) (field : Field R) (order : LinearOrder R),
      letI := field
      letI := order
      ∃ strict : IsStrictOrderedRing R, @definition_2_1_1 R field order strict := by
  obtain ⟨T, ⟨V⟩⟩ := setModel
  obtain ⟨_, _, _, _, _, _, realModel⟩ := p060_l14 V
  exact ⟨V.Elements V.reals.carrier, V.reals.field, V.reals.order, realModel.2⟩

end
end Zorich.MathematicalAnalysis1.Chapter02
