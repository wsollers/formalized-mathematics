import Copson.MetricSpaces.Chapter01.Fields
import Copson.MetricSpaces.Chapter01.Decimals
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj

noncomputable section
open Set
namespace Copson.MetricSpaces.Chapter01

abbrev DecimalForm := ℤ × {digits : Decimal // canonical digits}

def p016_l22 : DecimalForm ≃ ℝ where
  toFun representation := (representation.1 : ℝ) + Real.ofDigits representation.2.val
  invFun x := (⌊x⌋, ⟨Real.digits (Int.fract x) 10,
    (p020_l02 ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).1⟩)
  left_inv := by
    rintro ⟨whole, digits, normal⟩
    have inside := canonicalValue normal
    apply Prod.ext
    · change ⌊(whole : ℝ) + Real.ofDigits digits⌋ = whole
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr inside, add_zero]
    · apply Subtype.ext
      change Real.digits (Int.fract ((whole : ℝ) + Real.ofDigits digits)) 10 = digits
      rw [Int.fract_intCast_add, Int.fract, Int.floor_eq_zero_iff.mpr inside,
        Int.cast_zero, sub_zero]
      exact p020_l04 (p020_l02 inside).1 normal (p020_l02 inside).2
  right_inv := by
    intro x
    have inside : Int.fract x ∈ Ico 0 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    change (⌊x⌋ : ℝ) + Real.ofDigits (Real.digits (Int.fract x) 10) = x
    rw [(p020_l02 inside).2, Int.floor_add_fract]
abbrev DecimalModel := p016_l22

-- Use the lower half of a proper cut, without its endpoint.
abbrev RationalSection := {s : Set ℚ // s.Nonempty ∧ BddAbove s ∧
  (∀ q ∈ s, ∀ p : ℚ, p < q → p ∈ s) ∧ ∀ p ∈ s, ∃ q ∈ s, p < q}

private def belowReal (x : ℝ) : RationalSection := by
  refine ⟨{p | (p : ℝ) < x}, ?_⟩
  obtain ⟨lo, smaller⟩ := exists_rat_lt x
  obtain ⟨hi, larger⟩ := exists_rat_gt x
  refine ⟨⟨lo, smaller⟩, ⟨hi, ?_⟩, ?_, ?_⟩
  · intro p member
    exact Rat.cast_le.mp (le_trans (le_of_lt (show (p : ℝ) < x from member)) larger.le)
  · intro q member p earlier
    exact (Rat.cast_lt.mpr earlier).trans (show (q : ℝ) < x from member)
  · intro p member
    obtain ⟨q, after, before⟩ := exists_rat_btwn (show (p : ℝ) < x from member)
    exact ⟨q, before, Rat.cast_lt.mp after⟩

private def sectionValue (cut : RationalSection) := sSup ((fun q : ℚ => (q : ℝ)) '' cut.val)

private lemma threshold (cut : RationalSection) (p : ℚ) :
    (p : ℝ) < sectionValue cut ↔ p ∈ cut.val := by
  obtain ⟨bound, dominates⟩ := cut.property.2.1
  have bounded : BddAbove ((fun q : ℚ => (q : ℝ)) '' cut.val) := by
    refine ⟨(bound : ℝ), ?_⟩
    rintro _ ⟨q, member, rfl⟩
    exact Rat.cast_le.mpr (dominates member)
  rw [sectionValue, lt_csSup_iff bounded (cut.property.1.image _)]
  constructor
  · rintro ⟨_, ⟨q, member, rfl⟩, earlier⟩
    exact cut.property.2.2.1 q member p (Rat.cast_lt.mp earlier)
  · intro member
    obtain ⟨q, belongs, larger⟩ := cut.property.2.2.2 p member
    exact ⟨_, ⟨q, belongs, rfl⟩, Rat.cast_lt.mpr larger⟩

def p016_l25 : RationalSection ≃ ℝ where
  toFun := sectionValue
  invFun := belowReal
  left_inv cut := Subtype.ext (Set.ext fun p => threshold cut p)
  right_inv x := by
    rcases lt_trichotomy (sectionValue (belowReal x)) x with smaller | equal | larger
    · obtain ⟨p, above, below⟩ := exists_rat_btwn smaller
      exact False.elim (above.not_ge ((threshold (belowReal x) p).mpr below).le)
    · exact equal
    · obtain ⟨p, above, below⟩ := exists_rat_btwn larger
      have smaller : (p : ℝ) < x := (threshold (belowReal x) p).mp below
      exact False.elim (above.not_ge smaller.le)
abbrev RationalCutModel := p016_l25

abbrev p016_l26 := Real.ringEquivCauchy.symm
abbrev RationalCauchyModel := p016_l26

-- Pull back the operations, order and completeness along the value map.
theorem p016_l28 {Model : Type*} (value : Model ≃ ℝ) :
    ∃ (operations : Field Model) (order : LinearOrder Model),
      letI := operations
      letI := order
      IsStrictOrderedRing Model ∧
      Archimedean Model ∧ SupremumProperty Model ∧
      (∀ x y, value (x + y) = value x + value y ∧ value (x * y) = value x * value y ∧
        (x ≤ y ↔ value x ≤ value y)) := by
  classical
  letI : Field Model := value.field
  letI : LinearOrder Model := value.linearOrder
  let ring : Model ≃+* ℝ := value.ringEquiv
  have ordered : IsStrictOrderedRing Model :=
    Function.Injective.isStrictOrderedRing ring (map_zero ring) (map_one ring)
      (map_add ring) (map_mul ring) (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
  letI := ordered
  refine ⟨value.field, value.linearOrder, ordered, ?_, ?_, fun x y =>
    ⟨map_add ring x y, map_mul ring x y, Iff.rfl⟩⟩
  · apply archimedean_iff_nat_lt.mpr
    intro x
    obtain ⟨n, larger⟩ := exists_nat_gt (ring x)
    refine ⟨n, ?_⟩
    change ring x < ring (n : Model)
    rwa [map_natCast]
  · intro members inhabited bounded
    obtain ⟨bound, upper⟩ := bounded
    have imageBound : BddAbove (value '' members) := by
      refine ⟨value bound, ?_⟩
      rintro _ ⟨x, member, rfl⟩
      exact upper member
    obtain ⟨supremum, least⟩ := p018_l26 _ (inhabited.image value) imageBound
    refine ⟨value.symm supremum, ?_, ?_⟩
    · intro x member
      change value x ≤ value (value.symm supremum)
      rw [value.apply_symm_apply]
      exact least.1 ⟨x, member, rfl⟩
    · intro candidate dominates
      change value (value.symm supremum) ≤ value candidate
      rw [value.apply_symm_apply]
      apply least.2
      rintro _ ⟨x, member, rfl⟩
      exact dominates member
abbrev TransportRealSystem := @p016_l28

end Copson.MetricSpaces.Chapter01
