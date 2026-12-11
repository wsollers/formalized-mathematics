import Halmos.NaiveSetTheory.Section19.Ordinals
import Mathlib.SetTheory.Ordinal.Veblen

/-! The first infinite ordinal blocks and the source's arithmetic previews. -/
namespace Halmos.NaiveSetTheory.Section19
universe u v
open scoped Ordinal

theorem OmegaIterateOrdinalBridge (n : ℕ) :
    (OmegaIterate n : ZFSet.{u}) = Ordinal.toZFSet (ω + n) := by
  induction n with
  | zero => simpa [OmegaIterate] using OmegaOrdinalBridge.symm
  | succ n ih =>
    change Section11.Successor (OmegaIterate n) = _
    rw [ih,Nat.cast_add,Nat.cast_one,← add_assoc,Ordinal.toZFSet_add_one]

theorem OmegaIterateMembers (n : ℕ) (x : ZFSet.{u}) :
    x ∈ OmegaIterate n ↔ x ∈ ZFSet.omega ∨ ∃ m < n, OmegaIterate m = x := by
  induction n with
  | zero => simp [OmegaIterate]
  | succ n ih =>
    change x ∈ insert (OmegaIterate n) (OmegaIterate n) ↔ _
    rw [ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (h | h | ⟨m,hm,hx⟩)
      · exact Or.inr ⟨n,Nat.lt_succ_self n,h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨m,Nat.lt_succ_of_lt hm,hx⟩
    · rintro (h | ⟨m,hm,hx⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
        · exact Or.inr (Or.inr ⟨m,hm,hx⟩)
        · exact Or.inl hx.symm

theorem exercise_P084L016 :
    OrdinalNumber (OmegaTwice : ZFSet.{u}) ∧
    (∀ m n : ℕ, (OmegaIterate m : ZFSet.{u}) ∈ OmegaIterate n ↔ m < n) ∧
    (∀ m n : ℕ, (Section11.FiniteNumeralNotation m : ZFSet.{u}) ∈ OmegaIterate n) := by
  refine ⟨?_,?_,?_⟩
  · apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨?_,?_⟩
    · intro x hx y hy
      rcases ZFSet.mem_union.mp hx with hx | hx
      · exact ZFSet.mem_union.mpr (Or.inl (OmegaIsOrdinal.mem_trans hy hx))
      · obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
        rcases (OmegaIterateMembers n y).mp hy with hy | ⟨m,_,hm⟩
        · exact ZFSet.mem_union.mpr (Or.inl hy)
        · exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨m,hm⟩))
    · intro x hx
      rcases ZFSet.mem_union.mp hx with hx | hx
      · exact OmegaIsOrdinal.mem hx
      · obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
        rw [OmegaIterateOrdinalBridge]
        exact ZFSet.isOrdinal_toZFSet _
  · intro m n
    rw [OmegaIterateOrdinalBridge,OmegaIterateOrdinalBridge,Ordinal.toZFSet_mem_toZFSet_iff,
      add_lt_add_iff_left]
    exact Nat.cast_lt
  · intro m n
    exact (OmegaIterateMembers n _).mpr (Or.inl ((Section11.OmegaMembershipBridge _).mpr ⟨m,rfl⟩))
abbrev OmegaTwiceIsOrdinal := @exercise_P084L016

theorem theorem_P084L021 {X : Type v} (P Q : PartialOrder X)
    (h : ∀ x : X, {y | @LT.lt X P.toLT y x} = {y | @LT.lt X Q.toLT y x}) : P = Q :=
  PartialOrder.ext_lt (fun x y => Set.ext_iff.mp (h y) x)
abbrev OrderDeterminedByStrictSegments := @theorem_P084L021

theorem theorem_P084L024 {X : Type v} (P Q : PartialOrder X)
    (h : ∀ x : X, {y | @LE.le X P.toLE y x} = {y | @LE.le X Q.toLE y x}) : P = Q :=
  PartialOrder.ext (fun x y => Set.ext_iff.mp (h y) x)
abbrev OrderDeterminedByWeakSegments := @theorem_P084L024

theorem OrdinalPresentationMembership (A : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (h : OrdinalPresentation A r) {x y : ZFSet.{u}} (hx : x ∈ A) (hy : y ∈ A) :
    r x y ↔ x ∈ y := by
  constructor
  · intro hr
    rw [← h.2 y hy]
    exact ZFSet.mem_sep.mpr ⟨hx,hr⟩
  · intro hr
    rw [← h.2 y hy,ZFSet.mem_sep] at hr
    exact hr.2

theorem theorem_P084L027 (A : ZFSet.{u}) (r s : ZFSet.{u} → ZFSet.{u} → Prop)
    (hr : OrdinalPresentation A r) (hs : OrdinalPresentation A s) :
    (fun x y : {x : ZFSet.{u} // x ∈ A} => r x.val y.val) =
      (fun x y : {x : ZFSet.{u} // x ∈ A} => s x.val y.val) := by
  funext x y
  exact propext ((OrdinalPresentationMembership A r hr x.property y.property).trans
    (OrdinalPresentationMembership A s hs x.property y.property).symm)
abbrev OrdinalOrderUnique := @theorem_P084L027

theorem prose_candidate_P084L031 (A : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (h : OrdinalPresentation A r) {x y : ZFSet.{u}} (hx : x ∈ A) (hy : y ∈ A) :
    (r x y ↔ x ∈ y) ∧ (Relation.ReflGen r x y ↔ x ∈ y ∨ x = y) := by
  have he := OrdinalPresentationMembership A r h hx hy
  exact ⟨he, by simp only [Relation.reflGen_iff,he,eq_comm,or_comm]⟩
abbrev OrdinalStrictOrderIsMembership := @prose_candidate_P084L031

theorem theorem_P084L033 (A : ZFSet.{u}) :
    OrdinalNumber A ↔ OrdinalPresentation A (· ∈ ·) := by
  constructor
  · intro h
    exact ⟨h.isWellOrder,fun x hx => MembershipSegment A x (h.subset_of_mem hx)⟩
  · intro h
    exact (OrdinalNumberBridge A).mpr ⟨_,h⟩
abbrev IntrinsicOrdinalCriterion := @theorem_P084L033

noncomputable abbrev notation_P084L036 (n k : ℕ) : Ordinal.{u} × Ordinal.{u} × Ordinal.{u} :=
  (ω * n, ω * n + k, ω ^ (2 : Ordinal))
noncomputable abbrev SmallOrdinalArithmeticPreview := @notation_P084L036

theorem prose_candidate_P084L040 :
    (⨆ n : ℕ, (ω : Ordinal.{u}) * n) = ω ^ (2 : Ordinal) := by
  rw [Ordinal.iSup_mul_natCast]
  rw [show (2 : Ordinal) = (2 : ℕ) from rfl,Ordinal.opow_natCast,pow_two]
abbrev OmegaSquarePreviewExists := @prose_candidate_P084L040

noncomputable abbrev OmegaExponentTower (n : ℕ) : Ordinal.{u} := (fun a : Ordinal.{u} => ω ^ a)^[n] 1

noncomputable abbrev definition_P085L012 : Ordinal.{u} := Ordinal.epsilon 0
noncomputable abbrev EpsilonZeroPreview := @definition_P085L012

theorem EpsilonZeroPreviewBridge :
    OmegaExponentTower 0 = (1 : Ordinal.{u}) ∧
    (∀ n, OmegaExponentTower (n+1) = (ω : Ordinal.{u}) ^ OmegaExponentTower n) ∧
    (⨆ n, OmegaExponentTower n) = (EpsilonZeroPreview : Ordinal.{u}) := by
  refine ⟨rfl,fun n => Function.iterate_succ_apply' _ _ _,?_⟩
  change (⨆ n, (fun a : Ordinal.{u} => ω ^ a)^[n] 1) = Ordinal.epsilon 0
  rw [Ordinal.iSup_iterate_eq_nfp,Ordinal.epsilon_zero_eq_nfp]
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  apply le_antisymm
  · apply Ordinal.nfp_le_fp hn.monotone
    · simpa only [Function.iterate_one,Ordinal.opow_zero] using
        Ordinal.iterate_le_nfp (fun a : Ordinal.{u} => ω ^ a) 0 1
    · exact (Ordinal.nfp_fp hn 0).le
  · exact Ordinal.nfp_monotone hn.monotone (zero_le : (0 : Ordinal) ≤ 1)

noncomputable abbrev notation_P085L009 (n k : ℕ) :
    Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} :=
  (ω ^ (2 : Ordinal) + k, ω ^ (2 : Ordinal) + ω * n, ω ^ (2 : Ordinal) * n,
    ω ^ (n : Ordinal), ω ^ (ω : Ordinal), OmegaExponentTower n, EpsilonZeroPreview)
noncomputable abbrev HigherOrdinalArithmeticPreview := @notation_P085L009

noncomputable abbrev notation_P085L013 (n : ℕ) :
    Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} :=
  (EpsilonZeroPreview + n, EpsilonZeroPreview + ω, EpsilonZeroPreview * 2,
    EpsilonZeroPreview * ω, EpsilonZeroPreview * (ω ^ (ω : Ordinal)), EpsilonZeroPreview ^ EpsilonZeroPreview)
noncomputable abbrev BeyondEpsilonZeroPreview := @notation_P085L013

end Halmos.NaiveSetTheory.Section19
