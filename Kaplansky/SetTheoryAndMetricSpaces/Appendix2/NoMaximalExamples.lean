import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Atoms
import Mathlib.Order.LatticeIntervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2

/-- The additive rationals have no maximal proper subgroup. -/
theorem groupWithoutMaximalSubgroup : ∀ H : AddSubgroup ℚ, ¬ IsCoatom H := by
  intro H hH
  let Q := ℚ ⧸ H
  letI : Nontrivial Q := QuotientAddGroup.nontrivial_iff.mpr hH.1
  letI : BoundedOrder {K : AddSubgroup ℚ // H ≤ K} := Set.Ici.boundedOrder
  letI : IsSimpleOrder (AddSubgroup Q) :=
    (QuotientAddGroup.comapMk'OrderIso H).isSimpleOrder_iff.mpr
      (Set.isSimpleOrder_Ici_iff_isCoatom.mpr hH)
  letI : IsSimpleAddGroup Q := ⟨fun K _ => IsSimpleOrder.eq_bot_or_eq_top K⟩
  have hp : (Nat.card Q).Prime := IsSimpleAddGroup.prime_card
  obtain ⟨x,hx⟩ := exists_ne (0 : Q)
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcard : (Nat.card Q : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (Nat.card Q) • ((q / Nat.card Q : ℚ) : Q) = (q : Q) := by
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    rw [nsmul_eq_mul,mul_div_cancel₀ _ hcard]
  have hz : (Nat.card Q) • ((q / Nat.card Q : ℚ) : Q) = 0 := card_nsmul_eq_zero'
  exact hx (he.symm.trans hz)
abbrev GroupWithoutMaximalSubgroup := groupWithoutMaximalSubgroup

/-- Zero multiplication on the rationals gives a nonunital ring with no maximal ideal. -/
theorem nonunitalRingWithoutMaximalIdeal :
    ∃ r : NonUnitalCommRing ℚ, letI := r
      (∀ x y : ℚ, r.mul x y = 0) ∧ ∀ I : TwoSidedIdeal ℚ, ¬ IsCoatom I := by
  let r : NonUnitalCommRing ℚ :=
    { (inferInstance : AddCommGroup ℚ) with
      mul := fun _ _ => 0
      mul_assoc := by intros; rfl
      mul_comm := by intros; rfl
      zero_mul := by intros; rfl
      mul_zero := by intros; rfl
      left_distrib := by intros; exact (zero_add 0).symm
      right_distrib := by intros; exact (zero_add 0).symm }
  refine ⟨r, ?_⟩
  letI := r
  refine ⟨fun _ _ => rfl, ?_⟩
  let e : TwoSidedIdeal ℚ ≃o AddSubgroup ℚ :=
    { toFun := fun I =>
        { carrier := I
          zero_mem' := I.zero_mem
          add_mem' := I.add_mem
          neg_mem' := I.neg_mem }
      invFun := fun H => TwoSidedIdeal.mk' H H.zero_mem H.add_mem H.neg_mem
        (fun _ => H.zero_mem) (fun _ => H.zero_mem)
      left_inv := by intro I; ext x; simp
      right_inv := by intro H; ext x; simp
      map_rel_iff' := by intros; rfl }
  intro I hI
  exact groupWithoutMaximalSubgroup (e I) ((e.isCoatom_iff I).mpr hI)
abbrev NonunitalRingWithoutMaximalIdeal := nonunitalRingWithoutMaximalIdeal
end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
