import Kaplansky.SetTheoryAndMetricSpaces.Appendix2.UlmProduct
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2

open scoped Ordinal

namespace UlmExample

/-- The elements of the product killed by some common power of two. -/
abbrev primaryProduct := AddCommGroup.primaryComponent (∀ n : ℕ, ZMod (2^(n+1))) 2

/-- The direct sum inside the primary product. Each element has a finite support bound. -/
def finiteSum : AddSubgroup primaryProduct :=
  { carrier := {x | ∃ k : ℕ, ∀ i : ℕ, k ≤ i → x.val i = 0}
    zero_mem' := ⟨0, fun _ _ => rfl⟩
    add_mem' := by
      rintro x y ⟨m, xTail⟩ ⟨n, yTail⟩
      refine ⟨max m n, fun i past => ?_⟩
      change x.val i + y.val i = 0
      rw [xTail i ((le_max_left m n).trans past), yTail i ((le_max_right m n).trans past),
        add_zero]
    neg_mem' := by
      rintro x ⟨m, xTail⟩
      refine ⟨m, fun i past => ?_⟩
      change -(x.val i) = 0
      rw [xTail i past, neg_zero] }

theorem finiteSupport (x : finiteSum) : ∃ k : ℕ, ∀ i : ℕ, k ≤ i → x.val.val i = 0 := x.property

/-- Encode a finite prefix by its length and the natural representatives of its entries. -/
theorem sumCountable : Countable finiteSum := by
  let bound (x : finiteSum) := (finiteSupport x).choose
  let encode : finiteSum → (Σ n : ℕ, Fin n → ℕ) :=
    fun x => ⟨bound x, fun i => (x.val.val i.val).val⟩
  let decode (data : Σ n : ℕ, Fin n → ℕ) (i : ℕ) : ZMod (2^(i+1)) :=
    if inside : i < data.1 then (data.2 ⟨i, inside⟩ : ZMod (2^(i+1))) else 0
  have recover (x : finiteSum) : decode (encode x) = x.val.val := by
    funext i
    dsimp only [decode, encode]
    split
    · exact ZMod.natCast_zmod_val _
    · rename_i outside
      exact ((finiteSupport x).choose_spec i (le_of_not_gt outside)).symm
  have injective : Function.Injective encode := by
    intro x y sameCode
    apply Subtype.ext
    apply Subtype.ext
    exact (recover x).symm.trans ((congrArg decode sameCode).trans (recover y))
  exact injective.countable

theorem sumPrimary : primaryGroup 2 finiteSum := by
  intro x
  obtain ⟨k, killed⟩ := (Multiplicative.toAdd x).val.property
  refine ⟨k, ?_⟩
  apply Multiplicative.toAdd.injective
  exact Subtype.ext (Subtype.ext killed)

/-- Keep the first k coordinates, sending all later coordinates to zero. -/
def truncateToSum (k : ℕ) : primaryProduct →+ finiteSum := by
  let finitePrefix (x : primaryProduct) : finiteSum := by
    refine ⟨⟨fun i => if i < k then x.val i else 0, ?_⟩, ?_⟩
    · obtain ⟨m, killed⟩ := x.property
      refine ⟨m, ?_⟩
      funext i
      change (2^m : ℕ) • (if i < k then x.val i else 0) = 0
      split
      · exact congrFun killed i
      · exact smul_zero _
    · refine ⟨k, fun i past => ?_⟩
      change (if i < k then x.val i else 0) = 0
      exact if_neg (not_lt.mpr past)
  exact
    { toFun := finitePrefix
      map_zero' := by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        change (if i < k then (0 : ZMod (2^(i+1))) else 0) = 0
        simp
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        funext i
        change (if i < k then x.val i + y.val i else 0) =
          (if i < k then x.val i else 0) + (if i < k then y.val i else 0)
        by_cases inside : i < k <;> simp [inside] }

theorem truncateAt (k : ℕ) (x : primaryProduct) (i : ℕ) :
    (truncateToSum k x).val.val i = if i < k then x.val i else 0 := rfl

/-- Homomorphisms preserve membership at each stage, including limit ordinals. -/
theorem mapFiltration {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (α : Ordinal.{0}) (x : G) (member : x ∈ ulmFiltration 2 G α) :
    f x ∈ ulmFiltration 2 H α := by
  induction α using SuccOrder.limitRecOn generalizing x with
  | isMin a minimal =>
    obtain rfl := minimal.eq_bot
    simp only [ulmFiltration, transfiniteIterate_bot]
    trivial
  | succ a notMax previous =>
    simp only [ulmFiltration, transfiniteIterate_succ _ _ _ notMax] at member ⊢
    change x ∈ (ulmFiltration 2 G a).map (2 • AddMonoidHom.id G) at member
    change f x ∈ (ulmFiltration 2 H a).map (2 • AddMonoidHom.id H)
    obtain ⟨y, yMember, rfl⟩ := member
    refine ⟨f y, previous y yMember, ?_⟩
    change (2 : ℕ) • f y = f ((2 : ℕ) • y)
    rw [map_nsmul]
  | isSuccLimit a limit previous =>
    simp only [ulmFiltration, transfiniteIterate_limit _ _ _ limit] at member ⊢
    change x ∈ (⨅ b : Set.Iio a, ulmFiltration 2 G b.val) at member
    change f x ∈ (⨅ b : Set.Iio a, ulmFiltration 2 H b.val)
    simp only [AddSubgroup.mem_iInf] at member ⊢
    exact fun b => previous b.val b.property x (member b)

/-- Truncating past the support fixes x, so the inclusion also reflects membership. -/
theorem sameHeight (α : Ordinal.{0}) (x : finiteSum) :
    x.val ∈ ulmFiltration 2 primaryProduct α ↔ x ∈ ulmFiltration 2 finiteSum α := by
  constructor
  · intro member
    obtain ⟨k, vanishes⟩ := finiteSupport x
    have fixed : truncateToSum k x.val = x := by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      rw [truncateAt]
      split
      · rfl
      · rename_i outside
        exact (vanishes i (le_of_not_gt outside)).symm
    rw [← fixed]
    exact mapFiltration (truncateToSum k) α x.val member
  · exact mapFiltration finiteSum.subtype α x

theorem sumReduced (productReduced : ulmFiltration 2 primaryProduct Ordinal.omega0 = ⊥) :
    ulmFiltration 2 finiteSum Ordinal.omega0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x member
  have inProduct := (sameHeight Ordinal.omega0 x).mpr member
  rw [productReduced] at inProduct
  exact AddSubgroup.mem_bot.mpr (Subtype.ext (AddSubgroup.mem_bot.mp inProduct))

theorem filtrationAntitone : Antitone (ulmFiltration 2 primaryProduct) := by
  exact monotone_transfiniteIterate (I := OrderDual (AddSubgroup primaryProduct))
    (fun H => H.map (2 • AddMonoidHom.id primaryProduct)) ⊥ (fun H x member => by
      obtain ⟨y, yMember, rfl⟩ := member
      exact H.nsmul_mem yMember 2)

theorem powerInFiltration (k : ℕ) (x : primaryProduct) :
    (2^k : ℕ) • x ∈ ulmFiltration 2 primaryProduct k := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul]
    change x ∈ ulmFiltration 2 primaryProduct ⊥
    simp only [ulmFiltration, transfiniteIterate_bot]
    trivial
  | succ k previous =>
    have step : ulmFiltration 2 primaryProduct (Order.succ (k : Ordinal)) =
        (ulmFiltration 2 primaryProduct k).map (2 • AddMonoidHom.id primaryProduct) :=
      transfiniteIterate_succ (I := OrderDual (AddSubgroup primaryProduct))
        (fun H => H.map (2 • AddMonoidHom.id primaryProduct)) ⊥ _ (not_isMax _)
    rw [show ((k+1 : ℕ) : Ordinal) = Order.succ (k : Ordinal) from
      by simp [Order.succ_eq_add_one], step, pow_succ', mul_nsmul']
    exact ⟨(2^k : ℕ) • x, previous, rfl⟩

/-- A 2-torsion coordinate at index i is a multiple of 2^i. If the first k entries
vanish, the remaining coordinates admit roots with a common exponent bound k+1. -/
theorem torsionTailInFiltration (k : ℕ) (z : primaryProduct) (killed : (2 : ℕ) • z = 0)
    (headZero : ∀ i : ℕ, i < k → z.val i = 0) :
    z ∈ ulmFiltration 2 primaryProduct k := by
  have coordinateRoot (i : ℕ) :
      ∃ a : ZMod (2^(i+1)), (2^k : ℕ) • a = z.val i := by
    rcases lt_or_ge i k with before | after
    · exact ⟨0, by rw [headZero i before, smul_zero]⟩
    have twiceZero : (2 : ℕ) • z.val i = 0 := congrArg (fun x : primaryProduct => x.val i) killed
    have twiceDivisible : 2^(i+1) ∣ 2 * (z.val i).val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact twiceZero
    have divisible : 2^i ∣ (z.val i).val := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [← pow_succ']
      exact twiceDivisible
    obtain ⟨m, multiple⟩ := (pow_dvd_pow (2 : ℕ) after).trans divisible
    refine ⟨(m : ZMod (2^(i+1))), ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← multiple, ZMod.natCast_zmod_val]
  let root : ∀ i : ℕ, ZMod (2^(i+1)) := fun i => (coordinateRoot i).choose
  have rootPower : (2^k : ℕ) • root = z.val := funext fun i => (coordinateRoot i).choose_spec
  have rootPrimary : root ∈ primaryProduct := by
    refine ⟨k+1, ?_⟩
    rw [pow_succ', mul_nsmul', rootPower]
    exact congrArg (fun x : primaryProduct => x.val) killed
  have recover : (2^k : ℕ) • (⟨root, rootPrimary⟩ : primaryProduct) = z := Subtype.ext rootPower
  rw [← recover]
  exact powerInFiltration k _

/-- At height n, the first n+1 entries determine the class modulo the next stage.
At and above omega, the filtration has already vanished. -/
theorem finiteRepresentative (productReduced : ulmFiltration 2 primaryProduct Ordinal.omega0 = ⊥)
    (α : Ordinal.{0}) (x : primaryProduct)
    (killed : (2 : ℕ) • x = 0) (member : x ∈ ulmFiltration 2 primaryProduct α) :
    ∃ f : primaryProduct →+ finiteSum, x - (f x).val ∈ ulmFiltration 2 primaryProduct (α+1) := by
  rcases Ordinal.eq_natCast_or_omega0_le α with ⟨n, rfl⟩ | infinite
  · refine ⟨truncateToSum (n+1), ?_⟩
    rw [← Nat.cast_one (R := Ordinal.{0}), ← Nat.cast_add]
    apply torsionTailInFiltration
    · have prefixKilled : (2 : ℕ) • truncateToSum (n+1) x = 0 := by
        rw [← map_nsmul, killed, map_zero]
      have inProduct : (2 : ℕ) • (truncateToSum (n+1) x).val = 0 :=
        congrArg (fun y : finiteSum => y.val) prefixKilled
      rw [smul_sub, killed, inProduct, sub_zero]
    · intro i inside
      change x.val i - (truncateToSum (n+1) x).val.val i = 0
      rw [truncateAt, if_pos inside, sub_self]
  · have atOmega : x ∈ ulmFiltration 2 primaryProduct Ordinal.omega0 :=
      filtrationAntitone infinite member
    rw [productReduced] at atOmega
    refine ⟨truncateToSum 0, ?_⟩
    simp [AddSubgroup.mem_bot.mp atOmega]

theorem sameTorsion (x : finiteSum) :
    x.val ∈ pTorsionSubgroup 2 primaryProduct ↔ x ∈ pTorsionSubgroup 2 finiteSum := by
  change (2 : ℕ) • x.val = 0 ↔ (2 : ℕ) • x = 0
  exact ⟨fun killed => Subtype.ext killed, fun killed => congrArg (fun y : finiteSum => y.val) killed⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- Inclusion induces a linear equivalence on the two Ulm quotients.
Reflection of heights gives injectivity and finite representatives give surjectivity. -/
theorem equalInvariants (productReduced : ulmFiltration 2 primaryProduct Ordinal.omega0 = ⊥)
    (α : Ordinal.{0}) : ulmInvariant 2 finiteSum α = ulmInvariant 2 primaryProduct α := by
  let A := pTorsionSubgroup 2 finiteSum ⊓ ulmFiltration 2 finiteSum α
  let A' := pTorsionSubgroup 2 primaryProduct ⊓ ulmFiltration 2 primaryProduct α
  let B := (pTorsionSubgroup 2 finiteSum ⊓ ulmFiltration 2 finiteSum (α+1)).comap A.subtype
  let B' := (pTorsionSubgroup 2 primaryProduct ⊓ ulmFiltration 2 primaryProduct (α+1)).comap A'.subtype
  let inclusion : A →+ A' :=
    { toFun := fun x => ⟨x.val.val, (sameTorsion x.val).mpr x.property.1,
        (sameHeight α x.val).mpr x.property.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have reflectsNext (x : A) : inclusion x ∈ B' ↔ x ∈ B :=
    and_congr (sameTorsion x.val) (sameHeight (α+1) x.val)
  let induced := QuotientAddGroup.map B B' inclusion (fun x hx => (reflectsNext x).mpr hx)
  have injective : Function.Injective induced := by
    intro u v equal
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective B u
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective B v
    change (inclusion x : A' ⧸ B') = (inclusion y : A' ⧸ B') at equal
    change (x : A ⧸ B) = (y : A ⧸ B)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply (reflectsNext (x-y)).mp
    rw [map_sub]
    exact QuotientAddGroup.eq_iff_sub_mem.mp equal
  have surjective : Function.Surjective induced := by
    intro v
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective B' v
    have killed : (2 : ℕ) • x.val = 0 := x.property.1
    obtain ⟨f, tailInNext⟩ :=
      finiteRepresentative productReduced α x.val killed x.property.2
    have imageKilled : (2 : ℕ) • f x.val = 0 := by rw [← map_nsmul, killed, map_zero]
    let y : A := ⟨f x.val, imageKilled, mapFiltration f α x.val x.property.2⟩
    refine ⟨(y : A ⧸ B), ?_⟩
    change (inclusion y : A' ⧸ B') = (x : A' ⧸ B')
    symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨(x - inclusion y).property.1, tailInNext⟩
  letI := QuotientAddGroup.zmodModule (n := 2) (H := B) (by
    intro x
    have killed : 2 • x = (0 : A) := Subtype.ext x.property.1
    rw [killed]
    exact B.zero_mem)
  letI := QuotientAddGroup.zmodModule (n := 2) (H := B') (by
    intro x
    have killed : 2 • x = (0 : A') := Subtype.ext x.property.1
    rw [killed]
    exact B'.zero_mem)
  let equivalence : (A ⧸ B) ≃ₗ[ZMod 2] (A' ⧸ B') :=
    LinearEquiv.ofBijective (induced.toZModLinearMap 2) ⟨injective, surjective⟩
  exact equivalence.rank_eq

end UlmExample

open UlmExample in
/-- Appendix 2, p. 126. The finite-support subgroup and the primary product
have the same Ulm invariants, but only the first is countable. -/
theorem uncountableUlmCounterexample :
    let T := AddCommGroup.primaryComponent (∀ n : ℕ, ZMod (2^(n+1))) 2
    ∃ S : AddSubgroup T,
      primaryGroup 2 S ∧ primaryGroup 2 T ∧ Countable S ∧ ¬ Countable T ∧
      ulmFiltration 2 S Ordinal.omega0 = ⊥ ∧ ulmFiltration 2 T Ordinal.omega0 = ⊥ ∧
      (∀ α : Ordinal, ulmInvariant 2 S α = ulmInvariant 2 T α) ∧
      ¬ Nonempty (S ≃+ T) := by
  dsimp only
  obtain ⟨productPrimary, productUncountable, productReduced, _⟩ :=
    uncountableReducedPrimaryProduct
  refine ⟨finiteSum, sumPrimary, productPrimary, sumCountable, productUncountable,
    sumReduced productReduced, productReduced, equalInvariants productReduced, ?_⟩
  rintro ⟨iso⟩
  letI := sumCountable
  exact productUncountable iso.symm.injective.countable

abbrev UncountableUlmCounterexample := uncountableUlmCounterexample

end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
