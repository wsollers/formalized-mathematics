import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Order.RelClasses
import Mathlib.Order.WellFounded
import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Data.PNat.Order
import Mathlib.Data.PNat.Prime
import Mathlib.Data.ENat.Lattice

/-! # Section 1.3: Order and lattice exercises -/
noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

theorem exercise_1 (r : α → α → Prop) [IsStrictOrder α r] :
    ∃ P : PartialOrder α, ∀ a b, P.le a b ↔ a = b ∨ r a b :=
  ⟨partialOrderOfSO r, fun _ _ => Iff.rfl⟩
abbrev StrictOrderGivesPartialOrder := @exercise_1

theorem exercise_2 [PartialOrder α]
    (h : ∀ S : Set α, S.Nonempty → (∃ a, IsLeast S a) ∧ ∃ b, IsGreatest S b) :
    Finite α ∧ IsChain (· ≤ ·) (Set.univ : Set α) := by
  have wf : WellFounded ((· < ·) : α → α → Prop) := by
    rw [WellFounded.wellFounded_iff_has_min]
    intro S hS
    obtain ⟨a, ha⟩ := (h S hS).1
    exact ⟨a, ha.1, fun b hb => not_lt_of_ge (ha.2 hb)⟩
  have hfinite (a : α) : (Set.Iic a).Finite := by
    induction a using wf.induction with
    | h a ih =>
      by_cases hn : (Set.Iio a).Nonempty
      · obtain ⟨b, hb⟩ := (h (Set.Iio a) hn).2
        apply ((ih b hb.1).insert a).subset
        intro x hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr (hb.2 (lt_of_le_of_ne hx hxa))
      · apply (Set.finite_singleton a).subset
        intro x hx
        by_contra hxa
        exact hn ⟨x, lt_of_le_of_ne hx hxa⟩
  constructor
  · apply Set.finite_univ_iff.mp
    by_cases hn : (Set.univ : Set α).Nonempty
    · obtain ⟨a, ha⟩ := (h Set.univ hn).2
      exact (hfinite a).subset (fun x hx => ha.2 hx)
    · exact (Set.not_nonempty_iff_eq_empty.mp hn) ▸ Set.finite_empty
  · intro a _ b _ _
    obtain ⟨c, hc⟩ := (h {a, b} (by simp)).2
    rcases hc.1 with hca | hcb
    · subst c
      exact Or.inr (hc.2 (by simp))
    · have hcb' : c = b := hcb
      subst c
      exact Or.inl (hc.2 (by simp))
abbrev SubsetExtremaForceFiniteChain := @exercise_2

theorem exercise_3 :
    (¬ ∃ a : ℕ+, IsLUB Set.univ a) ∧
    (∀ S : Set (WithTop ℕ+), (∃ u, IsLUB S u) ∧ ∃ l, IsGLB S l) := by
  constructor
  · rintro ⟨a, ha⟩
    exact not_bddAbove_univ ⟨a, ha.1⟩
  · let e := OrderIso.pnatIsoNat.withTopCongr
    intro S
    exact ⟨⟨e.symm (sSup (e '' S)), e.isLUB_image.mp (isLUB_sSup _)⟩,
      ⟨e.symm (sInf (e '' S)), e.isGLB_image.mp (isGLB_sInf _)⟩⟩
abbrev CompletenessOfPositiveIntegerChain := @exercise_3

theorem exercise_4 :
    ∃ L : Lattice ℕ+, (∀ a b, L.le a b ↔ a ∣ b) ∧
      (∀ a b, L.inf a b = PNat.gcd a b ∧ L.sup a b = PNat.lcm a b) ∧
      ¬ ∃ a : ℕ+, @IsLUB ℕ+ L.toLE Set.univ a := by
  let L : Lattice ℕ+ := {
    le := (· ∣ ·)
    lt := fun a b => a ∣ b ∧ ¬ b ∣ a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := dvd_refl
    le_trans := fun _ _ _ => dvd_trans
    le_antisymm := fun _ _ => PNat.dvd_antisymm
    sup := PNat.lcm
    inf := PNat.gcd
    le_sup_left := PNat.dvd_lcm_left
    le_sup_right := PNat.dvd_lcm_right
    sup_le := fun _ _ _ => PNat.lcm_dvd
    inf_le_left := PNat.gcd_dvd_left
    inf_le_right := PNat.gcd_dvd_right
    le_inf := fun _ _ _ => PNat.dvd_gcd }
  refine ⟨L, fun _ _ => Iff.rfl, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨a, ha⟩
  have hd : a + 1 ∣ a := ha.1 (Set.mem_univ _)
  have hle := PNat.le_of_dvd hd
  have hnat : (a : ℕ) + 1 ≤ (a : ℕ) := hle
  omega
abbrev PositiveDivisibilityLattice := @exercise_4

theorem exercise_5 :
    IsChain (· ⊆ ·) (Set.univ : Set (Set α)) ↔ Subsingleton α := by
  classical
  constructor
  · intro h
    constructor
    intro a b
    rcases h.total (Set.mem_univ ({a} : Set α)) (Set.mem_univ ({b} : Set α)) with hab | hba
    · exact Set.singleton_subset_singleton.mp hab
    · exact (Set.singleton_subset_singleton.mp hba).symm
  · intro h
    letI := h
    intro A _ B _ _
    by_cases hA : A.Nonempty
    · right
      intro b _
      obtain ⟨a, ha⟩ := hA
      simpa only [Subsingleton.elim b a] using ha
    · left
      exact (Set.not_nonempty_iff_eq_empty.mp hA) ▸ Set.empty_subset B
abbrev PowerSetChainIffAtMostOneElement := @exercise_5

theorem exercise_6 [LinearOrder α] (a b c : α) :
    IsLUB {a, b} (a ⊔ b) ∧ IsGLB {a, b} (a ⊓ b) ∧
      a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ∧
      a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) :=
  ⟨isLUB_pair, isGLB_pair, inf_sup_left a b c, sup_inf_left a b c⟩
abbrev ChainIsDistributiveLattice := @exercise_6

theorem exercise_9 [DistribLattice α] [BoundedOrder α] {a b c : α}
    (hb : IsCompl a b) (hc : IsCompl a c) : b = c := hb.right_unique hc
abbrev ComplementIsUniqueInDistributiveLattice := @exercise_9

theorem exercise_10 [PartialOrder α] (_hbot : ∃ b : α, IsBot b)
    (h : ∀ S : Set α, ∃ u, IsLUB S u) (S : Set α) : ∃ l, IsGLB S l := by
  obtain ⟨l, hl⟩ := h (lowerBounds S)
  exact ⟨l, isLUB_lowerBounds.mp hl⟩
abbrev AllSupremaGiveCompleteness := @exercise_10

theorem exercise_11 [PartialOrder α]
    (h : ∀ S : Set α, S.Nonempty → BddAbove S → ∃ u, IsLUB S u)
    (S : Set α) (hne : S.Nonempty) (hb : BddBelow S) : ∃ l, IsGLB S l := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨l, hl⟩ := h (lowerBounds S) hb ⟨a, fun _ h => h ha⟩
  exact ⟨l, isLUB_lowerBounds.mp hl⟩
abbrev ConditionalSupremaGiveInfima := @exercise_11

theorem exercise_13 [LinearOrder α] (S : Set α) (hS : S.OrdConnected) :
    ∃ L U : Set α, IsLowerSet L ∧ IsUpperSet U ∧ S = L ∩ U :=
  ⟨lowerClosure S, upperClosure S, (lowerClosure S).lower, (upperClosure S).upper,
    by rw [Set.inter_comm]; exact hS.upperClosure_inter_lowerClosure.symm⟩
abbrev ConvexSubsetIsIntersectionOfSegments := @exercise_13

theorem exercise_12 [LinearOrder α] :
    (∀ S : Set α, S.Nonempty → BddAbove S → ∃ a, IsLUB S a) ↔
    (∀ L : Set α, IsLowerSet L → L.Nonempty → L ≠ Set.univ →
      ∃ a, L = Set.Iio a ∨ L = Set.Iic a) := by
  constructor
  · intro h L hL hne hproper
    have hnall : ¬ ∀ x, x ∈ L := fun hall => hproper (Set.eq_univ_of_forall hall)
    obtain ⟨b, hb⟩ := not_forall.mp hnall
    have bound {x} (hx : x ∈ L) : x ≤ b := by
      by_contra hxb
      exact hb (hL (le_of_lt (lt_of_not_ge hxb)) hx)
    obtain ⟨a, ha⟩ := h L hne ⟨b, fun _ hx => bound hx⟩
    refine ⟨a, ?_⟩
    by_cases hmem : a ∈ L
    · right
      ext x
      exact ⟨fun hx => ha.1 hx, fun hx => hL hx hmem⟩
    · left
      ext x
      constructor
      · intro hx
        exact lt_of_le_of_ne (ha.1 hx) (fun hxa => hmem (hxa ▸ hx))
      · intro hx
        by_contra hxm
        have hub : x ∈ upperBounds L := by
          intro y hy
          by_contra hyx
          exact hxm (hL (le_of_lt (lt_of_not_ge hyx)) hy)
        exact hx.not_ge (ha.2 hub)
  · intro h S hne hb
    obtain ⟨b, hb⟩ := hb
    let L : Set α := lowerClosure S
    have hL : IsLowerSet L := (lowerClosure S).lower
    have hSL : S ⊆ L := subset_lowerClosure
    have hubL : b ∈ upperBounds L := by
      rintro x ⟨y, hy, hxy⟩
      exact hxy.trans (hb hy)
    have hneL : L.Nonempty := hne.mono hSL
    have ofGreatest {a} (ha : IsGreatest L a) : IsLUB S a := by
      refine ⟨fun x hx => ha.2 (hSL hx), ?_⟩
      intro z hz
      obtain ⟨y, hy, hay⟩ := ha.1
      exact hay.trans (hz hy)
    by_cases hg : ∃ a, IsGreatest L a
    · obtain ⟨a, ha⟩ := hg
      exact ⟨a, ofGreatest ha⟩
    have hproper : L ≠ Set.univ := by
      intro heq
      exact hg ⟨b, heq.symm ▸ Set.mem_univ b, hubL⟩
    obtain ⟨a, ha | ha⟩ := h L hL hneL hproper
    · refine ⟨a, ?_, ?_⟩
      · intro x hx
        exact le_of_lt (show x ∈ Set.Iio a from ha ▸ hSL hx)
      · intro z hz
        by_contra haz
        have hzL : z ∈ L := ha.symm ▸ lt_of_not_ge haz
        apply hg
        refine ⟨z, hzL, ?_⟩
        rintro x ⟨y, hy, hxy⟩
        exact hxy.trans (hz hy)
    · exact False.elim (hg ⟨a, ha.symm ▸ le_rfl, fun x hx => show x ∈ Set.Iic a from ha ▸ hx⟩)
abbrev ConditionalCompletenessIffSegmentEndpoints := @exercise_12

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
