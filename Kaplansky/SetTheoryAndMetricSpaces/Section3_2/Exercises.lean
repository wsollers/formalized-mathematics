import Kaplansky.SetTheoryAndMetricSpaces.Section3_2.Ordinals
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Extension.Well
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_2
open Function
open scoped Ordinal Cardinal
universe u

theorem exercise_1 : (Cardinal.aleph (1 : Ordinal.{u})) ^ Cardinal.aleph0 =
    (2 : Cardinal.{u}) ^ Cardinal.aleph0 := by
  rw [Cardinal.two_power_aleph0]
  exact Cardinal.power_aleph0_of_le_continuum
    ((show (2 : Cardinal.{u}) ≤ Cardinal.aleph0 from Cardinal.natCast_le_aleph0).trans (Cardinal.aleph0_le_aleph _)) Cardinal.aleph_one_le_continuum
abbrev AlephOneToAlephZero := exercise_1

theorem exercise_2 :
    (∀ (α β : Type u) (r : α → α → Prop) (s : β → β → Prop)
      [IsWellOrder α r] [IsWellOrder β s],
      IsWellOrder (α ⊕ β) (Sum.Lex r s) ∧
        Ordinal.type (Sum.Lex r s) = Ordinal.type r + Ordinal.type s) ∧
    ((1 : Ordinal.{u}) + ω ≠ ω + 1) ∧
    (∀ a b c : Ordinal.{u}, a + b = a + c → b = c) ∧
    ((0 : Ordinal.{u}) + ω = 1 + ω ∧ (0 : Ordinal.{u}) ≠ 1) := by
  refine ⟨fun α β r s _ _ => ⟨inferInstance, Ordinal.type_sum_lex r s⟩, ?_,
    fun _ _ _ => add_left_cancel, ?_⟩
  · rw [Ordinal.one_add_omega0]
    exact ne_of_lt (lt_add_one _)
  · simp
abbrev OrdinalAdditionLaws := exercise_2

theorem exercise_3 : (Cardinal.aleph (2 : Ordinal.{u})) ^ Cardinal.aleph0 =
    max (Cardinal.aleph (2 : Ordinal.{u})) ((2 : Cardinal.{u}) ^ Cardinal.aleph0) := by
  classical
  let c : Cardinal.{u} := Cardinal.aleph 2
  let A := c.ord.ToType
  have hA : Cardinal.mk A = c := by simp [A]
  have htwo : (2 : Ordinal.{u}) = 1 + 1 := by norm_num
  have hreg : Cardinal.IsRegular c := by
    simpa only [c, htwo] using Cardinal.isRegular_aleph_add_one (1 : Ordinal.{u})
  have hcof : Order.cof A = c := by simp [A, hreg.cof_ord]
  have hlt : Cardinal.aleph0 < c :=
    Cardinal.aleph0_lt_aleph_one.trans (Cardinal.aleph.strictMono (by norm_num))
  have bounded (f : ℕ → A) : ∃ a : A, ∀ n, f n < a := by
    have hn : ¬ IsCofinal (Set.range f) := by
      intro hh
      have hb : Cardinal.mk (Set.range f) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range f)
      exact (not_le_of_gt hlt) (hcof ▸ (Order.cof_le hh).trans hb)
    obtain ⟨a, ha⟩ := not_isCofinal_iff.mp hn
    exact ⟨a, fun n => ha (f n) (Set.mem_range_self n)⟩
  let forget : (Σ a : A, ℕ → Set.Iio a) → (ℕ → A) := fun p n => (p.2 n).val
  have hs : Surjective forget := by
    intro f
    obtain ⟨a, ha⟩ := bounded f
    exact ⟨⟨a, fun n => ⟨f n, ha n⟩⟩, rfl⟩
  have hseg (a : A) : Cardinal.mk (Set.Iio a) ≤ Cardinal.aleph (1 : Ordinal.{u}) := by
    have hh : Cardinal.mk (Set.Iio a) < c := by
      simpa [hA] using Cardinal.mk_Iio_lt a (by simp [A])
    have hc : c = Order.succ (Cardinal.aleph (1 : Ordinal.{u})) :=
      by simpa only [c, htwo] using (Cardinal.succ_aleph (1 : Ordinal.{u})).symm
    exact Order.lt_succ_iff.mp (hh.trans_eq hc)
  have hu : c ^ Cardinal.aleph0 ≤ max c Cardinal.continuum := by
    calc
      _ = Cardinal.mk (ℕ → A) := by simp [hA]
      _ ≤ Cardinal.mk (Σ a : A, ℕ → Set.Iio a) := Cardinal.mk_le_of_surjective hs
      _ = Cardinal.sum (fun a : A => Cardinal.mk (ℕ → Set.Iio a)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : A => Cardinal.continuum) := by
        apply Cardinal.sum_le_sum
        intro a
        have he : (Cardinal.aleph (1 : Ordinal.{u})) ^ Cardinal.aleph0 = Cardinal.continuum := by
          rw [exercise_1, Cardinal.two_power_aleph0]
        simpa [Cardinal.mk_arrow, he] using
          (Cardinal.power_le_power_right (c := Cardinal.aleph0) (hseg a))
      _ = c * Cardinal.continuum := by simp [Cardinal.sum_const, hA]
      _ = max c Cardinal.continuum :=
        Cardinal.mul_eq_max hlt.le Cardinal.aleph0_le_continuum
  rw [Cardinal.two_power_aleph0]
  refine le_antisymm hu (max_le (Cardinal.self_le_power c Cardinal.one_le_aleph0) ?_)
  rw [← Cardinal.two_power_aleph0]
  exact Cardinal.power_le_power_right
    ((show (2 : Cardinal.{u}) ≤ Cardinal.aleph0 from Cardinal.natCast_le_aleph0).trans hlt.le)
abbrev AlephTwoToAlephZero := exercise_3

theorem exercise_4 (α : Type u) [base : PartialOrder α] [WellFoundedLT α] :
    ∃ o : LinearOrder α, @WellFoundedLT α o.toLT ∧
      ∀ a b : α, base.le a b → o.le a b := by
  obtain ⟨r, hr, hwo⟩ := IsWellFounded.exists_well_order_ge (α := α) (· < ·)
  letI := hwo
  let o := IsWellOrder.linearOrder r
  refine ⟨o, ⟨hwo.wf⟩, ?_⟩
  intro a b hab
  change a = b ∨ r a b
  rcases hab.eq_or_lt with h | h
  · exact Or.inl h
  · exact Or.inr (hr a b h)
abbrev WellOrderExtension := exercise_4

end Kaplansky.SetTheoryAndMetricSpaces.Section3_2
