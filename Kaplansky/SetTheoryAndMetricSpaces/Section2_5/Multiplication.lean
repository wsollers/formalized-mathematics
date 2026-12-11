import Kaplansky.SetTheoryAndMetricSpaces.Section2_4.Addition

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_5
open Set Function Cardinal
universe u

abbrev cardinalMul : Cardinal.{u} → Cardinal.{u} → Cardinal.{u} := (· * ·)
abbrev CardinalMultiplication := cardinalMul

theorem theorem_15 (d : Cardinal.{u}) (hd : ℵ₀ ≤ d) : d * d = d :=
  Cardinal.mul_eq_self hd
abbrev InfiniteCardinalSquareEqualsItself := theorem_15

theorem theorem_16 (d e : Cardinal.{u}) (hde : d ≤ e) (hd : d ≠ 0) (he : ℵ₀ ≤ e) :
    d * e = e := Cardinal.mul_eq_right he hde hd
abbrev InfiniteCardinalAbsorbsNonzeroSmallerProduct := theorem_16

theorem productCardinal (α β : Type u) : #(α × β) = #α * #β := by simp [Cardinal.mk_prod]
abbrev ProductCardinal := productCardinal

theorem alephZeroSquare : (ℵ₀ : Cardinal.{u}) * ℵ₀ = ℵ₀ := Cardinal.mul_eq_self le_rfl
abbrev AlephZeroSquare := alephZeroSquare

theorem squareExtensionObstruction {α : Type u} (E : Set α)
    (hn : Eᶜ.Nonempty) (hsmall : #(↥(Eᶜ)) < #E) :
    ¬∃ g : α ≃ α × α, ∀ x ∈ E, (g x).1 ∈ E ∧ (g x).2 ∈ E := by
  rintro ⟨g, hg⟩
  obtain ⟨a, ha⟩ := hn
  let f : E → ↥(Eᶜ) := fun x => ⟨g.symm (a, x.val), by
    intro hx
    have hh := (hg _ hx).1
    exact ha (by simpa only [g.apply_symm_apply] using hh)⟩
  have hf : Injective f := by
    intro x y hxy
    have hh := congrArg (fun z : ↥(Eᶜ) => g z.val) hxy
    simp only [f, g.apply_symm_apply, Prod.mk.injEq, true_and] at hh
    exact Subtype.ext hh
  exact hsmall.not_ge (Cardinal.mk_le_of_injective hf)
abbrev SquareExtensionObstruction := @squareExtensionObstruction

theorem linePlaneEquinumerous : Nonempty (ℝ ≃ ℝ × ℝ) := Cardinal.eq.mp (by
  simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.mul_eq_self Cardinal.aleph0_le_continuum])
abbrev LinePlaneEquinumerous := linePlaneEquinumerous

theorem exercise_1 {α : Type u} (A : ℕ → Set α) (d : Cardinal.{u})
    (hd : ℵ₀ ≤ d) (hA : ∀ n, #(A n) = d) : #(↥(⋃ n, A n)) = d := by
  apply le_antisymm
  · have h := Cardinal.mk_iUnion_le_lift A
    simpa [hA, Cardinal.aleph0_mul_eq hd] using h
  · rw [← hA 0]
    exact (Set.embeddingOfSubset _ _ (subset_iUnion A 0)).cardinal_le
abbrev CountableUnionOfEqualInfiniteCardinals := @exercise_1

theorem exercise_2 :
    (∀ d e x : Cardinal.{u}, d = 0 → (d * x = e ↔ e = 0)) ∧
    (∀ d x : Cardinal.{u}, d ≠ 0 → (d * x = 0 ↔ x = 0)) ∧
    (∀ m n : ℕ, 0 < m → ∀ x : Cardinal.{u},
      (m : Cardinal) * x = n ↔ ∃ k : ℕ, x = k ∧ m * k = n) ∧
    (∀ d e : Cardinal.{u}, ℵ₀ ≤ e → e < d → ¬∃ x, d * x = e) ∧
    (∀ d : Cardinal.{u}, ℵ₀ ≤ d → ∀ x, d * x = d ↔ x ≠ 0 ∧ x ≤ d) ∧
    (∀ d e : Cardinal.{u}, d ≠ 0 → d < e → ℵ₀ ≤ e →
      ∀ x, d * x = e ↔ x = e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d e x hd; simp [hd, eq_comm]
  · intro d x hd; simp [mul_eq_zero, hd]
  · intro m n hm x
    constructor
    · intro hx
      have hm0 : (m : Cardinal.{u}) ≠ 0 := by exact_mod_cast hm.ne'
      have hle : x ≤ (n : Cardinal.{u}) := hx ▸ Cardinal.le_mul_left hm0
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (hle.trans_lt Cardinal.natCast_lt_aleph0)
      refine ⟨k, hk, ?_⟩
      rw [hk, ← Nat.cast_mul] at hx
      exact_mod_cast hx
    · rintro ⟨k, rfl, hk⟩
      exact_mod_cast hk
  · intro d e he hde ⟨x, hx⟩
    have hxe : ℵ₀ ≤ d * x := hx ▸ he
    have hm := Cardinal.mul_eq_max' hxe
    exact hde.not_ge (hx ▸ hm ▸ le_max_left d x)
  · intro d hd x
    constructor
    · intro hx
      have hd0 : d ≠ 0 := ne_of_gt (Cardinal.aleph0_pos.trans_le hd)
      have hx0 : x ≠ 0 := by intro h; simp [h] at hx; exact hd0 hx.symm
      exact ⟨hx0, hx ▸ Cardinal.le_mul_left hd0⟩
    · rintro ⟨hx0, hxd⟩
      exact Cardinal.mul_eq_left hd hxd hx0
  · intro d e hd hde he x
    constructor
    · intro hx
      have hm := Cardinal.mul_eq_max' (show ℵ₀ ≤ d * x from hx ▸ he)
      rw [hx] at hm
      rcases le_total d x with h | h
      · rw [max_eq_right h] at hm
        exact hm.symm
      · rw [max_eq_left h] at hm
        exact (hde.ne' hm).elim
    · rintro rfl
      exact Cardinal.mul_eq_right he hde.le hd
abbrev CardinalDivisionSolutions := exercise_2

end Kaplansky.SetTheoryAndMetricSpaces.Section2_5
