import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Exercises

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set
open scoped Classical
universe u

theorem exercise_14 {α : Type u} [MetricSpace α]
    (h : ∀ a b : α, dist a b = 0 ∨ dist a b = 1 ∨ dist a b = 3) :
    Equivalence (fun a b : α => dist a b ≤ 1) ∧
    ∀ a b : α, dist a b = if a = b then 0 else if dist a b ≤ 1 then 1 else 3 := by
  constructor
  · refine ⟨fun a => by simp, fun {a b} hab => by simpa [dist_comm] using hab, ?_⟩
    intro a b c hab hbc
    have hh := dist_triangle a b c
    rcases h a c with hd | hd | hd <;> rw [hd] <;> linarith
  · intro a b
    by_cases he : a = b
    · simp [he]
    · rcases h a b with hd | hd | hd
      · exact (he (dist_eq_zero.mp hd)).elim
      · simp [he, hd]
      · simp [he, hd]
abbrev ZeroOneThreeEquivalence := @exercise_14

theorem exercise_15 (A : Set ℝ) (hA : ∀ a ∈ A, 0 < a) :
    ∃ (X : Type) (m : MetricSpace X),
      {r : ℝ | ∃ x y : X, r = @dist X m.toDist x y ∧ r ≠ 0} = A := by
  let X := {r : ℝ // r = 0 ∨ r ∈ A}
  have hn (x : X) : 0 ≤ x.val := by
    rcases x.property with hx | hx
    · rw [hx]
    · exact (hA _ hx).le
  let m : MetricSpace X := {
    dist x y := if x = y then 0 else max x.val y.val
    dist_self x := by simp
    dist_comm x y := by by_cases h : x = y <;> simp_all [eq_comm, max_comm]
    dist_triangle x y z := by
      by_cases hxy : x = y
      · simp [hxy]
      by_cases hyz : y = z
      · simp [hyz]
      by_cases hxz : x = z
      · subst z
        simp only [hxy, hyz, if_false]
        exact add_nonneg ((hn x).trans (le_max_left _ _)) ((hn y).trans (le_max_left _ _))
      · simp only [hxy, hyz, hxz, if_false]
        apply max_le
        · exact (le_max_left _ _).trans (le_add_of_nonneg_right ((hn y).trans (le_max_left _ _)))
        · exact (le_max_right _ _).trans (le_add_of_nonneg_left ((hn x).trans (le_max_left _ _)))
    eq_of_dist_eq_zero := by
      intro x y hh
      by_contra hxy
      rw [if_neg hxy] at hh
      have hx : x.val = 0 := le_antisymm ((le_max_left _ _).trans_eq hh) (hn x)
      have hy : y.val = 0 := le_antisymm ((le_max_right _ _).trans_eq hh) (hn y)
      exact hxy (Subtype.ext (hx.trans hy.symm)) }
  refine ⟨X, m, ?_⟩
  ext r
  constructor
  · rintro ⟨x, y, rfl, hr⟩
    change (if x = y then 0 else max x.val y.val) ∈ A
    change (if x = y then 0 else max x.val y.val) ≠ 0 at hr
    by_cases hxy : x = y
    · simp [hxy] at hr
    rw [if_neg hxy] at hr ⊢
    rcases le_total x.val y.val with hh | hh
    · rw [max_eq_right hh] at hr ⊢
      exact y.property.resolve_left hr
    · rw [max_eq_left hh] at hr ⊢
      exact x.property.resolve_left hr
  · intro hr
    let x : X := ⟨0, Or.inl rfl⟩
    let y : X := ⟨r, Or.inr hr⟩
    have hxy : x ≠ y := by
      intro hh
      have hh' : (0 : ℝ) = r := congrArg Subtype.val hh
      exact (hA r hr).ne' hh'.symm
    refine ⟨x, y, ?_, (hA r hr).ne'⟩
    change r = if x = y then 0 else max 0 r
    rw [if_neg hxy, max_eq_right (hA r hr).le]
abbrev PrescribedPositiveDistances := exercise_15

theorem exercise_16 {α : Type u} (D : α → α → ℝ)
    (h0 : ∀ a, D a a = 0) (hc : ∀ a b, D a b = D b a)
    (hp : ∀ a b, a ≠ b → 0 < D a b)
    (ht : ∀ a b c, D a b + D b c ≤ D a c) : Subsingleton α := by
  refine ⟨fun a b => ?_⟩
  by_contra hn
  have hh := ht a b a
  rw [h0, hc b a] at hh
  linarith [hp a b hn]
abbrev AntimetricSubsingleton := @exercise_16

theorem exercise_17 : ∃ m : MetricSpace ℕ, ∃ f : ℕ → ℕ,
    (∀ a b, @dist ℕ m.toDist (f a) (f b) = @dist ℕ m.toDist a b) ∧ ¬ Function.Surjective f := by
  obtain ⟨m, hm⟩ := discreteMetric ℕ
  refine ⟨m, Nat.succ, ?_, ?_⟩
  · intro a b
    by_cases h : a = b <;> simp [hm, h]
  · intro hh
    obtain ⟨n, hn⟩ := hh 0
    exact Nat.succ_ne_zero n hn
abbrev IsometryIntoProperSubset := exercise_17

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
