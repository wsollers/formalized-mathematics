import Mathlib.NumberTheory.Dioph

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter06

open Fin2 Vector3
open scoped Vector3

abbrev item_6_1_1 {α : Type} (S : Set (α → ℕ)) := Dioph S
abbrev Diophantine := @item_6_1_1

private theorem detector {x z : ℤ} (hx : 0 < x) (h : 0 < x * (1 - z * z)) : z = 0 := by
  by_contra hn
  have hp : 0 < z * z := mul_self_pos.mpr hn
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le (by omega))) h

theorem item_6_1_5 {S : Set (Unit → ℕ)} (h : item_6_1_1 S) :
    ∃ (β : Type) (g : Poly (Unit ⊕ β)), ∀ n : ℕ,
      (fun _ => n) ∈ S ↔ ∃ v, g v = (n : ℤ) + 1 := by
  obtain ⟨β, f, hf⟩ := h
  refine ⟨β, (Poly.proj (Sum.inl ()) + Poly.const 1) * (1 - f * f), ?_⟩
  intro n
  rw [hf]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨Sum.elim (fun _ => n) t, by simp [ht]⟩
  · rintro ⟨v, hv⟩
    change ((v (.inl ()) : ℤ) + 1) * (1 - f v * f v) = (n : ℤ) + 1 at hv
    have hz : f v = 0 := detector (x := (v (.inl ()) : ℤ) + 1) (by omega) (by rw [hv]; omega)
    simp [hz] at hv
    refine ⟨fun i => v (.inr i), ?_⟩
    have he : Sum.elim (fun _ : Unit => n) (fun i => v (.inr i)) = v := by
      funext i
      rcases i with ⟨⟩ | j
      · exact hv.symm
      · rfl
    rw [he, hz]
abbrev PositivePolynomialValues := @item_6_1_5

def item_6_2_1 {A : Type} (P : A → ℕ → Prop) (x : A) (n : ℕ) := ∀ k ≤ n, P x k
abbrev BoundedUniversal := @item_6_2_1

theorem item_6_2_4_a_poly {A : Type} (p : Poly A) (m : ℤ) : Dioph {v | p v = m} :=
  Dioph.of_no_dummies _ (p - Poly.const m) (fun v => by simp [sub_eq_zero])
abbrev PolynomialLevel := @item_6_2_4_a_poly

theorem item_6_2_4_b_inter {A : Type} {S T : Set (A → ℕ)} (hs : Dioph S) (ht : Dioph T) : Dioph (S ∩ T) :=
  Dioph.inter hs ht
abbrev DiophantineIntersection := @item_6_2_4_b_inter

theorem item_6_2_4_b_union {A : Type} {S T : Set (A → ℕ)} (hs : Dioph S) (ht : Dioph T) : Dioph (S ∪ T) :=
  Dioph.union hs ht
abbrev DiophantineUnion := @item_6_2_4_b_union

theorem item_6_2_4_b_project {A B : Type} {S : Set (A ⊕ B → ℕ)} (hs : Dioph S) :
    Dioph {v | ∃ t, Sum.elim v t ∈ S} := Dioph.ex_dioph hs
abbrev DiophantineProjection := @item_6_2_4_b_project

theorem item_6_3_2 {A : Type} (u k t : A) : Dioph.DiophFn (fun v : A → ℕ =>
    v u % (1 + (v k + 1) * (v t + 1))) :=
  Dioph.mod_dioph (Dioph.proj_dioph u) (Dioph.add_dioph (Dioph.const_dioph 1)
    (Dioph.mul_dioph (Dioph.add_dioph (Dioph.proj_dioph k) (Dioph.const_dioph 1))
      (Dioph.add_dioph (Dioph.proj_dioph t) (Dioph.const_dioph 1))))
abbrev GodelRemainderGraph := @item_6_3_2

abbrev item_6_5_2 {a : ℕ} (ha : 1 < a) (n : ℕ) := (Pell.xn ha n, Pell.yn ha n)
abbrev PellCoordinates := @item_6_5_2

open scoped Dioph in
theorem item_6_5_3 : Dioph {v : Vector3 ℕ 3 | ∃ h : 1 < v &0, Pell.yn h (v &1) = v &2} := by
  have projected : Dioph {v : Vector3 ℕ 3 | ∃ x, ∃ h : 1 < v &0,
      Pell.xn h (v &1) = x ∧ Pell.yn h (v &1) = v &2} :=
    Dioph.vec_ex1_dioph 3 (Dioph.pell_dioph.reindex_dioph (Fin2 4) [&1, &2, &0, &3])
  exact Dioph.ext projected (fun v => ⟨fun ⟨_, ha, _, hy⟩ => ⟨ha, hy⟩,
    fun ⟨ha, hy⟩ => ⟨Pell.xn ha (v &1), ha, rfl, hy⟩⟩)
abbrev PellOrdinateGraph := @item_6_5_3

theorem item_6_5_4 {a : ℕ} (ha : 1 < a) (n : ℕ) : Pell.yn ha n ≡ n [MOD a - 1] :=
  Pell.yn_modEq_a_sub_one ha n
abbrev PellIndexResidue := @item_6_5_4

theorem item_6_5_5 {a b c : ℕ} (ha : 1 < a) (hb : 1 < b) (e : a ≡ b [MOD c]) (n : ℕ) :
    Pell.yn ha n ≡ Pell.yn hb n [MOD c] := (Pell.xy_modEq_of_modEq ha hb e n).2
abbrev PellParameterCongruence := @item_6_5_5

theorem item_6_5_7 {a i j : ℕ} (ha : 1 < a) (h : Pell.yn ha i * Pell.yn ha i ∣ Pell.yn ha j) :
    Pell.yn ha i ∣ j := Pell.dvd_of_ysq_dvd ha h
abbrev PellSquareDivisor := @item_6_5_7

theorem item_6_6_1 {A : Type} (a n : A) : Dioph.DiophFn (fun v : A → ℕ =>
    (v a + 1) ^ (v n + 1) - 1) :=
  Dioph.sub_dioph (Dioph.pow_dioph
    (Dioph.add_dioph (Dioph.proj_dioph a) (Dioph.const_dioph 1))
    (Dioph.add_dioph (Dioph.proj_dioph n) (Dioph.const_dioph 1))) (Dioph.const_dioph 1)
abbrev PositivePowerGraph := @item_6_6_1

def item_6_9_1_cost {A : Type} (u : ℕ → A) (x : A) (b : ℕ) := ∃ k, k + 1 ≤ b ∧ u k = x
abbrev ComplexityAtMost := @item_6_9_1_cost

def item_6_9_1_opt {A : Type} (families : Set (ℕ → A)) (u : ℕ → A) := u ∈ families ∧
  ∀ v ∈ families, ∃ c : ℕ, 0 < c ∧ ∀ x b, item_6_9_1_cost v x b → item_6_9_1_cost u x (c*b)
abbrev OptimalFamily := @item_6_9_1_opt

theorem item_6_9_1 {A : Type} {F : Set (ℕ → A)} {u v : ℕ → A} (hu : item_6_9_1_opt F u)
    (hv : v ∈ F) (univ : Function.Surjective v) : Function.Surjective u := by
  obtain ⟨c, _, hc⟩ := hu.2 v hv
  intro x
  obtain ⟨k, hk⟩ := univ x
  obtain ⟨j, _, hj⟩ := hc x (k+1) ⟨k, le_rfl, hk⟩
  exact ⟨j, hj⟩
abbrev OptimalIsVersal := @item_6_9_1

theorem item_6_9_2_b {A : Type} {F : Set (ℕ → A)} {u v : ℕ → A}
    (hu : item_6_9_1_opt F u) (hv : item_6_9_1_opt F v) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ ∀ x b,
      (item_6_9_1_cost v x b → item_6_9_1_cost u x (c*b)) ∧
      (item_6_9_1_cost u x b → item_6_9_1_cost v x (d*b)) := by
  obtain ⟨c, hc, h⟩ := hu.2 v hv.1
  obtain ⟨d, hd, k⟩ := hv.2 u hu.1
  exact ⟨c, d, hc, hd, fun x b => ⟨h x b, k x b⟩⟩
abbrev OptimalComparison := @item_6_9_2_b

end Manin.ACourseInLogicForMathematicians.Chapter06
