import Kaplansky.SetTheoryAndMetricSpaces.Section2_5.Multiplication
import Mathlib.Algebra.GroupWithZero.Indicator

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_6
open Set Function Cardinal
universe u v w

abbrev cardinalPower : Cardinal.{u} → Cardinal.{u} → Cardinal.{u} := (· ^ ·)
abbrev CardinalExponentiation := cardinalPower
abbrev functionSpace (E : Type u) (D : Type v) := E → D
abbrev FunctionSpace := functionSpace
abbrev characteristic {α : Type u} (A : Set α) : α → Fin 2 := A.indicator (fun _ => 1)
abbrev CharacteristicFunction := @characteristic
abbrev firstProjection {α : Type u} {β : Type v} : α × β → α := Prod.fst
abbrev FirstProjection := @firstProjection
abbrev secondProjection {α : Type u} {β : Type v} : α × β → β := Prod.snd
abbrev SecondProjection := @secondProjection
abbrev functionGraph {α : Type u} {β : Type v} (f : α → β) : Set (α × β) :=
  (Set.univ : Set α).graphOn f
abbrev FunctionGraph := @functionGraph

theorem functionCardinal (D E : Type u) : #(E → D) = #D ^ #E :=
  (Cardinal.power_def D E).symm
abbrev FunctionCardinal := functionCardinal

theorem characteristicBijection (α : Type u) : Bijective (characteristic (α := α)) := by
  classical
  constructor
  · intro A B h
    ext x
    have hh := congrFun h x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [characteristic, ha, hb] at hh ⊢
  · intro f
    refine ⟨{x | f x = 1}, ?_⟩
    funext x
    have hx : f x = 0 ∨ f x = 1 := by omega
    rcases hx with hx | hx <;> simp [characteristic, hx]
abbrev CharacteristicBijection := characteristicBijection

theorem finiteFunctionExample : Fintype.card (Fin 5 → Fin 3) = 3 ^ 5 ∧
    Fintype.card (Fin 5 → Fin 3) = 243 := by norm_num
abbrev FiniteFunctionExample := finiteFunctionExample

theorem twoPowerAlephZero : (2 : Cardinal.{u}) ^ ℵ₀ = 𝔠 := Cardinal.two_power_aleph0
abbrev TwoPowerAlephZero := twoPowerAlephZero

theorem cardinalSemiringLaws (a b c : Cardinal.{u}) :
    a + b = b + a ∧ (a + b) + c = a + (b + c) ∧
    a * b = b * a ∧ (a * b) * c = a * (b * c) ∧
    a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c :=
  ⟨add_comm _ _, add_assoc _ _ _, mul_comm _ _, mul_assoc _ _ _, mul_add _ _ _, add_mul _ _ _⟩
abbrev CardinalSemiringLaws := cardinalSemiringLaws

theorem equation_10 (d₁ d₂ e : Cardinal.{u}) : (d₁ * d₂) ^ e = d₁ ^ e * d₂ ^ e :=
  Cardinal.mul_power
abbrev PowerOfProduct := equation_10

theorem equation_11 (d e₁ e₂ : Cardinal.{u}) : d ^ (e₁ + e₂) = d ^ e₁ * d ^ e₂ :=
  Cardinal.power_add d e₁ e₂
abbrev PowerOfSum := equation_11

theorem equation_12 (d e f : Cardinal.{u}) : (d ^ e) ^ f = d ^ (e * f) :=
  Cardinal.power_mul.symm
abbrev IteratedPower := equation_12

theorem productFunctionBijection (E : Type u) (D₁ : Type v) (D₂ : Type w) :
    Bijective (fun f : E → D₁ × D₂ => (Prod.fst ∘ f, Prod.snd ∘ f)) :=
  (Equiv.arrowProdEquivProdArrow E (fun _ => D₁) (fun _ => D₂)).bijective
abbrev ProductFunctionBijection := productFunctionBijection

theorem curryingBijection (A : Type u) (B : Type v) (C : Type w) :
    Bijective (fun f : B × C → A => fun c b => f (b, c)) := by
  constructor
  · intro f g h; funext ⟨b, c⟩; exact congrFun (congrFun h c) b
  · intro g; exact ⟨fun p => g p.2 p.1, rfl⟩
abbrev CurryingBijection := curryingBijection

theorem finiteBaseAlephZero (n : ℕ) (hn : 2 ≤ n) :
    (n : Cardinal.{u}) ^ ℵ₀ = 𝔠 := Cardinal.nat_power_aleph0 hn
abbrev FiniteBaseAlephZero := finiteBaseAlephZero

theorem continuumSquareByExponentiation : (𝔠 : Cardinal.{u}) * 𝔠 = 𝔠 := by
  rw [← Cardinal.two_power_aleph0, ← Cardinal.power_add, Cardinal.add_eq_self le_rfl]
abbrev ContinuumSquareByExponentiation := continuumSquareByExponentiation

theorem powerAboveExponent (d e : Cardinal.{u}) (hd : 2 ≤ d) : e < d ^ e :=
  (Cardinal.cantor e).trans_le (Cardinal.power_le_power_right hd)
abbrev PowerAboveExponent := powerAboveExponent

theorem exercise_1 (d : Cardinal.{u}) : (1 : Cardinal) ^ d = 1 ∧ d ^ (1 : Cardinal) = d :=
  ⟨Cardinal.one_power, Cardinal.power_one d⟩
abbrev UnitPowerIdentities := exercise_1

theorem exercise_2 (d : Cardinal.{u}) (hd : ℵ₀ ≤ d) (n : ℕ) (hn : 0 < n) :
    d ^ (n : Cardinal) = d := Cardinal.power_nat_eq hd hn
abbrev InfiniteCardinalPositiveFinitePower := exercise_2

theorem exercise_3 (A B C : Type u) (d e₁ e₂ : Cardinal.{u}) :
    Bijective (fun f : A ⊕ B → C => (f ∘ Sum.inl, f ∘ Sum.inr)) ∧
      d ^ (e₁ + e₂) = d ^ e₁ * d ^ e₂ :=
  ⟨(Equiv.sumArrowEquivProdArrow A B C).bijective, Cardinal.power_add d e₁ e₂⟩
abbrev PowerSumByFunctionRestriction := exercise_3

theorem exercise_4 (d e : Cardinal.{u}) (he : ℵ₀ ≤ e) (hd : 2 ≤ d) (hde : d ≤ 2 ^ e) :
    d ^ e = 2 ^ e := by
  apply le_antisymm
  · exact (Cardinal.power_le_power_right hde).trans_eq (by
      rw [← Cardinal.power_mul, Cardinal.mul_eq_self he])
  · exact Cardinal.power_le_power_right hd
abbrev PowerBetweenTwoAndPowerSet := exercise_4

theorem exercise_5 (m n : ℕ) (hm : 0 < m) (hn : 2 ≤ n) :
    (n : Cardinal.{u}) ^ (m : Cardinal) = ((n ^ m : ℕ) : Cardinal) ∧
    (n : Cardinal.{u}) ^ ℵ₀ = 𝔠 ∧ (n : Cardinal.{u}) ^ 𝔠 = 2 ^ 𝔠 ∧
    (ℵ₀ : Cardinal.{u}) ^ (m : Cardinal) = ℵ₀ ∧
    (ℵ₀ : Cardinal.{u}) ^ ℵ₀ = 𝔠 ∧ (ℵ₀ : Cardinal.{u}) ^ 𝔠 = 2 ^ 𝔠 ∧
    (𝔠 : Cardinal.{u}) ^ (m : Cardinal) = 𝔠 ∧
    (𝔠 : Cardinal.{u}) ^ ℵ₀ = 𝔠 ∧ (𝔠 : Cardinal.{u}) ^ 𝔠 = 2 ^ 𝔠 := by
  refine ⟨?_, Cardinal.nat_power_aleph0 hn, Cardinal.nat_power_eq Cardinal.aleph0_le_continuum hn,
    Cardinal.power_nat_eq le_rfl hm, Cardinal.aleph0_power_aleph0,
    Cardinal.power_eq_two_power Cardinal.aleph0_le_continuum (by simp) Cardinal.aleph0_le_continuum,
    Cardinal.power_nat_eq Cardinal.aleph0_le_continuum hm, Cardinal.continuum_power_aleph0,
    Cardinal.power_self_eq Cardinal.aleph0_le_continuum⟩
  simp
abbrev CardinalExponentiationTable := exercise_5

theorem exercise_6 (d₁ e : Cardinal.{u}) (hd : ℵ₀ ≤ d₁) (he : ℵ₀ ≤ e)
    (h : (2 : Cardinal.{u}) ^ e ≤ 2 ^ d₁) : ((2 : Cardinal.{u}) ^ d₁) ^ e = 2 ^ d₁ := by
  rw [← Cardinal.power_mul, Cardinal.mul_eq_max hd he]
  rcases le_total d₁ e with hde | hed
  · rw [max_eq_right hde]
    exact le_antisymm h (Cardinal.power_le_power_left (by norm_num) hde)
  · rw [max_eq_left hed]
abbrev PowerSetCardinalAbsorbsSmallerExponent := exercise_6

end Kaplansky.SetTheoryAndMetricSpaces.Section2_6
