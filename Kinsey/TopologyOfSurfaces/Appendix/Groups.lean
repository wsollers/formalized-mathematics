import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Kinsey.TopologyOfSurfaces.Appendix
noncomputable section

abbrev definition_a_1 := Group
abbrev GroupStructure := definition_a_1
abbrev definition_a_1_abelian := CommGroup
abbrev AbelianStructure := definition_a_1_abelian

theorem p253_l02 {G : Type*} [Group G] (x y z : G) :
    x * (y * z) = x * y * z ∧ x * 1 = x ∧ 1 * x = x ∧
    x * x⁻¹ = 1 ∧ x⁻¹ * x = 1 := by simp [mul_assoc]
abbrev GroupLaws := @p253_l02

theorem p253_l09 {G : Type*} [CommGroup G] (x y : G) : x * y = y * x := mul_comm _ _
abbrev AbelianLaw := @p253_l09

theorem p253_l11 (x : ℤ) :
    Nonempty (AddCommGroup ℤ) ∧ x + 0 = x ∧ x + -x = 0 :=
  ⟨⟨inferInstance⟩, add_zero _, add_neg_cancel _⟩
abbrev IntegerAddition := p253_l11

theorem p253_l13 (x : ℝ) :
    Nonempty (AddCommGroup ℝ) ∧ x + 0 = x ∧ x + -x = 0 :=
  ⟨⟨inferInstance⟩, add_zero _, add_neg_cancel _⟩
abbrev RealAddition := p253_l13

theorem p253_l14 (u : ℝˣ) :
    Nonempty (CommGroup ℝˣ) ∧ (u : ℝ) ≠ 0 ∧ (↑(1 : ℝˣ) : ℝ) = 1 ∧
    (↑u⁻¹ : ℝ) = 1 / (u : ℝ) ∧ ∀ x : ℝ, x ≠ 0 → ∃ v : ℝˣ, ↑v = x := by
  refine ⟨⟨inferInstance⟩, u.ne_zero, rfl, by simp, ?_⟩
  exact fun x hx => ⟨Units.mk0 x hx, rfl⟩
abbrev NonzeroRealMultiplication := p253_l14

theorem p253_l16 (x y z : ℤ) :
    x * (y * z) = x * y * z ∧ x * 1 = x ∧ 1 * x = x ∧ x * y = y * x ∧
    ¬∃ t : ℤ, 2 * t = 1 := by
  refine ⟨(mul_assoc ..).symm, mul_one _, one_mul _, mul_comm .., ?_⟩
  rintro ⟨t, ht⟩
  omega
abbrev TwoHasNoIntegralInverse := p253_l16

open Matrix
abbrev PlaneGL := Matrix.GeneralLinearGroup (Fin 2) ℝ

theorem p253_l19 (a b c d : ℝ) :
    (IsUnit !![a, b; c, d] ↔ a*d - b*c ≠ 0) ∧
    (↑(1 : PlaneGL) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  constructor
  · rw [isUnit_iff_isUnit_det, det_fin_two_of, isUnit_iff_ne_zero]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
abbrev PlaneLinearUnits := p253_l19

theorem p253_l22 (a b c d : ℝ) (h : a*d - b*c ≠ 0) :
    let A : PlaneGL := GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d]
      (by rwa [det_fin_two_of])
    (↑A⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = (1 / (a*d - b*c)) • !![d, -b; -c, a] := by
  intro A
  rw [GeneralLinearGroup.coe_inv]
  change (!![a, b; c, d])⁻¹ = _
  rw [Matrix.inv_def, Ring.inverse_eq_inv, det_fin_two_of, adjugate_fin_two_of, one_div]
abbrev PlaneInverse := p253_l22

theorem p254_l02 :
    ∃ A B : PlaneGL, A.val = !![1, 1; 0, 1] ∧ B.val = !![1, 1; 1, 0] ∧
      (A*B).val = !![2, 1; 1, 0] ∧ (B*A).val = !![1, 2; 1, 1] ∧ A*B ≠ B*A := by
  let A : PlaneGL := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1]
    (by norm_num [det_fin_two_of])
  let B : PlaneGL := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 1, 0]
    (by norm_num [det_fin_two_of])
  have ab : (A*B).val = !![2, 1; 1, 0] := by
    change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 1, 0] = _
    norm_num [mul_fin_two]
  have ba : (B*A).val = !![1, 2; 1, 1] := by
    change (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 0, 1] = _
    norm_num [mul_fin_two]
  refine ⟨A, B, rfl, rfl, ab, ba, fun he => ?_⟩
  rw [he, ba] at ab
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) ab
  norm_num at this
abbrev PlaneProductsDiffer := p254_l02

theorem p254_l08 (G : Type*) [AddGroup G] :
    Nonempty G ∧ (∀ x : G, x + 0 = x ∧ 0 + x = x) :=
  ⟨⟨0⟩, fun x => ⟨add_zero x, zero_add x⟩⟩
abbrev EveryAdditiveGroupContainsZero := p254_l08

theorem p254_l10 (G : Type*) [AddGroup G] :
    Fintype.card (ZMod 1) = 1 ∧ ∃ f : ZMod 1 →+ G, Function.Injective f :=
  ⟨ZMod.card _, 0, fun _ _ _ => Subsingleton.elim ..⟩
abbrev LeastGroup := p254_l10

theorem p254_l12 :
    (1 : ZMod 2) ≠ 0 ∧ 1 + (1 : ZMod 2) = 0 ∧ -(1 : ZMod 2) = 1 ∧
    ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
abbrev TwoResidues := p254_l12

theorem p254_l17 :
    (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) + 2 = 0 ∧
    -(1 : ZMod 3) = 2 ∧ ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
abbrev ThreeResidues := p254_l17

theorem p254_l24 (n : ℕ) [NeZero n] :
    Fintype.card (ZMod n) = n ∧ n • (1 : ZMod n) = 0 ∧
    ∀ x : ZMod n, ∃! k : ℕ, k < n ∧ k • (1 : ZMod n) = x := by
  refine ⟨ZMod.card _, by rw [Nat.smul_one_eq_cast, ZMod.natCast_self], fun x => ?_⟩
  refine ⟨x.val, ⟨x.val_lt, by rw [Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]⟩, ?_⟩
  rintro k ⟨hk, rfl⟩
  rw [Nat.smul_one_eq_cast, ZMod.val_natCast_of_lt hk]
abbrev CyclicRepresentatives := p254_l24

abbrev Four := ZMod 2 × ZMod 2

theorem p254_l28 :
    Fintype.card (ZMod 4) = 4 ∧ Fintype.card Four = 4 ∧
    (∀ x : Four, x + x = 0) ∧
    (∀ x : Four, x = 0 ∨ x = (1,0) ∨ x = (0,1) ∨ x = (1,0) + (0,1)) ∧
    ¬Nonempty (ZMod 4 ≃+ Four) := by
  have h : ∀ x : Four, x+x = 0 := by decide
  refine ⟨ZMod.card _, by simp [Four, ZMod.card], h, by decide, ?_⟩
  rintro ⟨e⟩
  have bad := e.injective (show e (1+1) = e 0 by rw [map_add, h, map_zero])
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) bad
abbrev FourElementGroupsDiffer := p254_l28

end
end Kinsey.TopologyOfSurfaces.Appendix
