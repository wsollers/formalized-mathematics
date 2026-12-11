import Halmos.NaiveSetTheory.Section21.Products

/-! Ordinal powers and coherent histories on bounded exponent domains. -/
namespace Halmos.NaiveSetTheory.Section21
universe u
open scoped Ordinal

noncomputable abbrev prose_candidate_P092L042 (a b : Ordinal.{u}) := a ^ b
noncomputable abbrev OrdinalPower := @prose_candidate_P092L042

def PowerHistory (a b : Ordinal.{u}) (f : Set.Iic b → Ordinal.{u}) : Prop :=
  f ⟨0,(show (0 : Ordinal.{u}) ≤ b from zero_le)⟩ = 1 ∧
  (∀ c (hc : c+1 ≤ b), f ⟨c+1,hc⟩ = f ⟨c,(le_add_right le_rfl).trans hc⟩ * a) ∧
  (∀ l (hl : l ≤ b), Order.IsSuccLimit l → a ≠ 0 →
    f ⟨l,hl⟩ = ⨆ c : Set.Iio l, f ⟨c.val,c.property.le.trans hl⟩) ∧
  (a = 0 → ∀ c : Set.Iic b, c.val ≠ 0 → f c = 0)

theorem OrdinalPowerHistory (a b : Ordinal.{u}) : PowerHistory a b (fun c => a ^ c.val) :=
  ⟨Ordinal.opow_zero a,fun c _ => Ordinal.opow_add_one a c,
    fun _ _ hl ha => Ordinal.opow_limit ha hl,fun ha c hc => by subst a; exact Ordinal.zero_opow hc⟩

theorem PowerHistoryEqPower (a b : Ordinal.{u}) (f : Set.Iic b → Ordinal.{u})
    (hf : PowerHistory a b f) : ∀ c, f c = a ^ c.val := by
  have h : ∀ c (hc : c ≤ b), f ⟨c,hc⟩ = a ^ c := by
    intro c
    induction c using Ordinal.limitRecOn with
    | zero => intro hc; exact hf.1.trans (Ordinal.opow_zero a).symm
    | add_one c ih =>
      intro hc
      rw [hf.2.1 c hc,ih,Ordinal.opow_add_one]
    | limit l hl ih =>
      intro hle
      by_cases ha : a = 0
      · rw [hf.2.2.2 ha ⟨l,hle⟩ hl.ne_zero,ha,Ordinal.zero_opow hl.ne_zero]
      · rw [hf.2.2.1 l hle hl ha,Ordinal.opow_limit ha hl]
        congr 1
        funext c
        exact ih c.val c.property (c.property.le.trans hle)
  exact fun c => h c.val c.property

theorem PowerHistoryRange (b : Ordinal.{u}) (f : Set.Iic b → Ordinal.{u}) :
    ∃ R : ZFSet.{u}, ∀ x, x ∈ R ↔ ∃ c, (f c).toZFSet = x :=
  ⟨ZFSet.range (fun c => (f c).toZFSet),fun _ => ZFSet.mem_range⟩

theorem prose_candidate_P092L043 (a b : Ordinal.{u}) :
    (∃! f : Set.Iic b → Ordinal.{u}, PowerHistory a b f) ∧
    (∀ c (hbc : b ≤ c) (f : Set.Iic b → Ordinal.{u}) (g : Set.Iic c → Ordinal.{u}),
      PowerHistory a b f → PowerHistory a c g → ∀ x, f x = g ⟨x.val,x.property.trans hbc⟩) := by
  refine ⟨⟨fun c => a ^ c.val,OrdinalPowerHistory a b,fun f hf => funext (PowerHistoryEqPower a b f hf)⟩,?_⟩
  intro c hbc f g hf hg x
  exact (PowerHistoryEqPower a b f hf x).trans (PowerHistoryEqPower a c g hg ⟨x.val,x.property.trans hbc⟩).symm
abbrev OrdinalPowerExistsUnique := @prose_candidate_P092L043

theorem prose_candidate_P092L044 (a : Ordinal.{u}) : a ^ (0 : Ordinal) = 1 := Ordinal.opow_zero a
abbrev OrdinalPowerZero := @prose_candidate_P092L044
theorem theorem_P092L044O02 (a b : Ordinal.{u}) : a ^ (b+1) = a ^ b * a := Ordinal.opow_add_one a b
abbrev OrdinalPowerSuccessor := @theorem_P092L044O02
theorem theorem_P092L045 (a l : Ordinal.{u}) (ha : a ≠ 0) (hl : Section20.LimitOrdinal l) :
    a ^ l = ⨆ c : Set.Iio l, a ^ c.val := Ordinal.opow_limit ha hl
abbrev OrdinalPowerLimit := @theorem_P092L045
theorem theorem_P092L047 (a : Ordinal.{u}) (ha : 1 ≤ a) : (0 : Ordinal.{u}) ^ a = 0 :=
  Ordinal.zero_opow (ne_of_gt (zero_lt_one.trans_le ha))
abbrev OrdinalZeroPowerPositive := @theorem_P092L047
theorem theorem_P092L048 (a : Ordinal.{u}) : (1 : Ordinal.{u}) ^ a = 1 := Ordinal.one_opow a
abbrev OrdinalOnePower := @theorem_P092L048
theorem theorem_P092L052 (a b c : Ordinal.{u}) : a ^ (b+c) = a ^ b * a ^ c := Ordinal.opow_add a b c
abbrev OrdinalPowerAdd := @theorem_P092L052
theorem theorem_P092L054 (a b c : Ordinal.{u}) : a ^ (b*c) = (a ^ b) ^ c := Ordinal.opow_mul a b c
abbrev OrdinalPowerMultiply := @theorem_P092L054

theorem theorem_P093L008 :
    (2 : Ordinal.{u}) ^ (ω : Ordinal) = ω ∧ (4 : Ordinal.{u}) ^ (ω : Ordinal) = ω :=
  ⟨Ordinal.natCast_opow_omega0 (by decide : 1 < 2),Ordinal.natCast_opow_omega0 (by decide : 1 < 4)⟩
abbrev FiniteBaseOmegaPowerExamples := @theorem_P093L008

theorem OmegaSquareGreater : (ω : Ordinal.{u}) < ω ^ (2 : Ordinal) := by
  rw [show (2 : Ordinal) = (2 : ℕ) from rfl,Ordinal.opow_natCast,pow_two]
  exact OmegaMulTwoGreaterThanOmega.2.1.trans_le (mul_le_mul_right (Ordinal.natCast_lt_omega0 2).le ω)

theorem theorem_P093L008O02 :
    ((2 : Ordinal.{u})*2) ^ (ω : Ordinal) ≠ (2 : Ordinal.{u}) ^ (ω : Ordinal) * (2 : Ordinal.{u}) ^ (ω : Ordinal) := by
  have hfour : (2 : Ordinal.{u})*2=4 := (Ordinal.natCast_mul 2 2).symm
  rw [hfour,FiniteBaseOmegaPowerExamples.2,FiniteBaseOmegaPowerExamples.1]
  have he : (ω : Ordinal.{u}) ^ (2 : Ordinal) = ω*ω := by
    rw [show (2 : Ordinal) = (2 : ℕ) from rfl,Ordinal.opow_natCast,pow_two]
  exact ne_of_lt (he ▸ OmegaSquareGreater)
abbrev OrdinalPowerOfProductFails := @theorem_P093L008O02

noncomputable abbrev notation_P093L012 (a b : Ordinal.{u}) : Ordinal.{u} × ZFSet.{u} :=
  (a ^ b,ZFSet.funs b.toZFSet a.toZFSet)
noncomputable abbrev OrdinalPowerVersusFunctionSet := @notation_P093L012

theorem theorem_P093L013 :
    ZFSet.funs (ZFSet.omega : ZFSet.{u}) (Section11.FiniteNumeralNotation 2) ≠
      ((2 : Ordinal.{u}) ^ (ω : Ordinal)).toZFSet := by
  rw [FiniteBaseOmegaPowerExamples.1,Section19.OmegaOrdinalBridge]
  intro he
  have hm : (∅ : ZFSet.{u}) ∈ ZFSet.funs ZFSet.omega (Section11.FiniteNumeralNotation 2) :=
    he.symm ▸ ZFSet.omega_zero
  have hf := (ZFSet.mem_funs.mp hm).2 ∅ ZFSet.omega_zero
  obtain ⟨w,hw,_⟩ := hf
  exact ZFSet.notMem_empty _ hw
abbrev OrdinalPowerNotFunctionSet := @theorem_P093L013

end Halmos.NaiveSetTheory.Section21
