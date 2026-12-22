import Kinsey.TopologyOfSurfaces.Chapter04.Sums

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Function Topology
noncomputable section

namespace Bottle

def off (x : unitInterval) := 2*x.val-1
def skew (x : unitInterval) := off x * (1 - |off x|)
def spin (y : unitInterval) := Circle.exp (Real.pi * y.val)

lemma shape (x z : unitInterval) :
    |off x| = |off z| ∧ skew x = skew z ↔ ends x z := by
  constructor
  · rintro ⟨h,e⟩
    unfold skew at e
    rw [h] at e
    by_cases hz : 1 - |off z| = 0
    · have a : |off x| = 1 := by linarith
      have b : |off z| = 1 := by linarith
      have ext (p : unitInterval) (hp : |off p| = 1) : p = 0 ∨ p = 1 := by
        unfold off at hp
        rcases le_total 0 (2*p.val-1) with h | h
        · rw [abs_of_nonneg h] at hp
          exact .inr (Subtype.ext (show p.val = 1 by linarith))
        rw [abs_of_nonpos h] at hp
        exact .inl (Subtype.ext (show p.val = 0 by linarith))
      rcases ext x a with rfl | rfl <;> rcases ext z b with rfl | rfl <;> simp [ends]
    · have eq := mul_right_cancel₀ hz e
      unfold off at eq
      exact .inl (Subtype.ext (by linarith))
  · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num [skew,off]

lemma reversal (x z : unitInterval) :
    |off x| = |off z| ∧ skew x = -skew z ↔ ends (unitInterval.symm x) z := by
  have h : off (unitInterval.symm x) = -off x := by
    unfold off
    rw [unitInterval.coe_symm_eq]; ring
  rw [← shape]
  simp only [skew,h,abs_neg,neg_mul]
  rw [neg_eq_iff_eq_neg]

def model (p : Square) : ℂ × ℂ :=
  (((1 + |off p.1| : ℝ) : ℂ) * loopMap p.2,(skew p.1 : ℂ) * spin p.2)

lemma model_cont : Continuous model := by
  have hc := loop_cont.comp (continuous_snd : Continuous (Prod.snd : Square → unitInterval))
  unfold model skew spin off
  fun_prop

lemma fibers (p q : Square) : model p = model q ↔ KleinSeams p q := by
  have hnorm (r : Square) : ‖(model r).1‖ = 1 + |off r.1| := by
    simp only [model,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ 1 + |off r.1| by positivity)]
  have eq (p q : Square) : model p = model q ↔
      |off p.1| = |off q.1| ∧ loopMap p.2 = loopMap q.2 ∧
        (skew p.1 : ℂ) * spin p.2 = (skew q.1 : ℂ) * spin q.2 := by
    constructor
    · intro h
      have he := hnorm p
      rw [h,hnorm] at he
      have e : |off p.1| = |off q.1| := by linarith
      refine ⟨e,Circle.coe_injective ?_,congrArg Prod.snd h⟩
      have h₁ := congrArg Prod.fst h
      simp only [model,e] at h₁
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) h₁
    · rintro ⟨e,t,u⟩
      exact Prod.ext (by simp only [model,e,t]) u
  have spin0 : (spin 0 : ℂ) = 1 := by simp [spin]
  have spin1 : (spin 1 : ℂ) = -1 := by
    simp [spin,Circle.coe_exp,Complex.exp_pi_mul_I]
  rw [eq,loop_ker]
  obtain ⟨x,y⟩ := p
  obtain ⟨z,t⟩ := q
  simp only [KleinSeams,p073_l06]
  constructor
  · rintro ⟨a,h,b⟩
    rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨(shape _ _).mp ⟨a,Complex.ofReal_inj.mp
        (mul_right_cancel₀ (Circle.coe_ne_zero _) b)⟩,rfl⟩
    · simp only [spin0,spin1,mul_neg_one,mul_one,← Complex.ofReal_neg,Complex.ofReal_inj] at b
      exact .inr ⟨.inl ⟨rfl,rfl⟩,(reversal _ _).mp ⟨a,b⟩⟩
    · simp only [spin0,spin1,mul_neg_one,mul_one,← Complex.ofReal_neg,Complex.ofReal_inj] at b
      exact .inr ⟨.inr ⟨rfl,rfl⟩,(reversal _ _).mp ⟨a,neg_eq_iff_eq_neg.mp b⟩⟩
  · rintro (⟨e,rfl⟩ | ⟨side,e⟩)
    · obtain ⟨a,b⟩ := (shape _ _).mpr e
      exact ⟨a,.inl rfl,by rw [b]⟩
    · obtain ⟨a,b⟩ := (reversal _ _).mpr e
      refine ⟨a,.inr side,?_⟩
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [spin0,spin1,b]

def into (p : Square) : Square :=
  (⟨(1 + 2*p.2.val)/4,by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩,p.1)

lemma narrow (p : Square) : (into p).1 ≠ 0 ∧ (into p).1 ≠ 1 := by
  constructor <;> intro h <;> have he := congrArg Subtype.val h
  · change (1 + 2*p.2.val)/4 = 0 at he
    linarith [p.2.property.1]
  · change (1 + 2*p.2.val)/4 = 1 at he
    linarith [p.2.property.2]

lemma strip (p q : Square) : model (into p) = model (into q) ↔ twist p q := by
  have a : (into p).1 = (into q).1 ↔ p.2 = q.2 := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change (1 + 2*p.2.val)/4 = (1 + 2*q.2.val)/4 ↔ _
    constructor <;> intro h <;> linarith
  have b : unitInterval.symm (into p).1 = (into q).1 ↔ p.2.val + q.2.val = 1 := by
    rw [Subtype.ext_iff,unitInterval.coe_symm_eq]
    change 1 - (1 + 2*p.2.val)/4 = (1 + 2*q.2.val)/4 ↔ _
    constructor <;> intro h <;> linarith
  rw [fibers,KleinSeams,p073_l06]
  have secondCoordinate (r : Square) : (into r).2 = r.1 := rfl
  simp only [ends,(narrow q).1,(narrow q).2,and_false,or_false,a,b,secondCoordinate,
    twist,Prod.ext_iff]
  rw [and_comm]

end Bottle

open Bottle

theorem p073_l09 : Nonempty (KleinBottle ≃ₜ ↥(range model)) := by
  have e : Relation.EqvGen.setoid KleinSeams = Setoid.ker (rangeFactorization model) := by
    refine le_antisymm (Setoid.eqvGen_le fun x y h => Subtype.ext ((fibers x y).mpr h)) ?_
    intro x y h
    exact Relation.EqvGen.rel _ _ ((fibers x y).mp (congrArg Subtype.val h))
  unfold KleinBottle figure_4_21
  rw [e]
  exact ⟨compactModel model_cont.rangeFactorization rangeFactorization_surjective⟩
abbrev KleinBottleInFourRealDimensions := p073_l09

theorem figure_4_23 : ContainsMobiusBand KleinBottle := by
  obtain ⟨e⟩ := p073_l09
  let f := rangeFactorization model ∘ into
  let g := rangeFactorization f
  have hc : Continuous f := model_cont.rangeFactorization.comp (by unfold into; fun_prop)
  have eq : Setoid.ker mobiusMap = Setoid.ker g := by
    apply Setoid.ext
    intro p q
    change mobiusMap p = mobiusMap q ↔ g p = g q
    rw [twist_fiber,← strip,Subtype.ext_iff]
    change (f p).val = (f q).val ↔ f p = f q
    exact Subtype.ext_iff.symm
  obtain ⟨j⟩ := p078_l02 (IsQuotientMap.of_surjective_continuous mobius_surj mobius_cont)
    (IsQuotientMap.of_surjective_continuous
      (show Surjective g from rangeFactorization_surjective) hc.rangeFactorization)
    (fun p q => show (Setoid.ker mobiusMap).r p q ↔ (Setoid.ker g).r p q by rw [eq])
  exact ⟨e.symm ∘ Subtype.val ∘ j,e.symm.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp j.isEmbedding)⟩
abbrev KleinBottleContainsCentralBand := figure_4_23

end
end Kinsey.TopologyOfSurfaces.Chapter04
