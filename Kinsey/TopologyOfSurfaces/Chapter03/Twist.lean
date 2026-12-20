import Kinsey.TopologyOfSurfaces.Chapter03.Wrapping

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Function Metric Topology Real
noncomputable section

def twist (p q : Square) : Prop :=
  p = q ∨ (((p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) ∧
    p.2.val + q.2.val = 1)

def height (y : unitInterval) : ℂ := ((2 * y.val - 1 : ℝ) : ℂ)

/-- The segment in the complex fiber rotates by half a turn as the
base coordinate makes a full turn. -/
def sweep (p : Square) : Circle × ℂ :=
  (loopMap p.1, height p.2 * (Circle.exp (π * p.1.val) : ℂ))

abbrev MobiusBand := ↥(range sweep)
def mobiusMap : Square → MobiusBand := rangeFactorization sweep

lemma mobius_cont : Continuous mobiusMap := by
  apply Continuous.rangeFactorization
  refine (loop_cont.comp continuous_fst).prodMk ?_
  unfold height
  fun_prop

lemma mobius_surj : Surjective mobiusMap := rangeFactorization_surjective

private lemma height_opposite (a b : unitInterval) :
    height a = -height b ↔ a.val + b.val = 1 := by
  rw [height,height,← Complex.ofReal_neg,Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

private lemma base_zero (a : unitInterval) : (sweep (0,a)).2 = height a := by
  change height a * (Circle.exp (π * 0) : ℂ) = _
  simp

private lemma base_one (a : unitInterval) : (sweep (1,a)).2 = -height a := by
  change height a * (Circle.exp (π * 1) : ℂ) = _
  rw [mul_one,Circle.coe_exp,Complex.exp_pi_mul_I,mul_neg_one]

lemma twist_fiber (p q : Square) : mobiusMap p = mobiusMap q ↔ twist p q := by
  rcases p with ⟨x,a⟩
  rcases q with ⟨y,b⟩
  rw [Subtype.ext_iff]
  change sweep (x,a) = sweep (y,b) ↔ _
  constructor
  · intro e
    have h := congrArg Prod.snd e
    rcases (loop_ker x y).mp (congrArg Prod.fst e) with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have he : height a = height b := mul_right_cancel₀ (Circle.coe_ne_zero
        (Circle.exp (π * x.val))) h
      unfold height at he
      have he' := Complex.ofReal_inj.mp he
      have hab : a = b := Subtype.ext (by linarith)
      exact Or.inl (by rw [hab])
    · rw [base_zero,base_one] at h
      exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,(height_opposite _ _).mp h⟩
    · rw [base_one,base_zero] at h
      exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,by rw [add_comm]; exact (height_opposite _ _).mp h.symm⟩
  · change (x,a) = (y,b) ∨ (((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧
      a.val + b.val = 1) → _
    rintro (e | ⟨side,ha⟩)
    · exact congrArg sweep e
    · refine Prod.ext ((loop_ker x y).mpr (Or.inr side)) ?_
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [base_zero,base_one,height_opposite]
        exact ha
      · rw [base_one,base_zero,eq_comm,height_opposite,add_comm]
        exact ha

theorem exercise_3_33_2 :
    (∀ p q, (Setoid.ker mobiusMap).r p q ↔ twist p q) ∧
    Nonempty (Quotient (Setoid.ker mobiusMap) ≃ₜ MobiusBand) :=
  ⟨twist_fiber,⟨compactModel mobius_cont mobius_surj⟩⟩
abbrev ReverseOneSideForMobiusBand := exercise_3_33_2

theorem exercise_3_34_2 (x : Square) (U : Set MobiusBand) :
    U ∈ 𝓝 (mobiusMap x) ↔ ∀ y, twist y x → ∃ r > 0, ball y r ⊆ mobiusMap ⁻¹' U := by
  simp_rw [model_nhds mobius_cont mobius_surj,twist_fiber]
abbrev ReflectedSeamNeighborhoods := exercise_3_34_2

def doubleAngle (z : Circle) := z ^ 2

lemma double_cont : Continuous doubleAngle := continuous_id.pow 2

lemma double_surj : Surjective doubleAngle := by
  intro z
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t/2),?_⟩
  rw [doubleAngle,pow_two,← Circle.exp_add,add_halves]

lemma double_fiber (z w : Circle) : doubleAngle z = doubleAngle w ↔ z = w ∨ z = -w := by
  rw [← Circle.coe_inj,doubleAngle,doubleAngle,Circle.coe_pow,Circle.coe_pow,
    sq_eq_sq_iff_eq_or_eq_neg, Circle.coe_inj,← Circle.coe_neg, Circle.coe_inj]

theorem exercise_3_33_4 :
    (∀ z w, (Setoid.ker doubleAngle).r z w ↔ z = w ∨ z = -w) ∧
    Nonempty (Quotient (Setoid.ker doubleAngle) ≃ₜ Circle) :=
  ⟨double_fiber,⟨compactModel double_cont double_surj⟩⟩
abbrev AntipodalCircleQuotient := exercise_3_33_4

theorem exercise_3_34_4 (x : Circle) (U : Set Circle) :
    U ∈ 𝓝 (doubleAngle x) ↔
      ∀ y, y = x ∨ y = -x → ∃ r > 0, ball y r ⊆ doubleAngle ⁻¹' U := by
  simp_rw [model_nhds double_cont double_surj,double_fiber]
abbrev OppositeArcNeighborhoods := exercise_3_34_4

end
end Kinsey.TopologyOfSurfaces.Chapter03
