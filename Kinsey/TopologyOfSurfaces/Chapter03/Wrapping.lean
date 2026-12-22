import Kinsey.TopologyOfSurfaces.Chapter03.Quotients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Topology Function Real Metric
noncomputable section

def p057_l14 (t : ℝ) := Circle.exp (2 * π * t)
abbrev Wrap := p057_l14

theorem p057_l17 (t : ℝ) :
    (Wrap t : ℂ) = (Real.cos (2 * π * t) : ℂ) + Real.sin (2 * π * t) * Complex.I ∧
    Real.cos (2 * π * t) ^ 2 + Real.sin (2 * π * t) ^ 2 = 1 := by
  exact ⟨by simp [Wrap,p057_l14,Circle.coe_exp,Complex.exp_mul_I],Real.cos_sq_add_sin_sq _⟩
abbrev CircleCoordinates := p057_l17

theorem p057_l18 : Wrap 0 = 1 ∧ (Wrap (1/4) : ℂ) = Complex.I ∧
    Wrap (1/2) = -1 ∧ Wrap 1 = 1 ∧ ∀ n : ℤ, Wrap n = 1 := by
  unfold Wrap p057_l14
  refine ⟨by simp,?_,?_,by simp,Circle.exp_two_pi_mul_int⟩
  · rw [show 2 * π * (1/4) = π/2 by ring, Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  · apply Subtype.ext
    rw [show 2 * π * (1/2) = π by ring]
    change Complex.exp ((π : ℂ) * Complex.I) = -1
    exact Complex.exp_pi_mul_I
abbrev CardinalTurnsAndIntegers := p057_l18

theorem figure_3_7 : IsOpenMap Wrap ∧ IsQuotientMap Wrap := by
  let e := Homeomorph.mulLeft₀ (2 * π) (by positivity)
  have h := isLocalHomeomorph_circleExp.isOpenMap
  exact ⟨h.comp e.isOpenMap,
    (h.isQuotientMap Circle.exp.continuous Circle.exp_surjective).comp e.isQuotientMap⟩
abbrev WrappingOpenQuotient := figure_3_7

theorem p057_l23 (U : Set Circle) :
    IsOpen U ↔ ∃ S ⊆ definition_3_2 ℝ, Wrap ⁻¹' U = ⋃₀ S :=
  figure_3_7.2.isCoinducing.isOpen_preimage.symm.trans (theorem_3_6 (exercise_3_2 ℝ).1 _)
abbrev CircularOpenSetFromIntervals := p057_l23

theorem p059_l08 (t s : ℝ) : Wrap t = Wrap s ↔ ∃ n : ℤ, s = t + n := by
  unfold Wrap p057_l14
  rw [eq_comm,Circle.exp_eq_exp]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,mul_left_cancel₀ (by positivity : 2 * π ≠ 0) ?_⟩
    rw [hn]; ring
  · rintro ⟨n,rfl⟩
    exact ⟨n,by ring⟩
abbrev WrappingFibers := p059_l08

theorem p059_l11 : Equivalence (fun t s : ℝ => ∃ n : ℤ, s = t + n) := by
  simp_rw [← p059_l08]
  exact (Setoid.ker Wrap).iseqv
abbrev IntegerDifferenceEquivalence := p059_l11

def p059_l16 : Quotient (Setoid.ker Wrap) ≃ₜ Circle := quotientModel figure_3_7.2
abbrev RealModuloIntegers := p059_l16

theorem p059_l17 (x : ℝ) (n : ℤ) : Wrap (x + n) = Wrap x :=
  ((p059_l08 x _).mpr ⟨n,rfl⟩).symm
abbrev ShiftedRepresentatives := p059_l17

def loopMap (s : unitInterval) : Circle := Wrap s.val

lemma loop_cont : Continuous loopMap := figure_3_7.2.continuous.comp continuous_subtype_val

lemma loop_surj : Surjective loopMap := by
  intro z
  let a := Circle.angleDiff 1 z
  have hp : 0 < 2 * π := by positivity
  have ha : 0 ≤ a := Circle.angleDiff_nonneg 1 z
  have hb : a < 2 * π := Circle.angleDiff_lt_two_pi 1 z
  refine ⟨⟨a / (2 * π),div_nonneg ha hp.le,(div_le_one hp).mpr hb.le⟩,?_⟩
  change Circle.exp (2 * π * (a / (2 * π))) = z
  rw [mul_div_cancel₀ _ hp.ne']
  simpa [a] using Circle.exp_angleDiff_mul (x := 1) (y := z)

def ends (x y : unitInterval) : Prop := x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

lemma loop_ker (x y : unitInterval) : loopMap x = loopMap y ↔ ends x y := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (p059_l08 x y).mp h
    have lo : (-1 : ℤ) ≤ n := by
      exact_mod_cast (show (-1 : ℝ) ≤ n by linarith [x.property.2,y.property.1])
    have hi : n ≤ 1 := by
      exact_mod_cast (show (n : ℝ) ≤ 1 by linarith [x.property.1,y.property.2])
    have casesn : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases casesn with rfl | rfl | rfl <;> norm_num at hn
    · exact Or.inr (Or.inr ⟨Subtype.ext (show x.val = 1 by linarith [x.property.2,y.property.1]),
        Subtype.ext (show y.val = 0 by linarith [x.property.2,y.property.1])⟩)
    · exact Or.inl (Subtype.ext hn.symm)
    · exact Or.inr (Or.inl ⟨Subtype.ext (show x.val = 0 by linarith [x.property.1,y.property.2]),
        Subtype.ext (show y.val = 1 by linarith [x.property.1,y.property.2])⟩)
  · have e : loopMap 0 = loopMap 1 := p057_l18.1.trans p057_l18.2.2.2.1.symm
    rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    exacts [rfl,e,e.symm]

theorem exercise_3_33_1 :
    (∀ x y, (Setoid.ker loopMap).r x y ↔ ends x y) ∧
    Nonempty (Quotient (Setoid.ker loopMap) ≃ₜ Circle) :=
  ⟨loop_ker,⟨compactModel loop_cont loop_surj⟩⟩
abbrev IdentifyIntervalEnds := exercise_3_33_1

theorem exercise_3_34_1 (x : unitInterval) (U : Set Circle) :
    U ∈ 𝓝 (loopMap x) ↔ ∀ y, ends y x → ∃ r > 0, ball y r ⊆ loopMap ⁻¹' U := by
  simp_rw [model_nhds loop_cont loop_surj,loop_ker]
abbrev TwoEndedArcNeighborhoods := exercise_3_34_1

def cylinderMap (p : Square) : Cylinder := (loopMap p.1,p.2)

lemma cylinder_cont : Continuous cylinderMap := (loop_cont.comp continuous_fst).prodMk continuous_snd
lemma cylinder_surj : Surjective cylinderMap := by
  rintro ⟨z,t⟩
  obtain ⟨x,rfl⟩ := loop_surj z
  exact ⟨(x,t),rfl⟩

theorem figure_3_8 :
    (∀ p q, (Setoid.ker cylinderMap).r p q ↔ ends p.1 q.1 ∧ p.2 = q.2) ∧
    Nonempty (Quotient (Setoid.ker cylinderMap) ≃ₜ Cylinder) := by
  refine ⟨fun p q => ?_,⟨compactModel cylinder_cont cylinder_surj⟩⟩
  change (loopMap p.1,p.2) = (loopMap q.1,q.2) ↔ _
  rw [Prod.mk.injEq,loop_ker]
abbrev CylinderByMatchingSides := figure_3_8

end
end Kinsey.TopologyOfSurfaces.Chapter03
