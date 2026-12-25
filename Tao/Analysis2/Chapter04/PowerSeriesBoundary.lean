import Tao.Analysis2.Chapter04.PowerSeriesIntegral
import Tao.Analysis2.Chapter04.RadiusExamples
import Tao.Analysis1.Chapter07.Alternating

/-! Remarks 4.1.8–9 and Exercise 4.1.2 (PDF 81). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

def atUnitRadius (c : ℕ → ℝ) (x : ℝ) := SeriesConverges (terms 0 c x)

theorem constantUnitRadius : Radius (fun _ => 1) = 1 := by
  have he : coefficientRoots (fun _ => 1) = fun _ => 1 :=
    funext fun i => by rw [coefficientRootAt,abs_one,Real.one_rpow]
  have hu := ((EqualEnvelopes (fun _ => 1) 1).mp tendsto_const_nhds).1
  apply (congrArg (fun u => (rootUpperLimit u).toENNReal⁻¹) he).trans
  apply (congrArg (fun L : EReal => L.toENNReal⁻¹) hu).trans
  rw [EReal.real_coe_toENNReal, ENNReal.ofReal_one, inv_one]

theorem constantConverges (x : ℝ) : atUnitRadius (fun _ => 1) x ↔ |x| < 1 := by
  have he : terms 0 (fun _ => 1) x = fun n => x^n := funext fun n => by
    simp [terms,PowerTerm,definition_4_1_1]
  rw [atUnitRadius,he]
  exact GeometricRadius x

theorem exercise_4_1_2_a :
    ∃ c, Radius c = 1 ∧ ¬ atUnitRadius c 1 ∧ ¬ atUnitRadius c (-1) := by
  exact ⟨fun _ => 1,constantUnitRadius,by simp [constantConverges],by simp [constantConverges]⟩

abbrev BothEndpointsDiverge := exercise_4_1_2_a

def positiveCoefficients (b : ℕ → ℝ) (n : ℕ) := b (n-1)

theorem positiveRadiusOne {b : ℕ → ℝ} (h : Approaches (LabelledRoots 1 b) 1) :
    Radius (positiveCoefficients b) = 1 := by
  have he : coefficientRoots (positiveCoefficients b) = LabelledRoots 1 b := by
    funext i
    rw [coefficientRootAt]
    simp [LabelledRoots,theorem_7_5_1_roots,rootTail,dropTerms,positiveCoefficients]
  apply (congrArg (fun u => (rootUpperLimit u).toENNReal⁻¹) he).trans
  apply (congrArg (fun L : EReal => L.toENNReal⁻¹) ((EqualEnvelopes ..).mp h).1).trans
  rw [EReal.real_coe_toENNReal, ENNReal.ofReal_one, inv_one]

theorem positiveEndpoints (b : ℕ → ℝ) :
    (atUnitRadius (positiveCoefficients b) 1 ↔ SeriesConverges b) ∧
    (atUnitRadius (positiveCoefficients b) (-1) ↔ SeriesConverges (signed 1 b)) := by
  have he (x : ℝ) : dropTerms 1 (terms 0 (positiveCoefficients b) x) =
      fun i => b i * x^(i+1) := by
    funext i
    simp [dropTerms,terms,PowerTerm,definition_4_1_1,positiveCoefficients,Nat.add_comm 1 i]
  unfold atUnitRadius
  rw [← drop_iff (terms _ _ 1) 1,← drop_iff (terms _ _ (-1)) 1,he,he]
  have hs : (fun i => b i * (-1:ℝ)^(i+1)) = signed 1 b := by
    funext i
    rw [signed,add_comm (1:ℤ),← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast,mul_comm]
  simp [hs]

theorem exercise_4_1_2_b :
    ∃ c, Radius c = 1 ∧ ¬ atUnitRadius c 1 ∧ atUnitRadius c (-1) := by
  exact ⟨positiveCoefficients unitFrac,positiveRadiusOne exercise_7_5_3_divergent.2.2.1,
    fun h => p183_l38.2 ((positiveEndpoints _).1.mp h),
    (positiveEndpoints _).2.mpr example_7_2_13.1⟩

abbrev OnlyLeftEndpointConverges := exercise_4_1_2_b

theorem reflectCoefficients (c : ℕ → ℝ) :
    Radius (fun n => c n * (-1)^n) = Radius c ∧
    ∀ x, atUnitRadius (fun n => c n * (-1)^n) x ↔ atUnitRadius c (-x) := by
  constructor
  · have he : coefficientRoots (fun n => c n * (-1)^n) = coefficientRoots c := by
      funext i
      rw [coefficientRootAt,coefficientRootAt,abs_mul,abs_pow]
      simp
    exact congrArg (fun u => (rootUpperLimit u).toENNReal⁻¹) he
  · intro x
    have he : terms 0 (fun n => c n * (-1)^n) x = terms 0 c (-x) := by
      funext i
      simp [terms,PowerTerm,definition_4_1_1,mul_assoc,← mul_pow]
    rw [atUnitRadius,he]
    rfl

theorem exercise_4_1_2_c :
    ∃ c, Radius c = 1 ∧ atUnitRadius c 1 ∧ ¬ atUnitRadius c (-1) := by
  obtain ⟨c,hc,hr,hl⟩ := exercise_4_1_2_b
  exact ⟨_,(reflectCoefficients c).1.trans hc,((reflectCoefficients c).2 1).mpr hl,
    fun h => hr (by simpa using ((reflectCoefficients c).2 (-1)).mp h)⟩

abbrev OnlyRightEndpointConverges := exercise_4_1_2_c

theorem exercise_4_1_2_d :
    ∃ c, Radius c = 1 ∧ atUnitRadius c 1 ∧ atUnitRadius c (-1) := by
  obtain ⟨hp,_,hL,hc⟩ := exercise_7_5_3_convergent
  have ha : Absolute (signed 1 invSquare) := by
    unfold Absolute definition_7_2_8
    simp_rw [p184_l41,fun i => abs_of_pos (hp i)]
    exact hc
  exact ⟨positiveCoefficients invSquare,positiveRadiusOne hL,(positiveEndpoints _).1.mpr hc,
    (positiveEndpoints _).2.mpr (proposition_7_2_9 ha).choose⟩

abbrev BothEndpointsConverge := exercise_4_1_2_d

theorem exercise_4_1_2_e :
    ∃ c, Radius c = 1 ∧ (∀ x ∈ Chapter03.openSegment, atUnitRadius c x) ∧
      ¬ ∃ f, UniformSeries (fun n (x : Chapter03.openSegment) => indexedPowers 0 c n x) f := by
  refine ⟨fun _ => 1,constantUnitRadius,fun x hx => (constantConverges x).mpr (abs_lt.mpr hx),?_⟩
  rintro ⟨f,h⟩
  obtain ⟨N,_,hb⟩ := h (1/4) (by norm_num)
  obtain ⟨x,hx,hp⟩ := largePowerNearOne (N+1)
  let t : Chapter03.openSegment := ⟨x,by linarith [hx.1],hx.2⟩
  let F (n : ℕ) (y : Chapter03.openSegment) := indexedPowers 0 (fun _ => 1) n y
  have h₁ : |FunctionSum F (N+1) t - f t| < 1/4 := hb (N+1) (by omega) t
  have h₂ : |FunctionSum F (N+2) t - f t| < 1/4 := hb (N+2) (by omega) t
  have he : F (N+2) t = x^(N+1) := by simp [F,t,indexedPowers,PowerTerm,definition_4_1_1]
  rw [functionSumSucc] at h₂
  dsimp only at h₂
  rw [he] at h₂
  linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]

abbrev PointwiseOnlyOnOpenInterval := exercise_4_1_2_e

theorem remark_4_1_8 :
    ∀ p q : Prop, ∃ c, Radius c = 1 ∧ (atUnitRadius c 1 ↔ p) ∧ (atUnitRadius c (-1) ↔ q) := by
  intro p q
  by_cases hp : p <;> by_cases hq : q
  · simpa [hp,hq] using exercise_4_1_2_d
  · simpa [hp,hq] using exercise_4_1_2_c
  · simpa [hp,hq] using exercise_4_1_2_b
  · simpa [hp,hq] using exercise_4_1_2_a

abbrev IndependentEndpointBehavior := remark_4_1_8

theorem remark_4_1_9 :
    ∃ c, Radius c = 1 ∧ (∀ y z, y ≤ z → Icc y z ⊆ Chapter03.openSegment →
        SeriesOnInterval y z (indexedPowers 0 c) (PowerSeriesSum 0 c)) ∧
      ¬ ∃ f, UniformSeries (fun n (x : Chapter03.openSegment) => indexedPowers 0 c n x) f := by
  obtain ⟨c,hc,_,h⟩ := exercise_4_1_2_e
  refine ⟨c,hc,fun y z hyz hs => uniformOnClosedSubinterval hyz ?_,h⟩
  intro x hx
  change ENNReal.ofReal |x-0| < Radius c
  rw [hc,sub_zero,← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (abs_lt.mpr (hs hx))

abbrev UniformOnEveryClosedSubintervalOnly := remark_4_1_9

end

end Tao.Analysis2.Chapter04
