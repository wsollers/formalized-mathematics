import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homotopy
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter MeasureTheory Bornology Chapter02 Chapter03
open scoped Real
open scoped Topology ComplexConjugate
variable {U V : Set ℂ} {A : List (ℤ × Track U)} {p z : ℂ} {F G f : ℂ → ℂ}

def p114_l09 (γ : ℝ → ℂ) (a b : ℝ) (F G : ℂ → ℂ) :=
  ∫ t in a..b, F (γ t)*deriv γ t + G (γ t)*conj (deriv γ t)
abbrev MixedLine := p114_l09

def p114_l26 (γ : ℝ → ℂ) (a b : ℝ) (P Q : ℂ → ℂ) :=
  ∫ t in a..b, P (γ t)*(deriv γ t).re + Q (γ t)*(deriv γ t).im
abbrev RealFormLine := p114_l26

def cartX (F G : ℂ → ℂ) (z : ℂ) := F z + G z
def cartY (F G : ℂ → ℂ) (z : ℂ) := I*(F z - G z)
def complexF (P Q : ℂ → ℂ) (z : ℂ) := (P z-I*Q z)/2
def complexG (P Q : ℂ → ℂ) (z : ℂ) := (P z+I*Q z)/2

theorem p114_l41 (γ : ℝ → ℂ) (a b : ℝ) (F G : ℂ → ℂ) :
    MixedLine γ a b F G = RealFormLine γ a b (cartX F G) (cartY F G) ∧
    cartX (complexF F G) (complexG F G) = F ∧ cartY (complexF F G) (complexG F G) = G ∧
    complexF (cartX F G) (cartY F G) = F ∧ complexG (cartX F G) (cartY F G) = G := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply intervalIntegral.integral_congr
    intro t _
    apply Complex.ext <;> simp [cartX,cartY] <;> ring
  all_goals funext z; apply Complex.ext <;> simp [cartX,cartY,complexF,complexG,div_re,div_im] <;> ring
abbrev RealComplexFormConversion := p114_l41

def MixedAlong (A : List (ℤ × Track U)) (F G : ℂ → ℂ) :=
  Along A F + conj (Along A (conj ∘ G))

lemma mixedFormula (c : ContinuousOn F (trace A)) (d : ContinuousOn G (trace A)) :
    MixedAlong A F G =
      (A.map fun w => (w.1:ℂ) * MixedLine w.2.curve w.2.start w.2.stop F G).sum := by
  induction A with
  | nil => simp [MixedAlong,Along,p058_l90]
  | cons w A ih =>
    have m : trace A ⊆ trace (w::A) := fun _ hx => by
      obtain ⟨v,j,k⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨v,List.mem_cons_of_mem _ j,k⟩
    have t := individualTrace (A := w::A) (List.mem_cons_self)
    have e : MixedLine w.2.curve w.2.start w.2.stop F G =
        w.2.run F + conj (w.2.run (conj ∘ G)) := by
      unfold MixedLine p114_l09 Track.run Line definition_3_1_3
      rw [← intervalIntegral.intervalIntegral_conj,← intervalIntegral.integral_add (g := fun t => conj ((conj ∘ G) (w.2.curve t) * deriv w.2.curve t))
        (w.2.path.int (c.mono t))
        (intervalIntegrable_iff.mpr (Complex.conjCLE.toContinuousLinearMap.integrable_comp (intervalIntegrable_iff.mp (w.2.path.int (continuous_conj.comp_continuousOn (d.mono t))))))]
      simp [Function.comp_def]
    rw [List.map_cons,List.sum_cons,e,← ih (c.mono m) (d.mono m)]
    simp only [MixedAlong,Along,p058_l90,List.map_cons,List.sum_cons,map_add,map_mul,map_intCast]
    ring

def p114_l50 (A : List (ℤ × Track U)) := {z | z ∉ trace A ∧ Winding A z = 1}
abbrev Filled {U} := @p114_l50 U
def UnitCycle (A : List (ℤ × Track U)) :=
  Cycle A ∧ ∀ z ∉ trace A, Winding A z = 0 ∨ Winding A z = 1

lemma filledOpen (a : Cycle A) : IsOpen (Filled A) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  filter_upwards [indexLocal a hz.1] with w hw
  exact ⟨hw.1,hw.2.trans hz.2⟩

lemma filledCompact (a : Cycle A) : IsCompact (closure (Filled A)) := by
  have h : IsBounded (Filled A) :=
    (vanishesFar a).mono fun z hz hx => zero_ne_one (hz.2.symm.trans hx.2)
  exact h.isCompact_closure

lemma filledClosure (a : Cycle A) : closure (Filled A) ⊆ Filled A ∪ trace A := by
  intro z hz
  by_cases k : z ∈ trace A
  · exact .inr k
  obtain ⟨w,hw,e⟩ := (mem_closure_iff_nhds.mp hz _ (indexLocal a k))
  exact .inl ⟨k,hw.2.symm.trans e.2⟩

lemma nullFilled (a : UnitCycle A) (m : Filled A ∪ trace A ⊆ V) : NullIn A V := by
  intro z hz
  exact (a.2 z (fun h => hz (m (.inr h)))).resolve_right
    (fun e => hz (m (.inl ⟨fun h => hz (m (.inr h)),e⟩)))

theorem corollary_4_6_2 (a : UnitCycle A) (o : IsOpen V)
    (m : Filled A ∪ trace A ⊆ V) (d : Holomorphic f V) : Along A f = 0 :=
  theorem_4_2_3 o d a.1 (subset_union_right.trans m) (nullFilled a m)
abbrev GreenHolomorphicCase := @corollary_4_6_2

theorem p115_l26 (a : UnitCycle A) (o : IsOpen V)
    (m : Filled A ∪ trace A ⊆ V) (d : Holomorphic f V) (hz : z ∈ Filled A) :
    f z = τ⁻¹*CauchySum A f z - (π:ℂ)⁻¹ * ∫ w in Filled A, Dbar f w / (w-z) := by
  have h := theorem_4_2_2 o d a.1 (subset_union_right.trans m)
    (nullFilled a m) (m (.inl hz)) hz.1
  have e := setIntegral_congr_fun (μ := volume) (f := fun w => Dbar f w / (w-z))
    (g := fun _ => (0:ℂ)) (filledOpen a.1).measurableSet
    (fun w hw => by simp [(p033_l03 (d w (m (.inl hw)))).2.1])
  rw [hz.2,one_mul] at h
  simp [e,h]
abbrev PompeiuHolomorphicCase := @p115_l26

def MixedGreen (A : List (ℤ × Track U)) (F G : ℂ → ℂ) :=
  MixedAlong A F G = (-2*I) * ∫ z in Filled A, Dz G z - Dbar F z

def RealGreen (A : List (ℤ × Track U)) (P Q : ℂ → ℂ) :=
  MixedAlong A (complexF P Q) (complexG P Q) = ∫ z in Filled A, X Q z - Y P z

theorem exercise_4_6_1 (a : Cycle A) (u : ∀ z ∈ Filled A, DifferentiableAt ℝ F z)
    (v : ∀ z ∈ Filled A, DifferentiableAt ℝ G z) :
    RealGreen A (cartX F G) (cartY F G) ↔ MixedGreen A F G := by
  have e := (p114_l41 (fun _ => 0) 0 1 F G).2.2.2
  rw [RealGreen,MixedGreen,e.1,e.2,← integral_const_mul]
  have k : EqOn (fun z => X (cartY F G) z - Y (cartX F G) z)
      (fun z => -2*I*(Dz G z - Dbar F z)) (Filled A) := by
    intro z hz
    have f := (u z hz).hasFDerivAt
    have g := (v z hz).hasFDerivAt
    have x := ((f.sub g).const_mul I).hasLineDerivAt 1
    have y := (f.add g).hasLineDerivAt I
    change HasLineDerivAt ℝ (cartY F G) _ z 1 at x
    change HasLineDerivAt ℝ (cartX F G) _ z I at y
    simp only [Dz,Dbar,p032_l07,p032_l18,X,Y,x.lineDeriv,y.lineDeriv,
      (f.hasLineDerivAt _).lineDeriv,(g.hasLineDerivAt _).lineDeriv,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    linear_combination -(fderiv ℝ F z I + fderiv ℝ G z I)*I_mul_I
  rw [setIntegral_congr_fun (filledOpen a).measurableSet k]
abbrev GreenCoordinates := @exercise_4_6_1

def ShortGreen (A : List (ℤ × Track U)) :=
  ∀ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V → Filled A ∪ trace A ⊆ V →
    ContDiffOn ℝ 1 F V → Along A F = 2*I * ∫ w in Filled A, Dbar F w

lemma partialContinuous (o : IsOpen V) (c : ContDiffOn ℝ 1 F V) :
    ContinuousOn (Dz F) V ∧ ContinuousOn (Dbar F) V := by
  have h := c.continuousOn_fderiv_of_isOpen o le_rfl
  have k (v : ℂ) : ContinuousOn (fun w => lineDeriv ℝ F w v) V := by
    apply (h.clm_apply (continuousOn_const (c := v))).congr
    intro w hw
    exact (((c.differentiableOn one_ne_zero w hw).differentiableAt (o.mem_nhds hw)).hasFDerivAt.hasLineDerivAt v).lineDeriv
  exact ⟨((k 1).sub (continuousOn_const.mul (k I))).div_const _,
    ((k 1).add (continuousOn_const.mul (k I))).div_const _⟩

lemma partialIntegrable (a : Cycle A) (o : IsOpen V) (m : Filled A ∪ trace A ⊆ V)
    (c : ContDiffOn ℝ 1 F V) :
    IntegrableOn (Dz F) (Filled A) ∧ IntegrableOn (Dbar F) (Filled A) := by
  have t := (filledClosure a).trans m
  have h := partialContinuous o c
  exact ⟨((h.1.mono t).integrableOn_compact (filledCompact a)).mono_set subset_closure,
    ((h.2.mono t).integrableOn_compact (filledCompact a)).mono_set subset_closure⟩

theorem exercise_4_6_2 (a : Cycle A) (h : ShortGreen A) (o : IsOpen V)
    (m : Filled A ∪ trace A ⊆ V) (u : ContDiffOn ℝ 1 F V) (v : ContDiffOn ℝ 1 G V) :
    MixedGreen A F G := by
  have k : ContDiffOn ℝ 1 (conj ∘ G) V := conjCLE.contDiff.comp_contDiffOn v
  have e : EqOn (Dbar (conj ∘ G)) (fun z => conj (Dz G z)) (Filled A) :=
    fun z hz => (exercise_2_2_8 ((v.differentiableOn one_ne_zero z (m (.inl hz))).differentiableAt
      (o.mem_nhds (m (.inl hz))))).1.symm
  rw [MixedGreen,MixedAlong,h V F o m u,h V _ o m k,
    setIntegral_congr_fun (filledOpen a).measurableSet e,integral_conj,
    integral_sub (partialIntegrable a o m v).1 (partialIntegrable a o m u).2]
  simp [map_ofNat]; ring
abbrev OneFormSuffices := @exercise_4_6_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
