import Lebl.BasicAnalysis2.Background.Following
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Supporting results for this book, which imports nothing from the source. The proofs were
carried over from Lebl.GuideToCultivatingComplexAnalysis, modules Chapter04.Green,
Chapter04.Boundary, Chapter04.Crossings. -/

noncomputable section
namespace Lebl.BasicAnalysis2.Background.PlaneCycles

section
open Complex Set Metric Filter MeasureTheory Bornology PlaneCalculus PlanePaths
open scoped Real
open scoped Topology ComplexConjugate
variable {U V : Set ℂ} {A : List (ℤ × Track U)} {p z : ℂ} {F G f : ℂ → ℂ}

def MixedLine (γ : ℝ → ℂ) (a b : ℝ) (F G : ℂ → ℂ) :=
  ∫ t in a..b, F (γ t)*deriv γ t + G (γ t)*conj (deriv γ t)

def RealFormLine (γ : ℝ → ℂ) (a b : ℝ) (P Q : ℂ → ℂ) :=
  ∫ t in a..b, P (γ t)*(deriv γ t).re + Q (γ t)*(deriv γ t).im

def cartX (F G : ℂ → ℂ) (z : ℂ) := F z + G z

def cartY (F G : ℂ → ℂ) (z : ℂ) := I*(F z - G z)

def complexF (P Q : ℂ → ℂ) (z : ℂ) := (P z-I*Q z)/2

def complexG (P Q : ℂ → ℂ) (z : ℂ) := (P z+I*Q z)/2

theorem realComplexFormConversion (γ : ℝ → ℂ) (a b : ℝ) (F G : ℂ → ℂ) :
    MixedLine γ a b F G = RealFormLine γ a b (cartX F G) (cartY F G) ∧
    cartX (complexF F G) (complexG F G) = F ∧ cartY (complexF F G) (complexG F G) = G ∧
    complexF (cartX F G) (cartY F G) = F ∧ complexG (cartX F G) (cartY F G) = G := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply intervalIntegral.integral_congr
    intro t _
    apply Complex.ext <;> simp [cartX,cartY] <;> ring
  all_goals funext z; apply Complex.ext <;> simp [cartX,cartY,complexF,complexG,div_re,div_im] <;> ring

def MixedAlong (A : List (ℤ × Track U)) (F G : ℂ → ℂ) :=
  Along A F + conj (Along A (conj ∘ G))

lemma mixedFormula (c : ContinuousOn F (trace A)) (d : ContinuousOn G (trace A)) :
    MixedAlong A F G =
      (A.map fun w => (w.1:ℂ) * MixedLine w.2.curve w.2.start w.2.stop F G).sum := by
  induction A with
  | nil => simp [MixedAlong,Along]
  | cons w A ih =>
    have m : trace A ⊆ trace (w::A) := fun _ hx => by
      obtain ⟨v,j,k⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨v,List.mem_cons_of_mem _ j,k⟩
    have t := individualTrace (A := w::A) (List.mem_cons_self)
    have e : MixedLine w.2.curve w.2.start w.2.stop F G =
        w.2.run F + conj (w.2.run (conj ∘ G)) := by
      unfold MixedLine Track.run Line
      rw [← intervalIntegral.intervalIntegral_conj,← intervalIntegral.integral_add (g := fun t => conj ((conj ∘ G) (w.2.curve t) * deriv w.2.curve t))
        (w.2.path.int (c.mono t))
        (intervalIntegrable_iff.mpr (Complex.conjCLE.toContinuousLinearMap.integrable_comp (intervalIntegrable_iff.mp (w.2.path.int (continuous_conj.comp_continuousOn (d.mono t))))))]
      simp [Function.comp_def]
    rw [List.map_cons,List.sum_cons,e,← ih (c.mono m) (d.mono m)]
    simp only [MixedAlong,Along,List.map_cons,List.sum_cons,map_add,map_mul,map_intCast]
    ring

def Filled (A : List (ℤ × Track U)) := {z | z ∉ trace A ∧ Winding A z = 1}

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

def MixedGreen (A : List (ℤ × Track U)) (F G : ℂ → ℂ) :=
  MixedAlong A F G = (-2*I) * ∫ z in Filled A, Dz G z - Dbar F z

def RealGreen (A : List (ℤ × Track U)) (P Q : ℂ → ℂ) :=
  MixedAlong A (complexF P Q) (complexG P Q) = ∫ z in Filled A, X Q z - Y P z

theorem greenCoordinates (a : Cycle A) (u : ∀ z ∈ Filled A, DifferentiableAt ℝ F z)
    (v : ∀ z ∈ Filled A, DifferentiableAt ℝ G z) :
    RealGreen A (cartX F G) (cartY F G) ↔ MixedGreen A F G := by
  have e := (realComplexFormConversion (fun _ => 0) 0 1 F G).2.2.2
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
    simp only [Dz,Dbar,X,Y,x.lineDeriv,y.lineDeriv,
      (f.hasLineDerivAt _).lineDeriv,(g.hasLineDerivAt _).lineDeriv,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    linear_combination -(fderiv ℝ F z I + fderiv ℝ G z I)*I_mul_I
  rw [setIntegral_congr_fun (filledOpen a).measurableSet k]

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

theorem oneFormSuffices (a : Cycle A) (h : ShortGreen A) (o : IsOpen V)
    (m : Filled A ∪ trace A ⊆ V) (u : ContDiffOn ℝ 1 F V) (v : ContDiffOn ℝ 1 G V) :
    MixedGreen A F G := by
  have k : ContDiffOn ℝ 1 (conj ∘ G) V := conjCLE.contDiff.comp_contDiffOn v
  have e : EqOn (Dbar (conj ∘ G)) (fun z => conj (Dz G z)) (Filled A) :=
    fun z hz => (conjugateExchange ((v.differentiableOn one_ne_zero z (m (.inl hz))).differentiableAt
      (o.mem_nhds (m (.inl hz))))).1.symm
  rw [MixedGreen,MixedAlong,h V F o m u,h V _ o m k,
    setIntegral_congr_fun (filledOpen a).measurableSet e,integral_conj,
    integral_sub (partialIntegrable a o m v).1 (partialIntegrable a o m u).2]
  simp [map_ofNat]; ring

end

section
open Complex Set Filter MeasureTheory Metric Bornology PlaneMaps PlaneCalculus PlanePaths
open scoped Real
open scoped Topology ComplexConjugate
variable {U V S : Set ℂ} {A : List (ℤ × Track univ)} {p : ℂ} {f : ℂ → ℂ}

def JordanTrace (S : Set ℂ) :=
  ∃ γ : ℝ → ℂ, ∃ a b, SimpleLoop γ a b ∧ γ '' Icc a b = S

def Framed (U : Set ℂ) :=
  ∃ B : Finset (Set ℂ), (∀ S ∈ B, JordanTrace S) ∧
    (∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T) ∧ frontier U = ⋃ S ∈ B, S

def PiecewiseBoundary (U : Set ℂ) :=
  IsBounded U ∧ IsOpen U ∧ Framed U ∧ frontier U ⊆ closure (closure U)ᶜ

def JordanInterior (S T : Set ℂ) :=
  (∃ z ∈ Sᶜ, T = connectedComponentIn Sᶜ z) ∧ IsBounded T

abbrev JordanExterior := Exterior

def OrientedBoundary (U : Set ℂ) (A : List (ℤ × Track univ)) :=
  Cycle A ∧ trace A = frontier U ∧ (∀ z ∈ U, Winding A z = 1) ∧
    ∀ z ∉ closure U, Winding A z = 0

lemma filledOfBoundary (o : IsOpen U) (h : OrientedBoundary U A) :
    UnitCycle A ∧ Filled A = U := by
  have e : trace A = closure U \ U := by rw [h.2.1,frontier,o.interior_eq]
  have k (z) (hz : z ∉ trace A) (j : z ∉ U) : Winding A z = 0 :=
    h.2.2.2 z (fun w => hz (e.symm ▸ (show z ∈ closure U \ U from ⟨w,j⟩)))
  refine ⟨⟨h.1,fun z hz => (em (z ∈ U)).elim (fun t => .inr (h.2.2.1 z t))
    (fun j => .inl (k z hz j))⟩,?_⟩
  ext z
  exact ⟨fun hz => by_contra fun j => zero_ne_one ((k z hz.1 j).symm.trans hz.2),
    fun hz => ⟨by rw [e]; exact fun m => m.2 hz,h.2.2.1 z hz⟩⟩

end

section
open Complex Set Metric Filter PlanePaths
open scoped Real
open scoped Topology
variable {a b : ℝ} {γ : ℝ → ℂ}

lemma expSlit {x : ℝ} (l : -π < x) (u : x < π) : exp (x*I) ∈ Slit := by
  have e := log_exp (x := x*I) (by simpa using l) (by simpa using u.le)
  have m := congrArg Complex.im e
  simp at m
  rw [log_im] at m
  exact mem_slitPlane_iff_arg.mpr ⟨by simpa using (show arg (exp (x*I)) ≠ π by
    linarith),exp_ne_zero _⟩

end

end Lebl.BasicAnalysis2.Background.PlaneCycles
