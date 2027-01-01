import Lebl.BasicAnalysis2.Background.Wirtinger
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.TietzeExtension

/-! Supporting results for this book, which imports nothing from the source. The proofs were
carried over from Lebl.GuideToCultivatingComplexAnalysis, modules Chapter03.Paths,
Chapter03.Changes, Chapter03.Chains, Chapter03.Triangles, Chapter03.Cauchy. -/

noncomputable section
namespace Lebl.BasicAnalysis2.Background.PlanePaths

section
open Complex Filter Set MeasureTheory PlaneMaps
open scoped Topology ComplexConjugate
variable {a b c d : ℝ} {γ α : ℝ → ℂ} {f g : ℂ → ℂ} {U : Set ℂ} {reg : Bool}

inductive Pieces (reg : Bool) (γ : ℝ → ℂ) : ℝ → ℝ → Prop
  | arc {a b : ℝ} (lt : a < b) (v : ℝ → ℂ)
      (cont : ContinuousOn γ (Icc a b)) (cv : ContinuousOn v (Icc a b))
      (D : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
      (nz : reg = true → ∀ t ∈ Icc a b, v t ≠ 0) : Pieces reg γ a b
  | join {a b c : ℝ} : Pieces reg γ a b → Pieces reg γ b c → Pieces reg γ a c

def RegularPath (γ : ℝ → ℂ) (a b : ℝ) := Pieces true γ a b

def ClosedPath (γ : ℝ → ℂ) (a b : ℝ) := RegularPath γ a b ∧ γ a = γ b

def SimpleLoop (γ : ℝ → ℂ) (a b : ℝ) := ClosedPath γ a b ∧ InjOn γ (Ioc a b)

theorem Pieces.lt (h : Pieces reg γ a b) : a < b := by
  induction h with
  | arc lt => exact lt
  | join _ _ l r => exact l.trans r

theorem continuousAcrossCorners (h : Pieces reg γ a b) : ContinuousOn γ (Icc a b) := by
  induction h with
  | arc _ _ k => exact k
  | @join a b c p q l r =>
    rw [← Icc_union_Icc_eq_Icc p.lt.le q.lt.le]
    exact l.union_of_isClosed r isClosed_Icc isClosed_Icc

theorem Pieces.congr (h : Pieces reg γ a b) (e : EqOn γ α (Icc a b)) : Pieces reg α a b := by
  induction h with
  | arc lt v k u D nz =>
    refine .arc lt v (k.congr e.symm) u (fun t ht => (D t ht).congr_of_eventuallyEq ?_) nz
    exact (eventually_mem_set.mpr (Ioo_mem_nhds ht.1 ht.2)).mono fun x hx => (e (Ioo_subset_Icc_self hx)).symm
  | join p q l r =>
    exact .join (l (e.mono (Icc_subset_Icc le_rfl q.lt.le)))
      (r (e.mono (Icc_subset_Icc p.lt.le le_rfl)))

def Line (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in a..b, f (γ t) * deriv γ t

theorem Pieces.integrable (h : Pieces reg γ a b) {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → ℂ → E) (k : ∀ x y v, Icc x y ⊆ Icc a b → ContinuousOn v (Icc x y) →
      ContinuousOn (fun t => F t (v t)) (Icc x y)) :
    IntervalIntegrable (fun t => F t (deriv γ t)) volume a b := by
  induction h with
  | @arc a b lt v _ cv D =>
    have w : ContinuousOn (fun t => F t (v t)) (uIcc a b) := by
      rw [uIcc_of_le lt.le]; exact k a b v Subset.rfl cv
    apply w.intervalIntegrable.congr_uIoo
    rw [uIoo_of_le lt.le]
    exact fun t ht => congrArg (F t) (D t ht).deriv.symm
  | join p q l r =>
    exact (l fun x y v s => k x y v (s.trans (Icc_subset_Icc le_rfl q.lt.le))).trans
      (r fun x y v s => k x y v (s.trans (Icc_subset_Icc p.lt.le le_rfl)))

theorem Pieces.int (h : Pieces reg γ a b) (k : ContinuousOn f (γ '' Icc a b)) :
    IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b :=
  h.integrable (fun t v => f (γ t) * v) fun _ _ _ s cv =>
    ((k.comp (continuousAcrossCorners h) (mapsTo_image _ _)).mono s).mul cv

def Length (γ : ℝ → ℂ) (a b : ℝ) := ∫ t in a..b, ‖deriv γ t‖

theorem pathTriangleAndML (h : Pieces reg γ a b) (k : ContinuousOn f (γ '' Icc a b)) :
    ‖Line γ a b f‖ ≤ (∫ t in a..b, ‖f (γ t)‖ * ‖deriv γ t‖) ∧
    ∀ M : ℝ, (∀ z ∈ γ '' Icc a b, ‖f z‖ ≤ M) → ‖Line γ a b f‖ ≤ M * Length γ a b := by
  have e : ‖Line γ a b f‖ ≤ (∫ t in a..b, ‖f (γ t)‖ * ‖deriv γ t‖) := by
    simpa only [norm_mul] using! intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => f (γ t) * deriv γ t) (μ := volume) h.lt.le
  refine ⟨e, fun M m => e.trans ?_⟩
  unfold Length
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h.lt.le
    (h.integrable (fun t v => ‖f (γ t)‖ * ‖v‖) (fun _ _ _ s cv =>
      ((k.comp (continuousAcrossCorners h) (mapsTo_image _ _)).mono s).norm.mul cv.norm))
    (h.integrable (fun _ v => M * ‖v‖) (fun _ _ _ _ cv => continuousOn_const.mul cv.norm))
  exact fun t ht => mul_le_mul_of_nonneg_right (m _ ⟨t,ht,rfl⟩) (norm_nonneg _)

end

section
open Complex Filter Set Function MeasureTheory PlaneMaps PlaneCalculus
open scoped Topology ComplexConjugate
variable {a b c d s t : ℝ} {γ α : ℝ → ℂ} {f g F : ℂ → ℂ} {U : Set ℂ}

def Primitive (F f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ z ∈ U, HasDerivAt F (f z) z

theorem endpointFormula {r : Bool} (h : Pieces r γ a b) (m : MapsTo γ (Icc a b) U)
    (k : ContinuousOn f U) (p : Primitive F f U) :
    Line γ a b f = F (γ b) - F (γ a) := by
  have cf : ContinuousOn F U := fun z hz => (p z hz).continuousAt.continuousWithinAt
  unfold Line
  induction h with
  | arc lt v c cv D nz =>
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le lt.le (cf.comp c m) ?_
      (Pieces.int (.arc lt v c cv D nz) (k.mono m.image_subset))
    intro t ht
    rw [(D t ht).deriv]
    simpa [smul_eq_mul, mul_comm] using (p _ (m (Ioo_subset_Icc_self ht))).scomp t (D t ht)
  | join P Q l r =>
    have u := m.mono_left (Icc_subset_Icc le_rfl Q.lt.le)
    have w := m.mono_left (Icc_subset_Icc P.lt.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals (P.int (k.mono u.image_subset))
      (Q.int (k.mono w.image_subset)), l u, r w]; abel

theorem Pieces.sub {r : Bool} (h : Pieces r γ a b) (l : a ≤ s) (e : s < t) (u : t ≤ b) :
    Pieces r γ s t := by
  induction h generalizing s t with
  | arc _ v c cv D nz =>
    exact .arc e v (c.mono (Icc_subset_Icc l u)) (cv.mono (Icc_subset_Icc l u))
      (fun _ ht => D _ (Ioo_subset_Ioo l u ht)) (fun hr _ ht => nz hr _ (Icc_subset_Icc l u ht))
  | @join a b c P Q L R =>
    rcases le_or_gt t b with x|x
    · exact L l e x
    rcases le_or_gt b s with y|y
    · exact R y e u
    exact (L l y le_rfl).join (R le_rfl x u)

theorem lineSplit (h : RegularPath γ a b) (hf : ContinuousOn f (γ '' Icc a b))
    {x y z : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    Line γ x y f + Line γ y z f = Line γ x z f := by
  have j := Pieces.int h hf
  exact intervalIntegral.integral_add_adjacent_intervals
    (j.mono_set (by rw [uIcc_of_le (Pieces.lt h).le]; exact uIcc_subset_Icc hx hy))
    (j.mono_set (by rw [uIcc_of_le (Pieces.lt h).le]; exact uIcc_subset_Icc hy hz))

end

section
open Complex Set MeasureTheory PlaneMaps PlaneCalculus
open scoped ENNReal Topology
variable {a b c : ℝ} {γ α : ℝ → ℂ} {U : Set ℂ} {f g F : ℂ → ℂ}

structure Track (U : Set ℂ) where
  start : ℝ
  stop : ℝ
  curve : ℝ → ℂ
  path : RegularPath curve start stop
  inside : MapsTo curve (Icc start stop) U

def Track.trace (p : Track U) := p.curve '' Icc p.start p.stop

def Track.run (p : Track U) := Line p.curve p.start p.stop

def Track.closed (p : Track U) := p.curve p.start = p.curve p.stop
variable {A B : List (ℤ × Track U)}

def Along (A : List (ℤ × Track U)) (f : ℂ → ℂ) :=
  (A.map fun w => (w.1 : ℂ) * w.2.run f).sum

def SameChain (A B : List (ℤ × Track U)) :=
  ∀ f : ℂ → ℂ, ContinuousOn f U → Along A f = Along B f

theorem emptyChain (f : ℂ → ℂ) : Along ([] : List (ℤ × Track U)) f = 0 := rfl

def trace (A : List (ℤ × Track U)) := ⋃ w ∈ A, w.2.trace

theorem traceCompact (A : List (ℤ × Track U)) : IsCompact (trace A) :=
  A.finite_toSet.isCompact_biUnion fun w _ =>
    isCompact_Icc.image_of_continuousOn (continuousAcrossCorners w.2.path)

theorem alongCongr (e : EqOn g f (trace A)) : Along A g = Along A f := by
  unfold Along
  congr 1
  apply List.map_congr_left
  intro w hw
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (Pieces.lt w.2.path).le]
  intro t ht
  exact congrArg (· * deriv w.2.curve t)
    (e (mem_iUnion₂.mpr ⟨w,hw,t,ht,rfl⟩))

def splice (γ α : ℝ → ℂ) (b t : ℝ) := if t ≤ b then γ t else α t

private theorem congrLine (e : EqOn γ α (Icc a b)) (lt : a < b) :
    Line γ a b f = Line α a b f := by
  apply intervalIntegral.integral_congr_Ioo_of_le lt.le
  intro t ht
  have k : γ =ᶠ[nhds t] α :=
    (Filter.eventually_mem_set.mpr (Ioo_mem_nhds ht.1 ht.2)).mono fun _ hx => e (Ioo_subset_Icc_self hx)
  dsimp only
  rw [k.eq_of_nhds,k.deriv_eq]

theorem glueAdjacentPaths (h : RegularPath γ a b) (k : RegularPath α b c) (e : γ b = α b) :
    RegularPath (splice γ α b) a c ∧
    ∀ f : ℂ → ℂ, ContinuousOn f (splice γ α b '' Icc a c) →
      Line (splice γ α b) a c f = Line γ a b f + Line α b c f := by
  have l : EqOn (splice γ α b) γ (Icc a b) := fun t ht => if_pos ht.2
  have r : EqOn (splice γ α b) α (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with E|E
    · subst t; simp [splice,e]
    exact if_neg E.not_ge
  have p := (Pieces.congr h l.symm).join (Pieces.congr k r.symm)
  refine ⟨p,fun f hf => ?_⟩
  rw [← congrLine l (Pieces.lt h),← congrLine r (Pieces.lt k)]
  exact (lineSplit p hf (left_mem_Icc.mpr p.lt.le) ⟨(Pieces.lt h).le,(Pieces.lt k).le⟩
    (right_mem_Icc.mpr p.lt.le)).symm

def weight (A : List (ℤ × Track U)) (f : ℂ → ℝ) :=
  (A.map fun w => |(w.1 : ℝ)| *
    ∫ t in w.2.start..w.2.stop, f (w.2.curve t) * ‖deriv w.2.curve t‖).sum

theorem chainTriangleAndML (k : ContinuousOn f (trace A)) :
    ‖Along A f‖ ≤ weight A (fun z => ‖f z‖) ∧
    ∀ M : ℝ, (∀ z ∈ trace A, ‖f z‖ ≤ M) → ‖Along A f‖ ≤ M * weight A (fun _ => 1) := by
  induction A with
  | nil => simp [Along,weight]
  | cons w A ih =>
    have l : w.2.trace ⊆ trace (w::A) := fun _ hx => mem_iUnion₂.mpr ⟨w,by simp,hx⟩
    have r : trace A ⊆ trace (w::A) := by
      intro z hz
      obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨i,List.mem_cons_of_mem _ hi,hz⟩
    have j := pathTriangleAndML w.2.path (k.mono l)
    specialize ih (k.mono r)
    have eq : Along (w::A) f = (w.1 : ℂ)*w.2.run f + Along A f := rfl
    rw [eq]
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_intCast]
      exact add_le_add (mul_le_mul_of_nonneg_left j.1 (abs_nonneg _)) ih.1
    · intro M h
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_intCast]
      have B := add_le_add (mul_le_mul_of_nonneg_left (j.2 M (fun z hz => h z (l hz)))
        (abs_nonneg (w.1 : ℝ))) (ih.2 M (fun z hz => h z (r hz)))
      exact B.trans_eq (by simp [weight,Length]; ring)

def Cycle (A : List (ℤ × Track U)) :=
  ∃ B : List (ℤ × Track U), SameChain A B ∧ ∀ w ∈ B, w.2.closed

theorem exactCycleVanishes (h : Cycle A) (k : ContinuousOn f U) (p : Primitive F f U) :
    Along A f = 0 := by
  obtain ⟨B,e,c⟩ := h
  rw [e f k]
  clear e
  induction B with
  | nil => rfl
  | cons w B ih =>
    have r : w.2.curve w.2.start = w.2.curve w.2.stop := c w (by simp)
    change (w.1 : ℂ) * Line w.2.curve w.2.start w.2.stop f + Along B f = 0
    rw [endpointFormula w.2.path w.2.inside k p,r,sub_self,mul_zero,zero_add]
    exact ih fun i hi => c i (by simp [hi])

end

section
open Complex Filter Set Metric MeasureTheory PlaneCalculus
open scoped ComplexConjugate Topology
variable {U : Set ℂ} {x y z p : ℂ} {f : ℂ → ℂ}

def StarLike (U : Set ℂ) := ∃ p ∈ U, StarConvex ℝ p U

end

section
open Complex Set Filter Metric MeasureTheory PlaneCalculus
open scoped Real
open scoped Topology ComplexConjugate Interval ENNReal
variable {U : Set ℂ} {p z w : ℂ} {r R : ℝ} {f : ℂ → ℂ}

def τ : ℂ := 2*π*I

lemma tau_ne : τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

end

end Lebl.BasicAnalysis2.Background.PlanePaths
