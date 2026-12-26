import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Components
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.PiecewiseIntegral
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Differentiation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set MeasureTheory Chapter01
open scoped Topology ComplexConjugate

variable {a b c d : ℝ} {γ α : ℝ → ℂ} {f g : ℂ → ℂ} {U : Set ℂ} {reg : Bool}

-- A binary subdivision, with an independent continuous velocity on each closed piece.
inductive Pieces (reg : Bool) (γ : ℝ → ℂ) : ℝ → ℝ → Prop
  | arc {a b : ℝ} (lt : a < b) (v : ℝ → ℂ)
      (cont : ContinuousOn γ (Icc a b)) (cv : ContinuousOn v (Icc a b))
      (D : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
      (nz : reg = true → ∀ t ∈ Icc a b, v t ≠ 0) : Pieces reg γ a b
  | join {a b c : ℝ} : Pieces reg γ a b → Pieces reg γ b c → Pieces reg γ a c

def definition_3_1_1 (γ : ℝ → ℂ) (a b : ℝ) := Pieces true γ a b
abbrev RegularPath := definition_3_1_1

def p052_l10 (γ : ℝ → ℂ) (a b : ℝ) := RegularPath γ a b ∧ γ a = γ b
abbrev ClosedPath := p052_l10

def p052_l11 (γ : ℝ → ℂ) (a b : ℝ) := ClosedPath γ a b ∧ InjOn γ (Ioc a b)
abbrev SimpleLoop := p052_l11

def p052_l30 (γ : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) :=
  RegularPath γ a b ∧ MapsTo γ (Icc a b) U
abbrev PathIn := p052_l30

theorem Pieces.lt (h : Pieces reg γ a b) : a < b := by
  induction h with
  | arc lt => exact lt
  | join _ _ l r => exact l.trans r

theorem p052_l28 (h : Pieces reg γ a b) : ContinuousOn γ (Icc a b) := by
  induction h with
  | arc _ _ k => exact k
  | @join a b c p q l r =>
    rw [← Icc_union_Icc_eq_Icc p.lt.le q.lt.le]
    exact l.union_of_isClosed r isClosed_Icc isClosed_Icc
abbrev ContinuousAcrossCorners := @p052_l28

theorem Pieces.congr (h : Pieces reg γ a b) (e : EqOn γ α (Icc a b)) : Pieces reg α a b := by
  induction h with
  | arc lt v k u D nz =>
    refine .arc lt v (k.congr e.symm) u (fun t ht => (D t ht).congr_of_eventuallyEq ?_) nz
    exact (eventually_mem_set.mpr (Ioo_mem_nhds ht.1 ht.2)).mono fun x hx => (e (Ioo_subset_Icc_self hx)).symm
  | join p q l r =>
    exact .join (l (e.mono (Icc_subset_Icc le_rfl q.lt.le)))
      (r (e.mono (Icc_subset_Icc p.lt.le le_rfl)))

def square (t : ℝ) : ℂ :=
  if t ≤ 1 then t else if t ≤ 2 then 1 + I * (t - 1 : ℂ)
  else if t ≤ 3 then 3 - (t : ℂ) + I else I * (4 - (t : ℂ))

private theorem straight {v : ℂ} (lt : a < b) (nv : v ≠ 0)
    (D : ∀ t, HasDerivAt γ v t) : RegularPath γ a b :=
  .arc lt (fun _ => v) (continuous_iff_continuousAt.mpr
    (fun t => (D t).continuousAt)).continuousOn continuousOn_const (fun t _ => D t)
    (fun _ _ _ => nv)

theorem example_3_1_2 : SimpleLoop square 0 4 := by
  have h₁ : Pieces true square 0 1 := by
    refine Pieces.congr (straight (γ := fun t => t) (by norm_num) one_ne_zero
      (fun t => by simpa using (hasDerivAt_id' t).ofReal_comp)) ?_
    exact fun t ht => by simp [square, ht.2]
  have h₂ : Pieces true square 1 2 := by
    refine Pieces.congr (straight (γ := fun t => 1 + I * ((t : ℂ) - 1))
      (by norm_num) I_ne_zero (fun t => by
        simpa using ((((hasDerivAt_id' t).ofReal_comp.sub_const 1).const_mul I).const_add 1))) ?_
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · simp [← h, square]
    simp [square, ht.2, h.not_ge]
  have h₃ : Pieces true square 2 3 := by
    refine Pieces.congr (straight (γ := fun t => 3 - (t : ℂ) + I)
      (by norm_num) (neg_ne_zero.mpr one_ne_zero) (fun t => by
        simpa using (((hasDerivAt_id' t).ofReal_comp.const_sub 3).add_const I))) ?_
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · norm_num [← h, square]
    simp [square, ht.2, h.not_ge, show ¬ t ≤ 1 by linarith]
  have h₄ : Pieces true square 3 4 := by
    refine Pieces.congr (straight (γ := fun t => I * (4 - (t : ℂ)))
      (by norm_num) (neg_ne_zero.mpr I_ne_zero) (fun t => by
        simpa using (((hasDerivAt_id' t).ofReal_comp.const_sub 4).const_mul I))) ?_
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · norm_num [← h, square]
    simp [square, h.not_ge, show ¬ t ≤ 1 by linarith, show ¬ t ≤ 2 by linarith]
  refine ⟨⟨h₁.join (h₂.join (h₃.join h₄)), by norm_num [square]⟩, ?_⟩
  rintro s ⟨hs,hs'⟩ t ⟨ht,ht'⟩ e
  unfold square at e
  split_ifs at e <;> have r := congrArg Complex.re e <;> have i := congrArg Complex.im e <;>
    simp at r i <;> linarith
abbrev SquareCircuit := example_3_1_2

def definition_3_1_3 (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in a..b, f (γ t) * deriv γ t
abbrev Line := definition_3_1_3

private theorem riOfPieces (h : Pieces reg γ a b) (F : ℝ → ℂ → ℝ)
    (k : ∀ x y v, Icc x y ⊆ Icc a b → ContinuousOn v (Icc x y) →
      ContinuousOn (fun t => F t (v t)) (Icc x y)) :
    Riemann.Integrable (fun t => F t (deriv γ t)) a b ∧
      IntervalIntegrable (fun t => F t (deriv γ t)) volume a b := by
  induction h with
  | @arc a b lt v _ cv D =>
    have w := k a b v Subset.rfl cv
    have e : EqOn (fun t => F t (v t)) (fun t => F t (deriv γ t)) (Ioo a b) :=
      fun t ht => congrArg (F t) (D t ht).deriv.symm
    exact ⟨Riemann.integrableOfExtension lt.le w e.symm,
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le lt.le]; exact w)).congr_uIoo
        (by rw [uIoo_of_le lt.le]; exact e)⟩
  | join p q l r =>
    specialize l fun x y v s => k x y v (s.trans (Icc_subset_Icc le_rfl q.lt.le))
    specialize r fun x y v s => k x y v (s.trans (Icc_subset_Icc p.lt.le le_rfl))
    exact ⟨l.1.join r.1, l.2.trans r.2⟩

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
    ((k.comp (p052_l28 h) (mapsTo_image _ _)).mono s).mul cv

/-- On each piece use the continuous velocity, assigning the actual
integrand separately at its endpoints. The Darboux bounds give Riemann
integrability before comparing with the interval integral. -/
theorem p053_l45 (h : Pieces reg γ a b) (k : ContinuousOn f (γ '' Icc a b)) :
    ComplexRI (fun t => f (γ t) * deriv γ t) a b ∧
    ComplexIntegral (fun t => f (γ t) * deriv γ t) a b = Line γ a b f := by
  have w := k.comp (p052_l28 h) (mapsTo_image _ _)
  have r := riOfPieces h (fun t v => (f (γ t) * v).re)
    (fun _ _ _ s cv => continuous_re.comp_continuousOn ((w.mono s).mul cv))
  have i := riOfPieces h (fun t v => (f (γ t) * v).im)
    (fun _ _ _ s cv => continuous_im.comp_continuousOn ((w.mono s).mul cv))
  refine ⟨⟨r.1, i.1⟩, ?_⟩
  unfold ComplexIntegral Chapter01.p012_l29 Riemann.integral Riemann.pair Line definition_3_1_3
  rw [Riemann.area_eq_intervalIntegral r.1 r.2, Riemann.area_eq_intervalIntegral i.1 i.2,
    mul_comm I]
  have er := Complex.reCLM.intervalIntegral_comp_comm (h.int k)
  have ei := Complex.imCLM.intervalIntegral_comp_comm (h.int k)
  simp only [Complex.reCLM_apply] at er
  simp only [Complex.imCLM_apply] at ei
  rw [er,ei,Complex.re_add_im]
abbrev RiemannLineBridge := @p053_l45

theorem p054_l49 : Line γ a b f = ∫ t in a..b,
    f (γ t) * (deriv γ t).re + I * f (γ t) * (deriv γ t).im := by
  apply intervalIntegral.integral_congr
  intro t _
  calc
    _ = f (γ t) * (((deriv γ t).re : ℂ) + (deriv γ t).im * I) := by rw [re_add_im]
    _ = _ := by ring
abbrev CartesianLineElement := @p054_l49

theorem exercise_3_1_4 (h : Pieces reg γ a b) (p : ContinuousOn f (γ '' Icc a b))
    (q : ContinuousOn g (γ '' Icc a b)) :
    ∃ F G : ℂ → ℂ, ContinuousOn F (γ '' Icc a b) ∧ ContinuousOn G (γ '' Icc a b) ∧
      (∀ z v : ℂ, f z * v.re + g z * v.im = F z * v + G z * conj v) ∧
      (∫ t in a..b, f (γ t) * (deriv γ t).re + g (γ t) * (deriv γ t).im) =
        Line γ a b F + conj (Line γ a b (fun z => conj (G z))) := by
  let F := fun z => (f z - I * g z) / 2
  let G := fun z => (f z + I * g z) / 2
  have cf : ContinuousOn F (γ '' Icc a b) := (p.sub (continuousOn_const.mul q)).div_const _
  have cg : ContinuousOn G (γ '' Icc a b) := (p.add (continuousOn_const.mul q)).div_const _
  have key : ∀ z v : ℂ, f z * v.re + g z * v.im = F z * v + G z * conj v := by
    intro z v; dsimp [F,G]; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring
  refine ⟨F,G,cf,cg,key,?_⟩
  have j := h.int (continuous_conj.comp_continuousOn cg)
  unfold Line definition_3_1_3
  have jc : IntervalIntegrable (fun t => conj (conj (G (γ t)) * deriv γ t)) volume a b :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp j.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp j.2⟩
  rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_add (h.int cf) jc]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [key, map_mul, starRingEnd_self_apply]
abbrev SplitRealOneForm := @exercise_3_1_4

theorem p055_l21 {u v : ℝ → ℝ} {w : ℝ → ℂ} (lt : c < d)
    (cu : ContinuousOn u (Icc c d)) (cv : ContinuousOn v (Icc c d))
    (du : ∀ t ∈ Ioo c d, HasDerivAt u (v t) t)
    (cg : ContinuousOn γ (u '' Icc c d)) (cw : ContinuousOn w (u '' Icc c d))
    (dg : ∀ t ∈ Ioo c d, HasDerivAt γ (w (u t)) (u t))
    (k : ContinuousOn f (γ '' (u '' Icc c d)))
    (onto : u '' Icc c d = uIcc (u c) (u d))
    (D : ∀ t ∈ uIoo (u c) (u d), HasDerivAt γ (w t) t) :
    Line (γ ∘ u) c d f = Line γ (u c) (u d) f := by
  let F := fun t => f (γ t) * w t
  have j : ContinuousOn F (u '' Icc c d) := (k.comp cg (mapsTo_image _ _)).mul cw
  revert cu cv j
  rw [← uIcc_of_le lt.le]
  intro cu cv j
  refine Eq.trans ?_ ((intervalIntegral.integral_deriv_smul_comp'' cu ?_ cv j).trans ?_)
  · apply intervalIntegral.integral_congr_Ioo_of_le lt.le
    intro t ht
    simp [F, ((dg t ht).scomp t (du t ht)).deriv, real_smul, mul_left_comm, mul_assoc]
  · simp only [min_eq_left lt.le, max_eq_right lt.le]
    exact fun t ht => (du t ht).hasDerivWithinAt
  · exact intervalIntegral.integral_congr_uIoo fun t ht =>
      congrArg (f (γ t) * ·) (D t ht).deriv.symm
abbrev OrientedSmoothSubstitution := @p055_l21

theorem p055_l50 : Line γ b a f = -Line γ a b f :=
  intervalIntegral.integral_symm _ _
abbrev IntegralOrientationSign := @p055_l50

theorem proposition_3_1_7 (h : RegularPath γ a b) {V : Set ℂ}
    (hv : IsOpen V) (hu : IsOpen U) (m : MapsTo γ (Icc a b) V)
    (k : Chapter02.Holomorphic g V) (j : ContinuousOn (deriv g) V)
    (l : MapsTo g V U) (p : ContinuousOn f U) :
    Pieces false (g ∘ γ) a b ∧ MapsTo (g ∘ γ) (Icc a b) U ∧
      Line γ a b (fun z => f (g z) * deriv g z) = Line (g ∘ γ) a b f ∧
      ((∀ t ∈ Icc a b, deriv g (γ t) ≠ 0) → RegularPath (g ∘ γ) a b) := by
  have cg := ((Chapter02.p027_l15 hv).mp k).continuousOn
  have pull : ContinuousOn (fun z => f (g z) * deriv g z) V := (p.comp cg l).mul j
  suffices S : ∀ r : Bool, (r = true → ∀ t ∈ Icc a b, deriv g (γ t) ≠ 0) →
      Pieces r (g ∘ γ) a b ∧ Line γ a b (fun z => f (g z) * deriv g z) = Line (g ∘ γ) a b f by
    obtain ⟨s,e⟩ := S false (by simp)
    exact ⟨s, l.comp m, e, fun n => (S true (fun _ => n)).1⟩
  intro r nr
  unfold RegularPath definition_3_1_1 at h
  induction h with
  | @arc a b lt v c cv D nz =>
    have H : ∀ t ∈ Ioo a b, HasDerivAt (g ∘ γ) (deriv g (γ t) * v t) t := by
      intro t ht
      simpa [smul_eq_mul, mul_comm] using
        (k _ (m (Ioo_subset_Icc_self ht))).hasDerivAt.scomp t (D t ht)
    refine ⟨.arc lt _ (cg.comp c m) ((j.comp c m).mul cv) H (fun hr t ht =>
      mul_ne_zero (nr hr t ht) (nz rfl t ht)), ?_⟩
    apply intervalIntegral.integral_congr_Ioo_of_le lt.le
    intro t ht
    simp [(D t ht).deriv, (H t ht).deriv, mul_assoc]
  | @join a b c P Q L R =>
    have s := Icc_subset_Icc (le_refl a) Q.lt.le
    have t := Icc_subset_Icc P.lt.le (le_refl c)
    obtain ⟨u,e⟩ := L (m.mono_left s) (fun hr _ h => nr hr _ (s h))
    obtain ⟨w,d⟩ := R (m.mono_left t) (fun hr _ h => nr hr _ (t h))
    refine ⟨u.join w, ?_⟩
    unfold Line definition_3_1_3 at *
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (P.int (pull.mono (m.mono_left s).image_subset))
      (Q.int (pull.mono (m.mono_left t).image_subset)),
      ← intervalIntegral.integral_add_adjacent_intervals
      (u.int (p.mono (l.comp (m.mono_left s)).image_subset))
      (w.int (p.mono (l.comp (m.mono_left t)).image_subset)), e,d]
abbrev HolomorphicSubstitution := @proposition_3_1_7

def p057_l62 (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) :=
  ∫ t in a..b, f (γ t) * ‖deriv γ t‖
abbrev ArcIntegral := p057_l62

def p057_l93 (γ : ℝ → ℂ) (a b : ℝ) := ∫ t in a..b, ‖deriv γ t‖
abbrev Length := p057_l93

theorem proposition_3_1_8 (h : Pieces reg γ a b) (k : ContinuousOn f (γ '' Icc a b)) :
    ‖Line γ a b f‖ ≤ (∫ t in a..b, ‖f (γ t)‖ * ‖deriv γ t‖) ∧
    ∀ M : ℝ, (∀ z ∈ γ '' Icc a b, ‖f z‖ ≤ M) → ‖Line γ a b f‖ ≤ M * Length γ a b := by
  have e : ‖Line γ a b f‖ ≤ (∫ t in a..b, ‖f (γ t)‖ * ‖deriv γ t‖) := by
    simpa only [norm_mul] using! intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => f (γ t) * deriv γ t) (μ := volume) h.lt.le
  refine ⟨e, fun M m => e.trans ?_⟩
  unfold Length p057_l93
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h.lt.le
    (h.integrable (fun t v => ‖f (γ t)‖ * ‖v‖) (fun _ _ _ s cv =>
      ((k.comp (p052_l28 h) (mapsTo_image _ _)).mono s).norm.mul cv.norm))
    (h.integrable (fun _ v => M * ‖v‖) (fun _ _ _ _ cv => continuousOn_const.mul cv.norm))
  exact fun t ht => mul_le_mul_of_nonneg_right (m _ ⟨t,ht,rfl⟩) (norm_nonneg _)
abbrev PathTriangleAndML := @proposition_3_1_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
