import Lebl.BasicAnalysis2.Chapter10.StripIntegral
import Lebl.BasicAnalysis2.Chapter10.Vortex

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Lebl.BasicAnalysis1.Chapter05 Chapter08 Chapter09
open scoped Matrix Classical

structure Profile where
  a : ℝ
  b : ℝ
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  ordered : a < b
  lowerCont : ContinuousOn lo (Icc a b)
  upperCont : ContinuousOn hi (Icc a b)
  gap : ∀ x ∈ Ioo a b, lo x < hi x

abbrev Profile.region (A : Profile) := Strip A.a A.b A.lo A.hi
abbrev Profile.bottom (A : Profile) (F : Plane → ℝ) := fun x => F ![x,A.lo x]
abbrev Profile.top (A : Profile) (F : Plane → ℝ) := fun x => F ![x,A.hi x]

-- Only derivatives in the direction of integration are needed here.
structure FiberData (A : Profile) (F D : Plane → ℝ) : Prop where
  bound : Limited A.region D
  continuous : ContinuousOn D A.region
  lower : ContinuousOn (A.bottom F) (Icc A.a A.b)
  upper : ContinuousOn (A.top F) (Icc A.a A.b)
  sections : ∀ x ∈ Ioo A.a A.b, ContinuousOn (fun y => F ![x,y]) (Icc (A.lo x) (A.hi x))
  sectionDeriv : ∀ x ∈ Ioo A.a A.b, ∀ y ∈ Ioo (A.lo x) (A.hi x),
    HasDerivAt (fun t => F ![x,t]) (D ![x,y]) y

variable {A B : Profile} {P Q D E' : Plane → ℝ}

private lemma Profile.closedSection (A : Profile) {x : ℝ} (hx : x ∈ Ioo A.a A.b) :
    MapsTo (fun y => (![x,y] : Plane)) (Icc (A.lo x) (A.hi x)) (closure A.region) := by
  have h : MapsTo (fun y => (![x,y] : Plane)) (Ioo (A.lo x) (A.hi x)) A.region :=
    fun _ hy => ⟨hx,hy⟩
  rw [← closure_Ioo (A.gap _ hx).ne]
  apply h.closure_of_continuousOn
  apply continuousOn_pi.mpr
  intro i; fin_cases i <;> simp <;> fun_prop

private lemma Profile.closedGraph (A : Profile) (f : ℝ → ℝ)
    (c : ContinuousOn f (Icc A.a A.b)) (h : ∀ x ∈ Ioo A.a A.b, f x ∈ Icc (A.lo x) (A.hi x)) :
    ContinuousOn (fun t => (![t,f t] : Plane)) (Icc A.a A.b) ∧
      MapsTo (fun t => (![t,f t] : Plane)) (Icc A.a A.b) (closure A.region) := by
  have v : ContinuousOn (fun t => (![t,f t] : Plane)) (Icc A.a A.b) := by
    apply continuousOn_pi.mpr
    intro i; fin_cases i
    · exact continuousOn_id
    exact c
  have k : MapsTo (fun t => (![t,f t] : Plane)) (Ioo A.a A.b) (closure A.region) :=
    fun t ht => A.closedSection ht (h t ht)
  have w := k.closure_of_continuousOn (by rwa [closure_Ioo A.ordered.ne])
  rw [closure_Ioo A.ordered.ne,closure_closure] at w
  exact ⟨v,w⟩

theorem p130_l12 (A : Profile) {U : Set Plane} (o : IsOpen U) (k : closure A.region ⊆ U)
    (d : ContDiffOn ℝ 1 P U) : FiberData A P (fun z => fderiv ℝ P z ![0,1]) := by
  have h : ContinuousOn P (closure A.region) := d.continuousOn.mono k
  have e : ContinuousOn (fun z => fderiv ℝ P z ![0,1]) (closure A.region) :=
    ((d.continuousOn_fderiv_of_isOpen o le_rfl).mono k).clm_apply continuousOn_const
  have c := (boundedJordan (exercise_10_5_3_a A.ordered.le A.lowerCont A.upperCont)).isCompact_closure
  have u := A.closedGraph A.lo A.lowerCont (fun _ hx => left_mem_Icc.mpr (A.gap _ hx).le)
  have v := A.closedGraph A.hi A.upperCont (fun _ hx => right_mem_Icc.mpr (A.gap _ hx).le)
  refine ⟨(theorem_10_1_15 c e).2.1.mono subset_closure,e.mono subset_closure,
    h.comp u.1 u.2,h.comp v.1 v.2,fun x hx => h.comp ?_ (A.closedSection hx),?_⟩
  · apply continuousOn_pi.mpr
    intro i; fin_cases i <;> simp <;> fun_prop
  intro x hx y hy
  have s : ![x,y] ∈ A.region := ⟨hx,hy⟩
  have l : HasDerivAt (fun t => (![x,t] : Plane)) ![0,1] y := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact hasDerivAt_const y x
    exact hasDerivAt_id' y
  exact ((d.contDiffAt (o.mem_nhds (k (subset_closure s)))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt y l
abbrev SmoothFiberData := @p130_l12 -- 130:7-44 A C¹ coefficient on a neighborhood of the closure supplies all vertical trace, boundedness and derivative hypotheses, including continuity at the two base endpoints.

theorem p130_l07 (v : FiberData A P D) :
    OnRegion A.region D ∧ RegionInt A.region D =
      area (A.top P) A.a A.b - area (A.bottom P) A.a A.b := by
  obtain ⟨r,k,i,h⟩ := proposition_10_5_8_corrected A.ordered A.lowerCont A.upperCont
    A.gap v.bound v.continuous
  have w := (lemma_5_2_7 A.ordered.le v.upper).sub (lemma_5_2_7 A.ordered.le v.lower)
  refine ⟨r,h.trans ((exercise_5_2_3 i (g := fun x => A.top P x - A.bottom P x) ?_).2.symm.trans w.2)⟩
  intro x hx
  refine theorem_5_3_1 (v.sections x hx) ?_ (k x hx)
  intro y hy
  rw [FiberExtension,p126_l19,indicator_of_mem (show ![x,y] ∈ A.region from ⟨hx,hy⟩)]
  exact v.sectionDeriv x hx y hy
abbrev VerticalFTC := @p130_l07 -- 130:7-44 The integral of the vertical partial is the top trace integral minus the bottom one; zero padding at endpoints has no effect.

def turnAxes (z : Plane) : Plane := ![z 1,z 0]

lemma transposeRegion {s : Set Plane} (j : Jordan s) (k : Jordan (turnAxes ⁻¹' s))
    (r : OnRegion s Q) (u : OnRegion (turnAxes ⁻¹' s) (Q ∘ turnAxes)) :
    RegionInt s Q = RegionInt (turnAxes ⁻¹' s) (Q ∘ turnAxes) := by
  let e := MeasurableEquiv.arrowCongr' (Equiv.swap (0 : Fin 2) 1) (MeasurableEquiv.refl ℝ)
  have m : MeasurePreserving e := volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  have z : ∀ x, e x = turnAxes x := by
    intro x; ext i; fin_cases i <;> rfl
  rw [regionBridge j r,regionBridge k u,
    ← integral_indicator₀ (nullMeasurableSet_of_null_frontier (nullBoundary j)),
    ← integral_indicator₀ (nullMeasurableSet_of_null_frontier (nullBoundary k)),
    ← m.integral_comp' (s.indicator Q)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases h : turnAxes x ∈ s <;> simp [z,h]

theorem p130_l73 (j : Jordan A.region) (t : turnAxes ⁻¹' A.region = B.region)
    (r : OnRegion A.region E') (u : FiberData B (Q ∘ turnAxes) (E' ∘ turnAxes)) :
    RegionInt A.region E' = area (B.top (Q ∘ turnAxes)) B.a B.b -
      area (B.bottom (Q ∘ turnAxes)) B.a B.b := by
  have k := exercise_10_5_3_a B.ordered.le B.lowerCont B.upperCont
  have b := p130_l07 u
  rw [transposeRegion j (by rw [t]; exact k) r (by rw [t]; exact b.1),t]
  exact b.2
abbrev HorizontalFTC := @p130_l73 -- 130:73-95 Exchanging the axes produces the right trace integral minus the left one.

def p130_l53 (A B : Profile) (P Q : Plane → ℝ) :=
  area (A.bottom P) A.a A.b + area (A.top P) A.b A.a +
    (area (B.top (Q ∘ turnAxes)) B.a B.b + area (B.bottom (Q ∘ turnAxes)) B.b B.a)
abbrev GraphCirculation := p130_l53 -- 130:45-95 The two directed trace differences use increasing bottom and right parameters and decreasing top and left parameters.

theorem p130_l48 {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ)
    (v : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (c : ContinuousOn (fun x => P ![x,f x]) (Icc a b)) :
    Work (fun z => ![P (xy z),0]) (fun x => plane x (f x)) a b =
      area (fun x => P ![x,f x]) a b := by
  apply (exercise_5_2_3 (lemma_5_2_7 h c) (g := Chapter09.pull
    (pairing (fun z => ![P (xy z),0])) (fun x => plane x (f x))) ?_).2
  intro x hx
  have d : HasDerivAt (fun t => plane t (f t)) (plane 1 (deriv f x)) x := by
    rw [← hasDerivWithinAt_univ,vectorWithin]
    intro i; fin_cases i
    · exact (hasDerivAt_id' x).hasDerivWithinAt
    exact (v x hx).hasDerivAt.hasDerivWithinAt
  rw [Chapter09.pull,d.deriv]
  simp [pairing,Fin.sum_univ_two,xy,plane]
abbrev HorizontalGraphWork := @p130_l48 -- 130:45-53 A graph differentiable on the open parameter interval contributes the ordinary trace integral to P dx, with no derivative condition at its endpoints.

theorem p130_l80 {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ)
    (v : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y)
    (c : ContinuousOn (fun y => Q ![f y,y]) (Icc a b)) :
    Work (fun z => ![0,Q (xy z)]) (fun y => plane (f y) y) a b =
      area (fun y => Q ![f y,y]) a b := by
  apply (exercise_5_2_3 (lemma_5_2_7 h c) (g := Chapter09.pull
    (pairing (fun z => ![0,Q (xy z)])) (fun y => plane (f y) y)) ?_).2
  intro y hy
  have d : HasDerivAt (fun t => plane (f t) t) (plane (deriv f y) 1) y := by
    rw [← hasDerivWithinAt_univ,vectorWithin]
    intro i; fin_cases i
    · exact (v y hy).hasDerivAt.hasDerivWithinAt
    exact (hasDerivAt_id' y).hasDerivWithinAt
  rw [Chapter09.pull,d.deriv]
  simp [pairing,Fin.sum_univ_two,xy,plane]
abbrev VerticalGraphWork := @p130_l80 -- 130:73-95 Along a graph with ordinate as parameter, the pullback of Q dy is the right or left trace of Q.

theorem p130_l96 (t : turnAxes ⁻¹' A.region = B.region) (v : FiberData A P D)
    (w : FiberData B (Q ∘ turnAxes) (E' ∘ turnAxes)) (b : Limited A.region E')
    (c : ContinuousOn E' A.region) :
    OnRegion A.region (fun x => E' x - D x) ∧
      GraphCirculation A B P Q = RegionInt A.region (fun x => E' x - D x) := by
  have j := exercise_10_5_3_a A.ordered.le A.lowerCont A.upperCont
  have u := proposition_10_5_5 j b c
  obtain ⟨r,h⟩ := p130_l07 v
  have z := p130_l73 j t u w
  obtain ⟨i,e⟩ := (proposition_10_5_6 j r r (-1)).2.2.2.1
  obtain ⟨q,a⟩ := (proposition_10_5_6 j u i 1).2.2.1
  have eq : (fun x => E' x - D x) = E' + (fun x => -1 * D x) := by
    ext x; simp [sub_eq_add_neg]
  rw [eq]
  refine ⟨q,?_⟩
  rw [a,e,h,z,GraphCirculation,p130_l53,(p188_l49 (A.top P) A.b A.a).1,
    (p188_l49 (B.bottom (Q ∘ turnAxes)) B.b B.a).1]
  ring
abbrev GraphGreen := @p130_l96 -- 130:96-124 Adding the two signed trace differences gives the Riemann integral of curl for a common pair of strip descriptions.

theorem p130_l105 (t : turnAxes ⁻¹' A.region = B.region)
    {U : Set Plane} (o : IsOpen U) (k : closure A.region ⊆ U)
    (p : ContDiffOn ℝ 1 P U) (q : ContDiffOn ℝ 1 Q U) :
    let curl := fun z => fderiv ℝ Q z ![1,0] - fderiv ℝ P z ![0,1]
    OnRegion A.region curl ∧ GraphCirculation A B P Q = RegionInt A.region curl := by
  have flipC : Continuous turnAxes := by
    apply continuous_pi
    intro i; fin_cases i <;> exact continuous_apply _
  have m : MapsTo turnAxes B.region A.region := by rw [← t]; exact fun _ hx => hx
  have n : closure B.region ⊆ turnAxes ⁻¹' U :=
    fun _ hx => k (m.closure_of_continuousOn flipC.continuousOn hx)
  have C : ContinuousOn (fun z => fderiv ℝ Q z ![1,0]) (closure A.region) :=
    ((q.continuousOn_fderiv_of_isOpen o le_rfl).mono k).clm_apply continuousOn_const
  have compact := (boundedJordan
    (exercise_10_5_3_a A.ordered.le A.lowerCont A.upperCont)).isCompact_closure
  have L := (theorem_10_1_15 compact C).2.1.mono subset_closure
  have D : ContDiff ℝ 1 turnAxes := by
    apply contDiff_pi.mpr
    intro i; fin_cases i <;> exact contDiff_apply ℝ ℝ _
  have b := p130_l12 B (o.preimage flipC) n (q.comp D.contDiffOn (fun _ hx => hx))
  have l : Limited B.region ((fun z => fderiv ℝ Q z ![1,0]) ∘ turnAxes) := by
    obtain ⟨M,h,v⟩ := L
    exact ⟨M,h,fun z hz => v _ (m hz)⟩
  refine p130_l96 (P := P) (Q := Q) (E' := fun z => fderiv ℝ Q z ![1,0])
    t (p130_l12 A o k p) ⟨l,(C.mono subset_closure).comp flipC.continuousOn m,
      b.lower,b.upper,b.sections,?_⟩ L (C.mono subset_closure)
  intro x hx y hy
  have s : turnAxes ![x,y] ∈ A.region := m (show ![x,y] ∈ B.region from ⟨hx,hy⟩)
  have h : HasDerivAt (fun t => turnAxes ![x,t]) ![1,0] y := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact hasDerivAt_id' y
    exact hasDerivAt_const y x
  exact ((q.contDiffAt (o.mem_nhds (k (subset_closure s)))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt y h
abbrev SmoothGraphGreen := @p130_l105 -- 130:96-124 For coefficients C¹ near the closure, the two strip descriptions alone suffice for the directed graph formula with the actual coordinate derivatives.

theorem p130_l109 (t : turnAxes ⁻¹' A.region = B.region)
    {U : Set Plane} (o : IsOpen U) (k : closure A.region ⊆ U)
    (p : ContDiffOn ℝ 1 P U) (q : ContDiffOn ℝ 1 Q U)
    (da : ∀ x ∈ Ioo A.a A.b, DifferentiableAt ℝ A.lo x ∧ DifferentiableAt ℝ A.hi x)
    (db : ∀ y ∈ Ioo B.a B.b, DifferentiableAt ℝ B.lo y ∧ DifferentiableAt ℝ B.hi y) :
    let Xwork := fun f : ℝ → ℝ =>
      Work (fun z => ![P (xy z),0]) (fun x => plane x (f x)) A.a A.b
    let Ywork := fun f : ℝ → ℝ =>
      Work (fun z => ![0,Q (xy z)]) (fun y => plane (f y) y) B.a B.b
    Xwork A.lo - Xwork A.hi + (Ywork B.hi - Ywork B.lo) =
      RegionInt A.region (fun z => fderiv ℝ Q z ![1,0] - fderiv ℝ P z ![0,1]) := by
  intro Xwork Ywork
  have d : ContDiff ℝ 1 turnAxes := by
    apply contDiff_pi.mpr
    intro i; fin_cases i <;> exact contDiff_apply ℝ ℝ _
  have m : MapsTo turnAxes B.region A.region := by rw [← t]; exact fun _ hx => hx
  have n : closure B.region ⊆ turnAxes ⁻¹' U :=
    fun _ hx => k (m.closure_of_continuousOn d.continuous.continuousOn hx)
  have a := p130_l12 A o k p
  have b := p130_l12 B (o.preimage d.continuous) n (q.comp d.contDiffOn (fun _ hx => hx))
  unfold Xwork Ywork
  rw [p130_l48 (P := P) A.ordered.le A.lo (fun x hx => (da x hx).1) a.lower,
    p130_l48 (P := P) A.ordered.le A.hi (fun x hx => (da x hx).2) a.upper,
    p130_l80 (Q := Q) B.ordered.le B.hi (fun y hy => (db y hy).2) b.upper,
    p130_l80 (Q := Q) B.ordered.le B.lo (fun y hy => (db y hy).1) b.lower,
    ← (p130_l105 t o k p q).2,GraphCirculation,p130_l53,
    (p188_l49 (A.top P) A.b A.a).1,(p188_l49 (B.bottom (Q ∘ turnAxes)) B.b B.a).1]
  simp only [sub_eq_add_neg] <;> rfl
abbrev DirectedGraphWork := @p130_l109 -- 130:96-124 For graphs differentiable on their open intervals the four signed Chapter 9 work integrals of the two component forms recover the curl integral.

def flat (a b c d : ℝ) (l : a < b) (h : c < d) : Profile :=
  ⟨a,b,fun _ => c,fun _ => d,l,continuousOn_const,continuousOn_const,fun _ _ => h⟩

theorem p129_l59 {a b c d : ℝ} (l : a < b) (h : c < d)
    (v : FiberData (flat a b c d l h) P D)
    (w : FiberData (flat c d a b h l) (Q ∘ turnAxes) (E' ∘ turnAxes))
    (k : Limited (flat a b c d l h).region E') (u : ContinuousOn E' (flat a b c d l h).region) :
    RectangleWork (fun z => ![P (xy z),Q (xy z)]) a b c d =
      RegionInt (flat a b c d l h).region (fun x => E' x - D x) := by
  have t : turnAxes ⁻¹' (flat a b c d l h).region = (flat c d a b h l).region := by
    ext z; simp [Profile.region,flat,Strip,p126_l09,turnAxes,and_comm]
  rw [← (p130_l96 t v w k u).2]
  let ω : Form 2 := fun z => ![P (xy z),Q (xy z)]
  have r (y x : ℝ) : Chapter09.pull (pairing ω) (row y) x = P ![x,y] := by
    rw [Chapter09.pull,(rowDeriv y x).deriv]
    simp [ω,pairing,Fin.sum_univ_two,xy,row,plane]
  have s (x y : ℝ) : Chapter09.pull (pairing ω) (col x) y = Q ![x,y] := by
    rw [Chapter09.pull,(colDeriv x y).deriv]
    simp [ω,pairing,Fin.sum_univ_two,xy,col,plane]
  change RectangleWork ω a b c d = _
  simp only [RectangleWork,p131_l10,Work,definition_9_2_9,Chapter09.integral,
    show ∀ y, Chapter09.pull (pairing ω) (row y) = fun x => P ![x,y] from fun y => funext (r y),
    show ∀ x, Chapter09.pull (pairing ω) (col x) = fun y => Q ![x,y] from fun x => funext (s x),
    GraphCirculation,p130_l53,Profile.bottom,Profile.top,flat,Function.comp_def,turnAxes,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change _ = area (fun x => P ![x,c]) a b + area (fun x => P ![x,d]) b a +
    (area (fun y => Q ![b,y]) c d + area (fun y => Q ![a,y]) d c)
  ring
abbrev GreenRectangle := @p129_l59 -- 129:58-130:124 For a rectangle the four Chapter 9 edge integrals are precisely the oriented graph expression, hence equal to the integral of curl.

end Lebl.BasicAnalysis2.Chapter10
