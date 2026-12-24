import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Polarization

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Set Chapter01 Chapter02
open scoped Topology ContDiff ComplexConjugate
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}
  {M : Set E} {p : E} {f : E → ℂ}

def regularNear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : WithTop ℕ∞) (f : E → Y) (p : E) :=
  ∃ U ∈ 𝓝 p, IsOpen U ∧ ContDiffOn ℝ k f U

lemma regularNear.comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {l : E → X} (hg : regularNear k g (l p)) (hl : regularNear k l p) :
    regularNear k (g ∘ l) p := by
  obtain ⟨U,hU,o,d⟩ := hg
  obtain ⟨V,hV,v,c⟩ := hl
  obtain ⟨W,s,w,t⟩ := mem_nhds_iff.mp (inter_mem hV (c.continuousOn.continuousAt hV |>.preimage_mem_nhds hU))
  exact ⟨W,w.mem_nhds t,w,d.comp (c.mono fun _ hx => (s hx).1) (fun _ hx => (s hx).2)⟩

lemma regularNear.congr {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g h : E → Y} (hg : regularNear k g p) (e : h =ᶠ[𝓝 p] g) : regularNear k h p := by
  obtain ⟨U,hU,_,d⟩ := hg
  obtain ⟨V,s,v,t⟩ := mem_nhds_iff.mp (inter_mem hU e)
  exact ⟨V,v.mem_nhds t,v,(d.mono fun _ hx => (s hx).1).congr fun _ hx => (s hx).2⟩

def definition_3_1_9 {n : ℕ} (S : Set (RealSpace (n+1))) :=
  ∀ p ∈ S, ∃ (j : Fin (n+1)) (φ : RealSpace n → ℝ),
    AnalyticAt ℝ φ (p ∘ j.succAbove) ∧ ∀ᶠ q in 𝓝 p, q ∈ S ↔ q j = φ (q ∘ j.succAbove)
abbrev AnalyticGraphHypersurface := @definition_3_1_9

abbrev exercise_3_1_8_def (S : Set E) := Chapter02.definition_2_2_1 ω S
abbrev AnalyticRegularLevel := @exercise_3_1_8_def

def germTrace (k : WithTop ℕ∞) (M : Set E) (f : E → ℂ) (p : E) (F : E → ℂ) :=
  regularNear k F p ∧ ∀ᶠ q in 𝓝 p, q ∈ M → F q = f q

def definition_3_2_1 (k : WithTop ℕ∞) (M : Set E) (f : E → ℂ) :=
  ∀ p ∈ M, ∃ F, germTrace k M f p F
abbrev RegularOnSubset := @definition_3_2_1

theorem proposition_3_2_2 (A : E ≃L[ℝ] X × ℝ) {φ : X → ℝ}
    (d : regularNear k φ (A p).1)
    (graph : ∀ᶠ q in 𝓝 p, q ∈ M ↔ (A q).2 = φ (A q).1) (hp : p ∈ M) :
    (∃ F, germTrace k M f p F) ↔
      regularNear k (fun x => f (A.symm (x,φ x))) (A p).1 := by
  let G (x : X) := A.symm (x,φ x)
  let P (q : E) := (A q).1
  have gp : G (P p) = p := by simp [G,P,← graph.self_of_nhds.mp hp]
  obtain ⟨V,hV,o,c⟩ := d
  have r : regularNear k G (P p) :=
    ⟨V,hV,o,A.symm.contDiff.contDiffOn.comp (contDiffOn_id.prodMk c) (mapsTo_univ _ _)⟩
  have t : Tendsto G (𝓝 (P p)) (𝓝 p) := by
    obtain ⟨W,hW,_,w⟩ := r
    simpa [gp] using (w.continuousOn.continuousAt hW).tendsto
  constructor
  · rintro ⟨F,h,e⟩
    have h' : regularNear k F (G (P p)) := by rwa [gp]
    apply (h'.comp r).congr
    filter_upwards [t.eventually graph,t.eventually e] with x gx ex
    exact (ex (gx.mpr (by simp [G]))).symm
  · intro h
    have pr : regularNear k P p := ⟨univ,univ_mem,isOpen_univ,A.contDiff.fst.contDiffOn⟩
    refine ⟨(f ∘ G) ∘ P,h.comp (l := P) (p := p) pr,?_⟩
    filter_upwards [graph] with q e hq
    simp [G,P,← e.mp hq]
abbrev GraphRegularity := @proposition_3_2_2

abbrev exercise_3_2_1 := @proposition_3_2_2
abbrev ExtendConstantInGraphHeight := @exercise_3_2_1

theorem exercise_3_2_2_local {V : Set E} (o : IsOpen V) (hp : p ∈ V)
    {r : E → ℝ} (d : ContDiffOn ℝ k r V) (nz : fderiv ℝ r p ≠ 0)
    (z : ∀ x ∈ M ∩ V, r x = 0) {F : E → ℂ} (c : ContDiffOn ℝ k F V)
    (e : EqOn F f (M ∩ V)) :
    ∃ G, ContDiffOn ℝ k G V ∧ EqOn G f (M ∩ V) ∧ ¬ EqOn F G V := by
  refine ⟨fun x => F x + ofRealCLM (r x),
    c.add (ofRealCLM.contDiff.contDiffOn.comp d (mapsTo_univ _ _)),
    fun x hx => by simp [z x hx,e hx],fun h => nz ?_⟩
  have t : r =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [o.mem_nhds hp] with x hx
    simpa using h hx
  rw [t.fderiv_eq]; simp
abbrev AddDefiningEquation := @exercise_3_2_2_local

theorem exercise_3_2_3 [CompleteSpace E] {v : E} {r : E → ℝ}
    (h : DefiningFunction ∞ M p r) (hv : v ∈ TangentKernel r p)
    {F G : E → ℂ} (df : DifferentiableAt ℝ F p) (dg : DifferentiableAt ℝ G p)
    (e : ∀ᶠ x in 𝓝 p, x ∈ M → F x = G x) : fderiv ℝ F p v = fderiv ℝ G p v := by
  obtain ⟨γ,a,d,m⟩ := curve_in_level h hv
  have q : F ∘ γ =ᶠ[𝓝 0] G ∘ γ := by
    filter_upwards [m,d.continuousAt.eventually (a.symm ▸ e)] with t ht eq using eq ht
  rw [← a] at df dg ⊢
  exact (df.hasFDerivAt.comp_hasDerivAt 0 d).unique
    ((dg.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq q)
abbrev IntrinsicComplexDerivative := @exercise_3_2_3

section CR
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {S U : Set H} {u F : H → ℂ} {x : H}

def p111_l11 (F : H → ℂ) (x : H) (w : H × H) :=
  fderiv ℝ F x w.1 + I * fderiv ℝ F x w.2
abbrev ComplexifiedAction := @p111_l11

theorem p111_l13 [CompleteSpace H] {r : H → ℝ} (h : DefiningFunction ∞ S x r)
    {w : H × H} (hw : w ∈ ComplexifiedTangent r x)
    (d : DifferentiableAt ℝ F x) (c : DifferentiableAt ℝ u x)
    (e : ∀ᶠ y in 𝓝 x, y ∈ S → F y = u y) : p111_l11 F x w = p111_l11 u x w := by
  unfold p111_l11
  rw [exercise_3_2_3 h (v := w.1) hw.1 d c e,exercise_3_2_3 h (v := w.2) hw.2 d c e]
abbrev IntrinsicComplexifiedAction := @p111_l13

def crOfOrder (k : WithTop ℕ∞) (S : Set H) (u : H → ℂ) :=
  Hypersurface ∞ S ∧ ∀ x ∈ S, ∃ F, germTrace k S u x F ∧
    ∀ r, DefiningFunction ∞ S x r → ∀ v ∈ ComplexTangent r x, p111_l11 F x (v,I • v) = 0

abbrev definition_3_2_3 (S : Set H) (u : H → ℂ) := crOfOrder ∞ S u
abbrev SmoothCR := @definition_3_2_3
abbrev remark_3_2_4 (S : Set H) (u : H → ℂ) := crOfOrder 1 S u
abbrev OnceDifferentiableCR := @remark_3_2_4

theorem remark_3_2_5 {M : Set ℂ} {f : ℂ → ℂ} (s : Hypersurface ∞ M)
    (d : RegularOnSubset ∞ M f) : SmoothCR M f := by
  refine ⟨s,fun p hp => ?_⟩
  obtain ⟨F,h⟩ := d p hp
  refine ⟨F,h,fun r hr v hv => ?_⟩
  have a : fderiv ℝ r p v = 0 := hv.1
  have b : fderiv ℝ r p (I*v) = 0 := hv.2
  by_cases e : v = 0
  · simp [p111_l11,e]
  exfalso
  apply (local_data hr).2.1
  ext1 w
  have q : w = (w/v).re • v + (w/v).im • (I*v) := by
    rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,re_add_im,div_mul_cancel₀ _ e]
  rw [q,map_add,map_smul,map_smul,a,b]
  simp
abbrev CurvesHaveNoCRDirections := @remark_3_2_5

theorem holomorphic_trace (s : Hypersurface ∞ S) (o : IsOpen U) (m : S ⊆ U)
    (d : DifferentiableOn ℂ F U) (c : ContDiffOn ℝ k F U) : crOfOrder k S F := by
  refine ⟨s,fun x hx => ⟨F,⟨⟨U,o.mem_nhds (m hx),o,c⟩,Eventually.of_forall fun _ _ => rfl⟩,
    fun _ _ v _ => ?_⟩⟩
  have a := d.differentiableAt (o.mem_nhds (m hx))
  exact (p063_l57 (a.restrictScalars ℝ)).mp a v

theorem proposition_3_2_6 {n : ℕ} {S U : Set (Space n)} {F : Space n → ℂ}
    (s : Hypersurface ∞ S) (o : IsOpen U) (m : S ⊆ U) (d : DifferentiableOn ℂ F U) :
    SmoothCR S F :=
  holomorphic_trace s o m d (proposition_1_1_3 o (of_joint o d)).1
abbrev HolomorphicRestriction := @proposition_3_2_6

theorem proposition_3_2_6_analytic {n : ℕ} {S U : Set (Space n)} {F : Space n → ℂ}
    (s : AnalyticRegularLevel S) (o : IsOpen U) (m : S ⊆ U) (d : DifferentiableOn ℂ F U) :
    SmoothCR S F ∧ RegularOnSubset ω S F := by
  refine ⟨proposition_3_2_6 ?_ o m d,fun x hx =>
    ⟨F,⟨U,o.mem_nhds (m hx),o,fun y hy =>
      (p106_l38_real o d y hy).contDiffAt.contDiffWithinAt⟩,Eventually.of_forall fun _ _ => rfl⟩⟩
  intro x hx
  obtain ⟨r,h,V,v,a,c,e⟩ := s x hx
  exact ⟨r,h,V,v,a,c.of_le (by simp),e⟩
abbrev AnalyticHolomorphicRestriction := @proposition_3_2_6_analytic

theorem proposition_3_2_10 (s : SmoothBoundary U) (d : DifferentiableOn ℂ F U)
    (c : RegularOnSubset ∞ (closure U) F) : SmoothCR (frontier U) F := by
  refine ⟨fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨r,h⟩ := s.2 x hx
    exact ⟨r,h.1⟩
  obtain ⟨G,⟨V,hV,o,b⟩,e⟩ := c x (frontier_subset_closure hx)
  refine ⟨G,⟨⟨V,hV,o,b⟩,e.mono fun _ h q => h (frontier_subset_closure q)⟩,
    fun r hr v hv => ?_⟩
  haveI : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hx)
  have g := (b.contDiffAt hV).continuousAt_fderiv (by simp)
  have a : ContinuousAt (fun y => p111_l11 G y (v,I • v)) x :=
    (g.clm_apply continuousAt_const).add (continuousAt_const.mul (g.clm_apply continuousAt_const))
  apply tendsto_nhds_unique (a.tendsto.mono_left (nhdsWithin_le_nhds (s := U)))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin,(eventually_eventually_nhds.mpr e).filter_mono
    nhdsWithin_le_nhds] with y hy ey
  have eq : G =ᶠ[𝓝 y] F := by
    filter_upwards [s.1.mem_nhds hy,ey] with z hz ez using ez (subset_closure hz)
  have dg := (d.differentiableAt (s.1.mem_nhds hy)).congr_of_eventuallyEq eq
  exact ((p063_l57 (dg.restrictScalars ℝ)).mp dg v).symm
abbrev SmoothClosedDomainTrace := @proposition_3_2_10
end CR

-- Proposition 2.3.2 carries each complex tangent to a complex tangent.
-- The chain rule for the local representatives then transports the
-- tangential CR equations as well.
lemma pullbackCR {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Set X} {N : Set Y}
    {g : Y → ℂ} (L : X →L[ℂ] Y) (smooth : Hypersurface ∞ M) (maps : MapsTo L M N)
    (cr : SmoothCR N g) : SmoothCR M (g ∘ L) := by
  refine ⟨smooth,fun x hx => ?_⟩
  obtain ⟨G,⟨regular,trace⟩,eq⟩ := cr.2 _ (maps hx)
  let T := L.restrictScalars ℝ
  have near : regularNear ∞ L x := ⟨univ,univ_mem,isOpen_univ,T.contDiff.contDiffOn⟩
  refine ⟨G ∘ L,⟨regular.comp near,?_⟩,?_⟩
  · exact (L.continuous.continuousAt.eventually trace).mono fun _ h m => h (maps m)
  intro r level v tangent
  obtain ⟨s,defining⟩ := cr.1 _ (maps hx)
  have image : L v ∈ ComplexTangent s (L x) := by
    have tangentMap := proposition_2_3_2_inclusion level defining L.differentiableAt maps
    rw [ContinuousLinearMap.fderiv] at tangentMap
    exact tangentMap tangent
  obtain ⟨_,mem,_,hG⟩ := regular
  have dG := (hG.contDiffAt mem).differentiableAt (by simp)
  have result := eq s defining (L v) image
  have chain : fderiv ℝ (G ∘ L) x = (fderiv ℝ G (L x)).comp T :=
    (dG.hasFDerivAt.comp x T.hasFDerivAt).fderiv
  unfold p111_l11
  rw [chain]
  simpa [T,p111_l11] using result

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
