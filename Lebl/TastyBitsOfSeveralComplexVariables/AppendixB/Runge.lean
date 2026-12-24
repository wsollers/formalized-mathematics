import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Examples
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Normed.Group.Quotient

open Set Function Complex Filter Metric Bornology OnePoint
open scoped Topology

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
namespace Runge

variable {U K : Set ℂ} {a : ℂ} {f : ℂ → ℂ}

-- Finite sums of products of constants, allowed simple fractions,
-- and the variable only when a pole at infinity is permitted.
inductive RationalWithPoles (A : Set RiemannSphere) : (ℂ → ℂ) → Prop
  | constant (c : ℂ) : RationalWithPoles A (fun _ => c)
  | variableTerm (h : ∞ ∈ A) : RationalWithPoles A id
  | fraction (b : ℂ) (h : (b : RiemannSphere) ∈ A) :
      RationalWithPoles A (fun z => (b-z)⁻¹)
  | add {g h} : RationalWithPoles A g → RationalWithPoles A h →
      RationalWithPoles A (fun z => g z + h z)
  | mul {g h} : RationalWithPoles A g → RationalWithPoles A h →
      RationalWithPoles A (fun z => g z * h z)

private def rational (K : Set ℂ) (A : Set RiemannSphere) : Subalgebra ℂ C(K,ℂ) where
  carrier := {g | ∃ r, RationalWithPoles A r ∧ ∀ z : K, g z = r z}
  algebraMap_mem' c := ⟨_,.constant c,fun _ => rfl⟩
  zero_mem' := ⟨_,.constant 0,fun _ => rfl⟩
  one_mem' := ⟨_,.constant 1,fun _ => rfl⟩
  add_mem' := by
    rintro g h ⟨r,p,e⟩ ⟨s,q,second⟩
    exact ⟨_,p.add q,fun z => congrArg₂ (· + ·) (e z) (second z)⟩
  mul_mem' := by
    rintro g h ⟨r,p,e⟩ ⟨s,q,second⟩
    exact ⟨_,p.mul q,fun z => congrArg₂ (· * ·) (e z) (second z)⟩

-- X is the coordinate function on K. Its resolvent at b, evaluated
-- at a point z of K, is precisely the simple fraction 1/(b-z).
private def X (K : Set ℂ) : C(K,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
variable [CompactSpace K]

omit [CompactSpace K] in
private lemma outside (h : a ∉ K) : a ∈ resolventSet ℂ (X K) := by
  by_contra bad
  have ha : a ∈ spectrum ℂ (X K) := bad
  rw [ContinuousMap.spectrum_eq_range] at ha
  obtain ⟨z,rfl⟩ := ha
  exact h z.2

omit [CompactSpace K] in
private lemma cancel {b : ℂ} (h : b ∈ resolventSet ℂ (X K)) :
    b • resolvent (X K) b - X K * resolvent (X K) b = 1 := by
  have eq : b • resolvent (X K) b = algebraMap ℂ C(K,ℂ) b * resolvent (X K) b :=
    by ext z; rfl
  rw [eq,← sub_mul,spectrum.resolvent_eq h]
  exact h.unit.val_inv

omit [CompactSpace K] in
private lemma evaluate {b : ℂ} (h : b ∈ resolventSet ℂ (X K)) (z : K) :
    resolvent (X K) b z = (b - z)⁻¹ := by
  have t := DFunLike.congr_fun (cancel h) z
  change b * resolvent (X K) b z - (z : ℂ) * resolvent (X K) b z = 1 at t
  rw [← sub_mul] at t
  exact eq_inv_of_mul_eq_one_right t

variable (B : Subalgebra ℂ C(K,ℂ)) (closed : IsClosed (B : Set C(K,ℂ)))
include closed
-- Invert 1-g in the closed algebra by a geometric series.
private lemma divideByOneSub {g h : C(K,ℂ)} (small : ‖g‖ < 1)
    (hg : g ∈ B) (prod : (1 - g)*h ∈ B) : h ∈ B := by
  haveI : CompleteSpace B := closed.completeSpace_coe
  obtain ⟨u,hu⟩ := (isUnit_one_sub_of_norm_lt_one (x := (⟨g,hg⟩ : B)) small).exists_right_inv
  have eq : (1-g)*(u : C(K,ℂ)) = 1 := congrArg Subtype.val hu
  have m := B.mul_mem u.property prod
  rwa [← mul_assoc,mul_comm (u : C(K,ℂ)),eq,one_mul] at m

-- To move a pole from a to a nearby point b, sum a geometric
-- series with ratio (a-b)/(a-z). Conversely a limit of uniformly
-- approximable kernels stays in the closed algebra.
private lemma moveFinite (ha : a ∉ K) :
    ∀ᶠ b in 𝓝 a, resolvent (X K) b ∈ B ↔ resolvent (X K) a ∈ B := by
  have h := outside ha
  by_cases m : resolvent (X K) a ∈ B
  · have zero : Tendsto (fun b => (a-b) • resolvent (X K) a) (𝓝 a) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := a)).sub (show Tendsto (fun b : ℂ => b) (𝓝 a) (𝓝 a) from tendsto_id)).smul_const
        (resolvent (X K) a)
    filter_upwards [(spectrum.isOpen_resolventSet (𝕜 := ℂ) (X K)).mem_nhds h,
      zero.norm.eventually (gt_mem_nhds (by simp : ‖(0 : C(K,ℂ))‖ < 1))] with b hb small
    refine iff_of_true (divideByOneSub B closed small (B.smul_mem m _) ?_) m
    convert m using 1
    ext z
    simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.smul_apply,smul_eq_mul,evaluate h,evaluate hb]
    have az : a - (z : ℂ) ≠ 0 := sub_ne_zero.mpr fun e => ha (e.symm ▸ z.2)
    have bz : b - (z : ℂ) ≠ 0 := by
      intro e
      have t := DFunLike.congr_fun (cancel hb) z
      change b * resolvent (X K) b z - (z : ℂ) * resolvent (X K) b z = 1 at t
      rw [← sub_mul,e,zero_mul] at t
      exact zero_ne_one t
    field_simp
    ring
  filter_upwards [(spectrum.hasDerivAt_resolvent_const_left h).continuousAt
    (closed.isOpen_compl.mem_nhds m)] with b hb
  exact iff_of_false hb m

-- The pole at infinity corresponds to X. If X belongs to the
-- algebra, expand in powers of X/b for large b. Conversely,
-- b (b/(b-X) - 1) tends uniformly to X as b tends to infinity.
private lemma moveInfinity :
    ∀ᶠ b : ℂ in cobounded ℂ, resolvent (X K) b ∈ B ↔ X K ∈ B := by
  have reg : ∀ᶠ b : ℂ in cobounded ℂ, b ∈ resolventSet ℂ (X K) :=
    (spectrum.eventually_isUnit_resolvent (𝕜 := ℂ) (X K)).mono fun _ => spectrum.isUnit_resolvent.mpr
  by_cases m : X K ∈ B
  · have zero : Tendsto (fun b : ℂ => b⁻¹ • X K) (cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_inv₀_cobounded (α := ℂ)).smul_const (X K)
    filter_upwards [reg,zero.norm.eventually (gt_mem_nhds (by simp : ‖(0 : C(K,ℂ))‖ < 1)),
      show ∀ᶠ b : ℂ in cobounded ℂ, b ≠ 0 from
        tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0) |>.mono fun _ => norm_pos_iff.mp]
      with b hb small ne
    refine iff_of_true (divideByOneSub B closed small (B.smul_mem m _) ?_) m
    have eq := congrArg (fun y : C(K,ℂ) => b⁻¹ • y) (cancel hb)
    simp only [smul_sub,inv_smul_smul₀ ne] at eq
    rw [sub_mul,one_mul,smul_mul_assoc,eq]
    exact B.smul_mem B.one_mem _
  have t : Tendsto (fun b : ℂ => X K * (1 + X K * resolvent (X K) b)) (cobounded ℂ) (𝓝 (X K)) := by
    simpa using (tendsto_const_nhds (x := X K)).mul ((tendsto_const_nhds (x := 1)).add
      ((tendsto_const_nhds (x := X K)).mul (spectrum.resolvent_tendsto_cobounded (𝕜 := ℂ) (X K))))
  filter_upwards [reg,t.eventually (closed.isOpen_compl.eventually_mem m)] with b hb out
  refine iff_of_false (fun mem => out ?_) m
  have eq := sub_eq_iff_eq_add.mp (cancel hb)
  rw [← eq,mul_smul_comm,← sub_eq_iff_eq_add'.mpr eq]
  exact B.smul_mem (B.sub_mem (B.smul_mem mem _) B.one_mem) _

private def approximable : Set RiemannSphere :=
  {p | OnePoint.rec (X K ∈ B) (fun b : ℂ => resolvent (X K) b ∈ B) p}

private lemma localDichotomy {p : RiemannSphere}
    (out : p ∉ (fun z : ℂ => (z : RiemannSphere)) '' K) :
    p ∈ interior (approximable B) ∪ interior (approximable B)ᶜ := by
  have stable : ∀ᶠ w in 𝓝 p, w ∈ approximable B ↔ p ∈ approximable B := by
    induction p using OnePoint.rec with
    | infty =>
      rw [nhds_infty_eq,coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact,
        eventually_sup]
      exact ⟨eventually_map.mpr (moveInfinity B closed),eventually_pure.mpr Iff.rfl⟩
    | coe b =>
      rw [nhds_coe_eq]
      exact eventually_map.mpr (moveFinite B closed fun h => out ⟨b,h,rfl⟩)
  by_cases h : p ∈ approximable B
  · exact Or.inl (mem_interior_iff_mem_nhds.mpr (stable.mono fun _ e => e.mpr h))
  exact Or.inr (mem_interior_iff_mem_nhds.mpr (stable.mono fun _ e => mt e.mp h))

omit closed
private abbrev sphereComplement (U : Set ℂ) :=
  ((fun z : ℂ => (z : RiemannSphere)) '' U)ᶜ

-- Approximability is locally constant off K on the sphere, so it
-- spreads from one allowed pole to its whole complementary component.
private lemma movePole {A : Set RiemannSphere} (inside : K ⊆ U)
    (allowed : A ⊆ sphereComplement U)
    (hits : ∀ p ∈ sphereComplement U, (connectedComponentIn (sphereComplement U) p ∩ A).Nonempty)
    {p : RiemannSphere} (outsideU : p ∈ sphereComplement U) :
    p ∈ interior (approximable (rational K A).topologicalClosure) := by
  let D := (rational K A).topologicalClosure
  have cl : IsClosed (D : Set C(K,ℂ)) := (rational K A).isClosed_topologicalClosure
  let V := sphereComplement U
  have cover : V ⊆ interior (approximable D) ∪ interior (approximable D)ᶜ :=
    fun _ hp => localDichotomy D cl (fun h => hp (image_mono inside h))
  have seed : A ⊆ approximable D := by
    intro p hp
    induction p using OnePoint.rec with
    | infty =>
      exact (rational K A).le_topologicalClosure (show X K ∈ rational K A from
        ⟨_,.variableTerm hp,fun _ => rfl⟩)
    | coe b =>
      have hb : b ∉ K := fun h => allowed hp ⟨b,inside h,rfl⟩
      exact (rational K A).le_topologicalClosure (show resolvent (X K) b ∈ rational K A from
        ⟨_,.fraction b hp,evaluate (outside hb)⟩)
  obtain ⟨w,hw,hA⟩ := hits p outsideU
  have seedInterior : w ∈ interior (approximable D) :=
    (cover (allowed hA)).resolve_right fun h => interior_subset h (seed hA)
  have disjointParts : Disjoint (interior (approximable D)) (interior (approximable D)ᶜ) :=
    disjoint_left.mpr fun _ h t => interior_subset t (interior_subset h)
  exact
    isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      isOpen_interior disjointParts (connectedComponentIn_subset _ _ |>.trans cover) ⟨w,hw,seedInterior⟩
      (mem_connectedComponentIn outsideU)

-- On the diagonal the divided difference takes the derivative
-- value. Strict differentiability controls nearby unequal arguments.
private lemma continuousDiagonal (hol : AnalyticAt ℂ f a) :
    ContinuousAt (fun p : ℂ × ℂ => dslope f p.1 p.2) (a,a) := by
  have estimate := hasDerivAtFilter_iff_isLittleO.mp hol.hasStrictDerivAt
  rw [ContinuousAt]
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have half := half_pos pos
  have diagonal : Tendsto (fun p : ℂ × ℂ => deriv f p.1) (𝓝 (a,a)) (𝓝 (deriv f a)) :=
    hol.deriv.continuousAt.tendsto.comp continuousAt_fst
  filter_upwards [estimate.def half,(Metric.tendsto_nhds.mp diagonal ε pos)] with p bound h
  rw [dslope_same]
  by_cases eq : p.2 = p.1
  · rw [eq,dslope_same]; exact h
  rw [dist_eq_norm,dslope_of_ne _ eq,slope_comm,slope_def_field]
  have e : (f p.1 - f p.2) / (p.1 - p.2) - deriv f a =
      (f p.1 - f p.2 - (p.1 - p.2) • deriv f a) / (p.1 - p.2) := by
    rw [smul_eq_mul]
    field_simp [sub_ne_zero.mpr (Ne.symm eq)]
  rw [e,norm_div]
  exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm eq)))).mpr bound).trans_lt
    (half_lt_self pos)

private lemma slopeContinuous (openU : IsOpen U) (hol : DifferentiableOn ℂ f U)
    (b : ℂ) : ContinuousOn (dslope f b) U := by
  by_cases mem : b ∈ U
  · exact ((differentiableOn_dslope (openU.mem_nhds mem)).mpr hol).continuousOn
  exact ((differentiableOn_dslope_of_notMem mem).mpr hol).continuousOn

private def divided (openU : IsOpen U) (hol : DifferentiableOn ℂ f U) (inside : K ⊆ U)
    (b : ℂ) : C(K,ℂ) :=
  ⟨fun z => dslope f b z,continuousOn_iff_continuous_restrict.mp
    ((slopeContinuous openU hol b).mono inside)⟩

private lemma continuousDivided (openU : IsOpen U) (hol : DifferentiableOn ℂ f U)
    (inside : K ⊆ U) (ha : a ∈ U) : ContinuousAt (divided openU hol inside) a := by
  rw [ContinuousAt,ContinuousMap.tendsto_iff_tendstoUniformly,
    ← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  rw [← nhds_prod_eq]
  have cont : ContinuousAt (fun p : ℂ × ℂ => dslope f p.1 p.2) (a,(z:ℂ)) := by
    by_cases e : (z : ℂ) = a
    · rw [e]; exact continuousDiagonal (hol.analyticOnNhd openU a ha)
    have c := (hol.differentiableAt (openU.mem_nhds (inside z.property))).continuousAt
    have b := (hol.differentiableAt (openU.mem_nhds ha)).continuousAt
    have first : ContinuousAt (@Prod.fst ℂ ℂ) (a,(z:ℂ)) := continuousAt_fst
    have second : ContinuousAt (@Prod.snd ℂ ℂ) (a,(z:ℂ)) := continuousAt_snd
    have t : ContinuousAt (fun p : ℂ × ℂ => (f p.2 - f p.1) / (p.2 - p.1)) (a,(z:ℂ)) :=
      ((c.tendsto.comp second.tendsto).sub (b.tendsto.comp first.tendsto)).div
        (second.tendsto.sub first.tendsto) (sub_ne_zero.mpr e)
    apply t.congr
    filter_upwards [((second.sub first).eventually_ne (sub_ne_zero.mpr e))] with p ne
    exact (dslope_of_ne _ (sub_ne_zero.mp ne)).trans (slope_def_field ..) |>.symm
  have ca : ContinuousAt (fun p : ℂ × K => divided openU hol inside p.1 p.2) (a,z) :=
    cont.tendsto.comp ((continuousAt_fst (p := (a,z))).tendsto.prodMk_nhds
      (continuous_subtype_val.continuousAt.tendsto.comp (continuousAt_snd (p := (a,z))).tendsto))
  have cb : ContinuousAt (fun p : ℂ × K => divided openU hol inside a p.2) (a,z) :=
    (divided openU hol inside a).continuous.continuousAt.comp continuousAt_snd
  exact (cb.tendsto.prodMk_nhds ca.tendsto).mono_right (nhds_le_uniformity _)

-- Differentiating in b produces a second divided difference.
-- The symmetry identity holds first away from the two centers,
-- then at both centers by continuity. Compactness gives convergence
-- in the uniform norm on K.
private lemma holomorphicDivided (openU : IsOpen U) (hol : DifferentiableOn ℂ f U)
    (inside : K ⊆ U) (ha : a ∈ U) : DifferentiableAt ℂ (divided openU hol inside) a := by
  have da := (differentiableOn_dslope (openU.mem_nhds ha)).mpr hol
  suffices HasDerivAt (divided openU hol inside) (divided openU da inside a) a from this.differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((continuousDivided openU da inside ha).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with b (ne : b ≠ a)
  ext z
  have t : ∀ᶠ w in 𝓝[≠] (z : ℂ), w ≠ a ∧ w ≠ b := by
    have avoids (x : ℂ) : ∀ᶠ w in 𝓝[≠] (z : ℂ), w ≠ x := by
      by_cases e : (z : ℂ) = x
      · rw [e]; exact self_mem_nhdsWithin
      exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e)
    exact (avoids a).and (avoids b)
  have c {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g U) (v : ℂ) :
      Tendsto (dslope g v) (𝓝[≠] (z:ℂ)) (𝓝 (dslope g v z)) :=
    ((slopeContinuous openU dg v).continuousAt (openU.mem_nhds (inside z.property))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [slope_def_module]
  refine tendsto_nhds_unique (c da b)
    ((tendsto_const_nhds (x := (b-a)⁻¹)).smul ((c hol b).sub (c hol a)) |>.congr' ?_)
  filter_upwards [t] with w ⟨wa,wb⟩
  rw [dslope_of_ne _ wb,slope_def_field,dslope_of_ne _ wa,slope_def_field,
    dslope_of_ne _ wb,slope_def_field,dslope_of_ne _ wa,slope_def_field,
    dslope_of_ne _ ne,slope_def_field,smul_eq_mul]
  field_simp [sub_ne_zero.mpr wa,sub_ne_zero.mpr wb,sub_ne_zero.mpr ne]
  ring

-- Modulo the closed algebra of rational approximants, the divided
-- difference agrees near the complement with the negative Cauchy
-- kernel times f. Hence it is entire and tends to zero at infinity.
private lemma approximation {A : Set RiemannSphere} (openU : IsOpen U)
    (allowed : A ⊆ sphereComplement U)
    (hits : ∀ p ∈ sphereComplement U, (connectedComponentIn (sphereComplement U) p ∩ A).Nonempty)
    (hol : DifferentiableOn ℂ f U) (inside : K ⊆ U) (compactK : IsCompact K)
    (F : C(K,ℂ)) (values : ∀ z : K, F z = f z) :
    F ∈ (rational K A).topologicalClosure := by
  let D := (rational K A).topologicalClosure
  let S := D.toSubmodule
  haveI : IsClosed (S : Set C(K,ℂ)) := (rational K A).isClosed_topologicalClosure
  let Q := S.mkQL
  let G (b : ℂ) := Q (divided openU hol inside b)
  have agreeOutside (b : ℂ) (out : b ∉ K) (kernel : resolvent (X K) b ∈ D) :
      G b = Q (-(F * resolvent (X K) b)) := by
    have term : divided openU hol inside b - -(F * resolvent (X K) b) =
        f b • resolvent (X K) b := by
      ext z
      have ne : (z : ℂ) ≠ b := fun e => out (e ▸ z.property)
      change dslope f b z - -(F z * resolvent (X K) b z) = f b * resolvent (X K) b z
      rw [dslope_of_ne _ ne,slope_def_field,values,evaluate (outside out),← neg_sub (z:ℂ) b]
      field_simp [sub_ne_zero.mpr ne]
      ring
    rw [show G b = Q (divided openU hol inside b) from rfl,← sub_eq_zero,← map_sub,term]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (D.smul_mem kernel _)
  have entire : Differentiable ℂ G := by
    intro b
    by_cases mem : b ∈ U
    · exact Q.differentiableAt.comp b (holomorphicDivided openU hol inside mem)
    have out : b ∉ K := fun h => mem (inside h)
    have t : DifferentiableAt ℂ (fun y => Q (-(F * resolvent (X K) y))) b :=
      Q.differentiableAt.comp b ((differentiableAt_const F).mul
        (spectrum.hasDerivAt_resolvent_const_left (outside out)).differentiableAt).neg
    apply t.congr_of_eventuallyEq
    have outsideU : (b : RiemannSphere) ∈ sphereComplement U := by
      rintro ⟨y,hy,e⟩
      exact mem (coe_injective e ▸ hy)
    have m := mem_interior_iff_mem_nhds.mp (movePole inside allowed hits outsideU)
    rw [nhds_coe_eq] at m
    filter_upwards [show ∀ᶠ y : ℂ in 𝓝 b, resolvent (X K) y ∈ D from m,
      compactK.isClosed.isOpen_compl.mem_nhds out]
      with y h hy
    exact agreeOutside y hy h
  have nearInfinity : ∀ᶠ b : ℂ in cobounded ℂ, G b = Q (-(F * resolvent (X K) b)) := by
    have infinity : (∞ : RiemannSphere) ∈ sphereComplement U := infty_notMem_image_coe
    have coordinate : X K ∈ D := show (∞ : RiemannSphere) ∈ approximable D from
      interior_subset (movePole inside allowed hits infinity)
    filter_upwards [moveInfinity D (rational K A).isClosed_topologicalClosure,
      show Kᶜ ∈ cobounded ℂ by rw [Metric.cobounded_eq_cocompact]; exact compactK.compl_mem_cocompact]
      with b hb h
    exact agreeOutside b h (hb.mpr coordinate)
  have vanish : Tendsto G (cobounded ℂ) (𝓝 0) := by
    have t := Q.continuous.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x := F)).mul (spectrum.resolvent_tendsto_cobounded (𝕜 := ℂ) (X K))).neg)
    simp only [mul_zero,neg_zero,map_zero] at t
    exact t.congr' (nearInfinity.mono fun _ e => e.symm)
  have vanishes := fun b => entire.apply_eq_of_tendsto_cocompact b (by
    simpa only [Metric.cobounded_eq_cocompact] using vanish)
  -- Liouville gives G = 0. Recover the class of f by multiplying
  -- the kernel by b before letting b tend to infinity.
  have limit : Tendsto (fun b : ℂ => b • resolvent (X K) b) (cobounded ℂ) (𝓝 1) := by
    have t : Tendsto (fun b : ℂ => 1 + X K * resolvent (X K) b) (cobounded ℂ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := 1)).add
        ((tendsto_const_nhds (x := X K)).mul (spectrum.resolvent_tendsto_cobounded (𝕜 := ℂ) (X K)))
    apply t.congr'
    filter_upwards [spectrum.eventually_isUnit_resolvent (𝕜 := ℂ) (X K)] with b hb
    exact (sub_eq_iff_eq_add.mp (cancel (spectrum.isUnit_resolvent.mpr hb))).symm
  have t : Tendsto (fun b : ℂ => Q (F * (b • resolvent (X K) b))) (cobounded ℂ) (𝓝 (Q F)) := by
    simpa only [mul_one,Function.comp_def] using Q.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := F)).mul limit)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  refine tendsto_nhds_unique_of_eventuallyEq t (tendsto_const_nhds (x := 0)) ?_
  filter_upwards [nearInfinity] with b eq
  rw [vanishes,map_neg,eq_comm,neg_eq_zero] at eq
  rw [mul_smul_comm,map_smul,eq,smul_zero]

end Runge

open Runge in
theorem theorem_B_30 {U K : Set ℂ} {A : Set RiemannSphere} {f : ℂ → ℂ}
    (openU : IsOpen U)
    (allowed : A ⊆ ((fun z : ℂ => (z : RiemannSphere)) '' U)ᶜ)
    (hits : ∀ p ∈ ((fun z : ℂ => (z : RiemannSphere)) '' U)ᶜ,
      (connectedComponentIn ((fun z : ℂ => (z : RiemannSphere)) '' U)ᶜ p ∩ A).Nonempty)
    (hol : DifferentiableOn ℂ f U) {ε : ℝ} (pos : 0 < ε) (compactK : IsCompact K)
    (inside : K ⊆ U) :
    ∃ R, RationalWithPoles A R ∧ ∀ z ∈ K, ‖R z - f z‖ < ε := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compactK
  let F : C(K,ℂ) := ⟨fun z => f z,
    continuousOn_iff_continuous_restrict.mp (hol.continuousOn.mono inside)⟩
  have mem : F ∈ closure (rational K A : Set C(K,ℂ)) :=
    approximation openU allowed hits hol inside compactK F (fun _ => rfl)
  obtain ⟨g,⟨R,hr,agree⟩,near⟩ := Metric.mem_closure_iff.mp mem ε pos
  rw [dist_comm,dist_eq_norm_sub] at near
  refine ⟨R,hr,fun z hz => ?_⟩
  have e := (g-F).norm_coe_le_norm ⟨z,hz⟩
  rw [ContinuousMap.sub_apply,agree] at e
  exact e.trans_lt near
abbrev RungeApproximation := @theorem_B_30

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
