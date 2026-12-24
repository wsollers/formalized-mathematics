import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Boundary
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Punctures
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Zeros
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Filter Metric Function
open scoped Topology
variable {n : ℕ} {U V W : Set (Space n)}

def patch (U W V : Set (Space n)) :=
  IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ W ∧ Chapter00.p006_l08 W ∧
  ∀ f : Space n → ℂ, DifferentiableOn ℂ f U →
    ∃ F, DifferentiableOn ℂ F W ∧ EqOn F f V

def definition_2_1_1 (U : Set (Space n)) :=
  Chapter00.p006_l08 U ∧ ∀ W V, patch U W V → W ⊆ U
abbrev DomainOfHolomorphy := @definition_2_1_1

def p048_l32 (U V : Set (Space n)) (f : Space n → ℂ) :=
  U ⊆ V ∧ ∃ F, DifferentiableOn ℂ F V ∧ EqOn F f U
abbrev ExtendsTo := @p048_l32

open Complex in
theorem remark_2_1_3 :
    DifferentiableOn ℂ log slitPlane ∧
    (∃ L : ℂ → ℂ, DifferentiableOn ℂ L {z | z.re < 0} ∧
      EqOn L log {z | z.re < 0 ∧ 0 < z.im}) ∧
    ∀ W : Set ℂ, IsOpen W → ∀ F : ℂ → ℂ, ContinuousOn F W →
      EqOn F log (W ∩ slitPlane) → W ⊆ slitPlane := by
  let A := {z : ℂ | z.re < 0}
  let L (z : ℂ) := log (-z) + Real.pi * I
  let R (z : ℂ) := log (-z) - Real.pi * I
  have op : IsOpen A := isOpen_lt continuous_re continuous_const
  have d : DifferentiableOn ℂ (fun z => log (-z)) A :=
    differentiableOn_id.neg.clog fun z hz => Or.inl (show 0 < (-z).re by
      rw [neg_re]; exact neg_pos.mpr hz)
  have up (z : ℂ) (hz : 0 < z.im) : L z = log z := by
    simp only [L,log,norm_neg,arg_neg_eq_arg_sub_pi_of_im_pos hz,ofReal_sub]
    ring
  have down (z : ℂ) (hz : z.im < 0) : R z = log z := by
    simp only [R,log,norm_neg,arg_neg_eq_arg_add_pi_of_im_neg hz,ofReal_add]
    ring
  refine ⟨differentiableOn_id.clog (fun _ hz => hz),
    ⟨L,d.add_const _,fun z hz => up z hz.2⟩,?_⟩
  intro W w F c agree
  have avoid (z : ℂ) (hz : z ∈ W) (neg : z.re < 0) (axis : z.im = 0) : False := by
    let P (t : ℝ) := z + (t : ℂ) * I
    let Q (t : ℝ) := z - (t : ℂ) * I
    have p : Tendsto P (𝓝[>] 0) (𝓝 z) := by
      simpa [P] using (show Continuous P by unfold P; fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    have q : Tendsto Q (𝓝[>] 0) (𝓝 z) := by
      simpa [Q] using (show Continuous Q by unfold Q; fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    have k := c.continuousAt (w.mem_nhds hz)
    have v := d.continuousOn.continuousAt (op.mem_nhds neg)
    have a : F z = L z := by
      apply tendsto_nhds_unique_of_eventuallyEq (k.tendsto.comp p)
        ((v.add continuousAt_const).tendsto.comp p)
      filter_upwards [p.eventually (w.mem_nhds hz),self_mem_nhdsWithin] with t ht pt
      have b : 0 < (P t).im := by simpa [P,axis] using (show 0 < t from pt)
      exact (agree ⟨ht,Or.inr b.ne'⟩).trans (up _ b).symm
    have b : F z = R z := by
      apply tendsto_nhds_unique_of_eventuallyEq (k.tendsto.comp q)
        ((v.sub continuousAt_const).tendsto.comp q)
      filter_upwards [q.eventually (w.mem_nhds hz),self_mem_nhdsWithin] with t ht pt
      have u : (Q t).im < 0 := by simpa [Q,axis] using (show 0 < t from pt)
      exact (agree ⟨ht,Or.inr u.ne⟩).trans (down _ u).symm
    have e := congrArg im (a.symm.trans b)
    simp [L,R] at e
    linarith [Real.pi_pos]
  intro z hz
  by_contra miss
  rw [mem_slitPlane_iff,not_or,not_lt,not_ne_iff] at miss
  have lim : Tendsto (fun t : ℝ => z - (t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    simpa using (show Continuous (fun t : ℝ => z - (t : ℂ)) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨t,ht,pt⟩ := ((lim.eventually (w.mem_nhds hz)).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0)).exists
  exact avoid _ ht (by simp; exact miss.1.trans_lt pt) (by simp [miss.2])
abbrev SlitLogContinuation := remark_2_1_3

abbrev p048_l25 {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) := Convex ℝ S
abbrev GeometricConvexity := @p048_l25

lemma barrier (h : patch U W V) {g : Space n → ℂ}
    (hd : DifferentiableOn ℂ g W) (hu : DifferentiableOn ℂ g U)
    (hn : ∀ x ∈ U, g x ≠ 0) : ∀ p ∈ W, g p ≠ 0 := by
  obtain ⟨o, ⟨q,hq⟩, sub, w, ext⟩ := h
  obtain ⟨F,dF,e⟩ := ext _ (hu.inv hn)
  have eq : EqOn (fun z => g z * F z) (fun _ => 1) W := by
    apply p025_l23 w (of_joint w.1 (hd.mul dF))
      (of_joint w.1 (differentiableOn_const _)) (sub hq).2
    filter_upwards [o.mem_nhds hq] with z hz
    rw [Pi.mul_apply,e hz, Pi.inv_apply, mul_inv_cancel₀ (hn z (sub hz).1)]
  intro p hp he
  have := eq hp
  simp [he] at this

theorem exercise_2_1_1 {U : Set (Space 1)} (h : Chapter00.p006_l08 U) :
    definition_2_1_1 U := by
  refine ⟨h, fun W V hp z hz => ?_⟩
  by_contra e
  apply barrier hp (g := fun x => x 0 - z 0) (by fun_prop) (by fun_prop) _ z hz (sub_self _)
  intro x hx eq
  have ex : x = z := by funext i; rw [Subsingleton.elim i (0 : Fin 1)]; exact sub_eq_zero.mp eq
  exact e (ex ▸ hx)
abbrev PlaneDomains := @exercise_2_1_1

theorem exercise_2_1_7 (h : Chapter00.p006_l08 U) (c : Convex ℝ U) :
    definition_2_1_1 U := by
  refine ⟨h, fun W V hp z hz => ?_⟩
  by_contra e
  obtain ⟨L,hL⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c h.1 e
  apply barrier hp (g := fun x => L x - L z) (by fun_prop) (by fun_prop) _ z hz (sub_self _)
  exact fun x hx he => (hL x hx).ne (congrArg RCLike.re (sub_eq_zero.mp he))
abbrev ConvexDomains := @exercise_2_1_7

theorem example_2_1_2 (n : ℕ) : definition_2_1_1 (UnitBall n) := by
  apply exercise_2_1_7 (p039_l08 n).1.1
  rw [unit_eq]
  exact (convex_ball _ _).linear_preimage ((euclid n).toLinearEquiv.toLinearMap.restrictScalars ℝ)
abbrev BallDomain := example_2_1_2

theorem exercise_2_1_3 (a : Space n) (r : Radius n) :
    definition_2_1_1 (definition_1_1_1 a r) := by
  have c : Convex ℝ (definition_1_1_1 a r) := fun x hx y hy s t hs ht e i =>
    convex_ball _ _ (hx i) (hy i) hs ht e
  exact exercise_2_1_7 ⟨box_open a r,c.isConnected ⟨a,fun i => mem_ball_self (r.property i)⟩⟩ c
abbrev PolydiscDomain := @exercise_2_1_3

lemma patch.enlarge {W' : Set (Space n)} (h : patch U W V) (s : U ⊆ W') : patch W' W V :=
  ⟨h.1,h.2.1,fun _ hx => ⟨s (h.2.2.1 hx).1,(h.2.2.1 hx).2⟩,
    h.2.2.2.1,fun f d => h.2.2.2.2 f (d.mono s)⟩

theorem exercise_2_1_2 {ι : Type*} (A : ι → Set (Space n))
    (hA : ∀ i, definition_2_1_1 (A i)) {x} (hx : x ∈ interior (⋂ i, A i)) :
    definition_2_1_1 (connectedComponentIn (interior (⋂ i, A i)) x) := by
  let B := interior (⋂ i, A i)
  have s := connectedComponentIn_subset B x
  refine ⟨⟨isOpen_interior.connectedComponentIn,
    ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩⟩,?_⟩
  intro W V h
  have t : W ⊆ B := interior_maximal (subset_iInter fun i =>
    (hA i).2 W V (h.enlarge (s.trans (interior_subset.trans (iInter_subset A i)))))
    h.2.2.2.1.1
  obtain ⟨z,hz⟩ := h.2.1
  rw [connectedComponentIn_eq (h.2.2.1 hz).1]
  exact h.2.2.2.1.2.isPreconnected.subset_connectedComponentIn (h.2.2.1 hz).2 t
abbrev InteriorIntersectionDomains := @exercise_2_1_2

-- Coordinate blocks are specified by a complex linear change of coordinates.
set_option maxHeartbeats 800000 in
theorem exercise_2_1_4 {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (e : Space n ≃L[ℂ] (∀ i, Space (m i))) (A : ∀ i, Set (Space (m i)))
    (hA : ∀ i, definition_2_1_1 (A i)) :
    definition_2_1_1 (e ⁻¹' Set.pi univ A) := by
  classical
  let D := e ⁻¹' Set.pi univ A
  have o : IsOpen D := (isOpen_set_pi (finite_univ) fun i _ => (hA i).1.1).preimage e.continuous
  have c : IsConnected D := by
    rw [show D = e.symm '' Set.pi univ A by
      ext z; constructor
      · exact fun hz => ⟨e z,hz,e.symm_apply_apply _⟩
      · rintro ⟨x,hx,rfl⟩; change e (e.symm x) ∈ Set.pi univ A; rwa [e.apply_symm_apply]]
    exact (isConnected_univ_pi.mpr fun i => (hA i).1.2).image _ e.symm.continuous.continuousOn
  refine ⟨⟨o,c⟩,?_⟩
  intro W V h
  obtain ⟨q,hq⟩ := h.2.1
  let C := connectedComponentIn (D ∩ W) q
  have qo : q ∈ C := mem_connectedComponentIn (h.2.2.1 hq)
  have s : C ⊆ D ∩ W := connectedComponentIn_subset _ _
  have oc : IsOpen C := (o.inter h.2.2.2.1.1).connectedComponentIn
  have dc : Chapter00.p006_l08 C := ⟨oc,⟨⟨q,qo⟩,isPreconnected_connectedComponentIn⟩⟩
  suffices W ⊆ C from this.trans (s.trans inter_subset_left)
  apply h.2.2.2.1.2.isPreconnected.subset_of_closure_inter_subset oc ⟨q,(s qo).2,qo⟩
  rintro p ⟨hp,pw⟩
  have pd : p ∈ D := by
    intro i _
    let P (x : Space n) := e x i
    let L (z : Space (m i)) := e.symm (Pi.single i z)
    have dl : Differentiable ℂ L := by
      apply e.symm.differentiable.comp
      apply differentiable_pi.mpr
      intro j
      by_cases hj : j = i
      · subst j; simp <;> fun_prop
      · simp [Pi.single_apply,hj] <;> fun_prop
    let B (x : Space n) (z : Space (m i)) := x + L (z - P x)
    have cont : Continuous (fun t : Space n × Space (m i) => B t.1 t.2) := by
      have := dl.continuous
      unfold B P; fun_prop
    have mem : B p (P p) ∈ W := by simpa [B,L]
    obtain ⟨S,hs,T,ht,st⟩ := mem_prod_iff.mp (show {t : Space n × Space (m i) |
        B t.1 t.2 ∈ W} ∈ 𝓝 p ×ˢ 𝓝 (P p) by
      rw [← nhds_prod_eq]; exact cont.continuousAt.preimage_mem_nhds
        (h.2.2.2.1.1.mem_nhds mem))
    obtain ⟨r,hr,rt⟩ := Metric.mem_nhds_iff.mp ht
    let R := ball (P p) r
    have dp : Differentiable ℂ P := by unfold P; fun_prop
    obtain ⟨x,⟨xs,xr⟩,xc⟩ := mem_closure_iff_nhds.mp hp _
      (inter_mem hs (dp.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)))
    have db : Differentiable ℂ (B x) :=
      (differentiable_const _).add (dl.comp (differentiable_id.sub_const _))
    let Y := R ∩ B x ⁻¹' C
    apply (hA i).2 R Y _ (mem_ball_self hr)
    have eq (z) : P (B x z) = z := by simp [P,B,L]
    refine ⟨isOpen_ball.inter (oc.preimage db.continuous),
      ⟨P x,xr,by simpa [B,L]⟩,fun z hz => ⟨?_,hz.1⟩,
      ⟨isOpen_ball,(convex_ball _ _).isConnected ⟨_,mem_ball_self hr⟩⟩,?_⟩
    · rw [← eq z]; exact (s hz.2).1 i trivial
    intro f df
    have d := df.comp dp.differentiableOn (show MapsTo P D (A i) from fun _ hx => hx i trivial)
    obtain ⟨F,dF,ef⟩ := h.2.2.2.2 _ d
    have ec := p025_l23 dc (of_joint oc (dF.mono (s.trans inter_subset_right)))
      (of_joint oc (d.mono (s.trans inter_subset_left))) qo
      (show F =ᶠ[𝓝 q] f ∘ P from (h.1.eventually_mem hq).mono fun _ hy => ef hy)
    exact ⟨F ∘ B x,dF.comp db.differentiableOn (fun z hz => st (show (x,z) ∈ S ×ˢ T from ⟨xs,rt hz⟩)),
      fun z hz => (ec hz.2).trans (congrArg f (eq z))⟩
  obtain ⟨r,hr,rs⟩ := Metric.mem_nhds_iff.mp ((o.inter h.2.2.2.1.1).mem_nhds ⟨pd,pw⟩)
  obtain ⟨y,hy,yc⟩ := mem_closure_iff.mp hp _ isOpen_ball (mem_ball_self hr)
  change p ∈ connectedComponentIn _ _
  rw [connectedComponentIn_eq yc]
  exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn hy rs (mem_ball_self hr)
abbrev BlockProductDomains := @exercise_2_1_4

theorem exercise_2_1_5_counterexample (n : ℕ) :
    definition_2_1_1 (UnitBall n) ∧ DifferentiableOn ℂ (fun _ : Space n => (0 : ℂ)) (UnitBall n) ∧
    ¬ definition_2_1_1 (regularSet (UnitBall n) (fun _ => 0)) := by
  refine ⟨example_2_1_2 n,differentiableOn_const _,?_⟩
  rintro ⟨⟨_,⟨x,_,hx⟩,_⟩,_⟩
  exact hx rfl
abbrev EmptyZeroComplement := exercise_2_1_5_counterexample

theorem exercise_2_1_5_nonzero (h : definition_2_1_1 U) {f : Space n → ℂ}
    (df : DifferentiableOn ℂ f U) (hne : ¬ EqOn f 0 U) :
    definition_2_1_1 (regularSet U f) := by
  have hf := of_joint h.1.1 df
  have ne : (regularSet U f).Nonempty := by
    by_contra e
    exact hne fun x hx => Classical.byContradiction fun hn => e ⟨x,hx,hn⟩
  refine ⟨⟨(p041_l37 h.1 hf hne).1,ne,exercise_1_6_5 h.1 hf⟩,?_⟩
  intro W V hp
  have s := h.2 W V (hp.enlarge inter_subset_left)
  exact fun z hz => ⟨s hz,barrier hp (df.mono s) (df.mono inter_subset_left)
    (fun _ hx => hx.2) z hz⟩
abbrev DeleteProperZeroSet := @exercise_2_1_5_nonzero

theorem p048_l28 :
    ∃ U : Set (Space 1), definition_2_1_1 U ∧ ¬ Convex ℝ U := by
  let L : Space 1 → ℂ := fun z => z 0
  have h : definition_2_1_1 (univ : Set (Space 1)) :=
    exercise_2_1_1 ⟨isOpen_univ,isConnected_univ⟩
  have e : ¬ EqOn L 0 univ := fun he => one_ne_zero (he (mem_univ 1))
  refine ⟨_,exercise_2_1_5_nonzero h (by unfold L; fun_prop) e,fun c => ?_⟩
  have b := c (show (1 : Space 1) ∈ regularSet univ L by simp [regularSet,L])
    (show (-1 : Space 1) ∈ regularSet univ L by simp [regularSet,L])
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simpa [regularSet,L] using b
abbrev NonconvexHolomorphicDomain := p048_l28

theorem p051_l06 {r : ℝ} (hr : 0 ≤ r) (t : r < 1) :
    let A := {z : Space 1 | r < ‖z 0‖ ∧ ‖z 0‖ < 1}
    DifferentiableOn ℂ (fun z : Space 1 => (z 0)⁻¹) A ∧
      ¬ p048_l32 A (UnitPolydisc 1) (fun z => (z 0)⁻¹) := by
  intro A
  have o : IsOpen A :=
    (isOpen_lt continuous_const (continuous_apply 0).norm).inter
      (isOpen_lt (continuous_apply 0).norm continuous_const)
  have d : DifferentiableOn ℂ (fun z : Space 1 => z 0) A := by fun_prop
  have ne (z) (hz : z ∈ A) := norm_pos_iff.mp (hr.trans_lt hz.1)
  refine ⟨d.inv ne,?_⟩
  rintro ⟨s,F,hf,e⟩
  obtain ⟨u,a,b⟩ := exists_between t
  have h : (fun _ : Fin 1 => (u : ℂ)) ∈ A := by simpa [A,abs_of_pos (hr.trans_lt a)] using And.intro a b
  have H : EqOn (fun z => z 0 * F z) (fun _ => 1) (UnitPolydisc 1) := by
    apply p025_l23 ⟨isOpen_ball,isConnected_ball one_pos⟩
      (of_joint isOpen_ball ((show DifferentiableOn ℂ (fun z : Space 1 => z 0)
        (UnitPolydisc 1) by fun_prop).mul hf)) (of_joint isOpen_ball (differentiableOn_const _)) (s h)
    filter_upwards [o.mem_nhds h] with z hz
    rw [Pi.mul_apply,e hz,mul_inv_cancel₀ (ne z hz)]
  simpa using H (mem_ball_self one_pos)
abbrev ReciprocalShellObstruction := @p051_l06

abbrev p050_l35 := @exercise_1_2_21
abbrev NoIsolatedZeros := @p050_l35

abbrev p050_l36 := @p027_l34
abbrev NoIsolatedPoles := @p050_l36

abbrev p051_l08 := @exercise_1_6_6
abbrev ZeroSetsNotCompact := @p051_l08

namespace FlatBoundary
open Complex
open scoped ContDiff

private def halfPlane : Set ℂ := {z | 0 ≤ z.re}
private def u (z : ℂ) := z.sqrt⁻¹
private def weight (m : ℕ) (z : ℂ) := if z = 0 then 0 else u z ^ m * exp (-u z)

private lemma square (z : ℂ) : u z ^ 2 = z⁻¹ := by
  rw [u,inv_pow]
  simp [Complex.sqrt]

-- The reciprocal square root stays in a sector on which its real part
-- grows at least as fast as half its modulus.
private lemma sector {z : ℂ} (hz : z ∈ halfPlane) : ‖u z‖ ≤ 2 * (u z).re := by
  have hr : 0 ≤ (u z).re := by
    simp only [u,inv_re,Complex.sqrt,cpow_inv_two_re]
    exact div_nonneg (Real.sqrt_nonneg _) (normSq_nonneg _)
  have q : 0 ≤ (u z ^ 2).re := by
    rw [square,inv_re]
    exact div_nonneg hz (normSq_nonneg _)
  rw [sq,mul_re] at q
  rw [norm_eq_sqrt_sq_add_sq]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (u z).re]⟩)

private lemma decay (m : ℕ) : Tendsto (weight m) (𝓝[halfPlane \ {0}] 0) (𝓝 0) := by
  have large : Tendsto (fun z => ‖u z‖) (𝓝[≠] 0) atTop := by
    apply (Real.tendsto_sqrt_atTop.comp tendsto_norm_inv_nhdsNE_zero_atTop).congr
    intro z
    simp only [comp_apply,← square,norm_pow,Real.sqrt_sq (norm_nonneg _)]
  have grows : Tendsto (fun z => (u z).re) (𝓝[halfPlane \ {0}] 0) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have sub : halfPlane \ {0} ⊆ ({0} : Set ℂ)ᶜ := fun _ hw => hw.2
    filter_upwards [self_mem_nhdsWithin,
      (large.mono_left (nhdsWithin_mono _ sub)).eventually (eventually_ge_atTop (2 * b))]
      with z hz bound
    exact le_of_mul_le_mul_left (bound.trans (sector hz.1)) two_pos
  apply squeeze_zero_norm' (a := fun z => (2 : ℝ) ^ m * ((u z).re ^ m * Real.exp (-(u z).re)))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have b := sector hz.1
    rw [weight,if_neg (show z ≠ 0 from hz.2),norm_mul,norm_pow,norm_exp,neg_re,
      ← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b _) (Real.exp_pos _).le
  simpa only [comp_def,mul_zero] using
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp grows).const_mul (2 ^ m)

private lemma derivative (m : ℕ) (z : ℂ) (hz : z ∈ halfPlane) :
    HasDerivWithinAt (weight m)
      ((weight (m+3) z - m * weight (m+2) z) / 2) halfPlane z := by
  by_cases zero : z = 0
  · subst z
    simp only [show ∀ k, weight k 0 = 0 by simp [weight],mul_zero,sub_zero,zero_div]
    apply hasDerivWithinAt_iff_tendsto_slope.mpr
    apply (decay (m+2)).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have ne : w ≠ 0 := hw.2
    simp [slope_def_field,weight,ne,pow_add,square]
    ring
  have slit : z ∈ slitPlane := by
    rcases (show 0 ≤ z.re from hz).eq_or_lt with e|h
    · exact Or.inr (fun im => zero (Complex.ext e.symm im))
    exact Or.inl h
  have nz : z.sqrt ≠ 0 := fun h => by
    have eq := square z
    simp [u,h] at eq
    exact zero eq.symm
  have root : HasDerivAt Complex.sqrt (u z / 2) z := by
    have d := hasDerivAt_sqrt slit
    rwa [neg_div,one_div,cpow_neg] at d
  have du : HasDerivAt u (-(u z ^ 3) / 2) z := by
    apply (root.inv nz).congr_deriv
    unfold u
    ring
  have dw := ((du.pow m).mul du.neg.cexp).congr_of_eventuallyEq
    (f₁ := weight m) (by
      filter_upwards [eventually_ne_nhds zero] with w hw
      simp [weight,hw])
  apply dw.hasDerivWithinAt.congr_deriv
  simp only [weight,if_neg zero]
  cases m <;> simp [pow_succ] <;> ring

-- Every derivative introduces only finitely many additional factors of
-- the reciprocal root. Induct on the regularity of all weights at once.
private lemma smooth (m : ℕ) : ContDiffOn ℂ ∞ (weight m) halfPlane := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing m with
  | zero =>
    exact contDiffOn_zero.mpr fun z hz => (derivative m z hz).continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mpr
    intro z hz
    let derivativeValue (w : ℂ) := (weight (m+3) w - m * weight (m+2) w) / 2
    have regular : ContDiffOn ℂ k derivativeValue halfPlane :=
      ((ih _).sub (contDiffOn_const.mul (ih _))).div_const _
    refine ⟨halfPlane,by rw [insert_eq_of_mem hz]; exact self_mem_nhdsWithin,by simp,
      fun w => (ContinuousLinearMap.id ℂ ℂ).smulRight (derivativeValue w),
      fun w hw => (derivative m w hw).hasFDerivWithinAt,?_⟩
    exact contDiffOn_const.smulRight regular

-- Along the positive real axis division by any power still gives
-- limit zero. A nonzero analytic germ has a finite order of vanishing.
private lemma notAnalytic {g : ℂ → ℂ} (a : AnalyticAt ℂ g 0)
    (agreement : ∀ᶠ t : ℝ in 𝓝[>] 0, g t = weight 0 t) : False := by
  have tends : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ofReal_zero] using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have nz : ¬ ∀ᶠ z in 𝓝 0, g z = 0 := by
    intro h
    obtain ⟨t,⟨eq,ht⟩,zero⟩ := ((agreement.and pos).and (tends.eventually h)).exists
    simp [eq,weight,ofReal_ne_zero.mpr ht.ne',exp_ne_zero] at zero
  obtain ⟨k,G,b,n,e⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nz
  have inside : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[halfPlane \ {0}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tends,pos.mono fun t ht => ⟨ht.le,ofReal_ne_zero.mpr ht.ne'⟩⟩
  have vanishes : Tendsto (fun t : ℝ => G t) (𝓝[>] 0) (𝓝 0) := by
    apply ((decay (2*k)).comp inside).congr'
    filter_upwards [agreement,pos,tends.eventually e] with t eq ht h
    have ne := ofReal_ne_zero.mpr ht.ne'
    simp only [comp_apply,weight,if_neg ne,pow_mul,square,inv_pow]
    simp only [eq,weight,if_neg ne,pow_zero,one_mul,sub_zero,smul_eq_mul] at h
    rw [h,inv_mul_cancel_left₀ (pow_ne_zero _ ne)]
  exact n (tendsto_nhds_unique (b.continuousAt.tendsto.comp tends) vanishes)

end FlatBoundary

open FlatBoundary in
open scoped ContDiff in
theorem exercise_2_1_6_a {p : Space n} (hp : p ∈ frontier (UnitBall n)) :
    ∃ f : Space n → ℂ, DifferentiableOn ℂ f (UnitBall n) ∧
      ContDiffOn ℝ ∞ f (closure (UnitBall n)) ∧
      ¬ ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ F, DifferentiableOn ℂ F W ∧ EqOn F f (W ∩ UnitBall n) := by
  have normp : ‖euclid n p‖ = 1 := (norm_euclid p).trans (p034_l16.mp hp)
  obtain ⟨L,normL,value⟩ := exists_dual_vector ℂ (euclid n p) (by rw [normp]; exact one_ne_zero)
  let ξ (z : Space n) := 1 - L (euclid n z)
  have range : MapsTo ξ (closure (UnitBall n)) halfPlane := by
    intro z hz
    have bound := L.le_opNorm (euclid n z)
    rw [normL,one_mul,norm_euclid] at bound
    change 0 ≤ (1 - L (euclid n z)).re
    rw [Complex.sub_re,Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (bound.trans (ball_closure.mp hz)))
  have regular : ContDiff ℂ ∞ ξ := by unfold ξ; fun_prop
  have smoothClosed := (smooth 0).comp regular.contDiffOn range
  refine ⟨weight 0 ∘ ξ,(smoothClosed.differentiableOn (by simp)).mono subset_closure,
    smoothClosed.restrict_scalars ℝ,?_⟩
  rintro ⟨W,o,hw,F,d,eq⟩
  let radius (t : ℂ) := (1 - t) • p
  have dr : Differentiable ℂ radius := by unfold radius; fun_prop
  have near : radius ⁻¹' W ∈ 𝓝 0 :=
    dr.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds (by simpa [radius] using hw))
  have a : AnalyticAt ℂ (F ∘ radius) 0 :=
    (d.comp dr.differentiableOn (mapsTo_preimage _ _)).analyticAt near
  apply notAnalytic a
  have tends : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin,tends near,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t pos hW small
  have ball : radius t ∈ UnitBall n := by
    rw [unit_eq,mem_preimage,mem_ball,dist_zero_right]
    change ‖euclid n ((1 - (t : ℂ)) • p)‖ < 1
    rw [map_smul,norm_smul,normp,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr small)]
    exact sub_lt_self _ pos
  rw [comp_apply,eq ⟨hW,ball⟩,comp_apply]
  simp [ξ,radius,value,normp]
abbrev SmoothPrescribedBoundarySingularity := @exercise_2_1_6_a

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
