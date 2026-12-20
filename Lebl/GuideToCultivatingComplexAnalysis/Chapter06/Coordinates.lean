import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Riemann
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Images
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homotopy
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Topology
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology Real
variable {U V : Set ℂ} {p q : ℂ} {f : ℂ → ℂ}

theorem p156_l32 (s : Simply U) : Nonempty (U ≃ₜ disc) := by
  by_cases v : U = univ
  · rw [v,unitDisc]
    exact ⟨(Homeomorph.Set.univ ℂ).trans Homeomorph.unitBall⟩
  obtain ⟨p,hp⟩ := s.1.2.nonempty
  obtain ⟨f,⟨b,_,_⟩,_⟩ := theorem_6_3_1 s v hp
  obtain ⟨g,c,i⟩ := inverseBio b
  exact ⟨{
    toFun := fun x => ⟨f x,b.1.mapsTo x.property⟩
    invFun := fun y => ⟨g y,c.1.mapsTo y.property⟩
    left_inv := fun x => Subtype.ext (i.1 x.property)
    right_inv := fun y => Subtype.ext (i.2 y.property)
    continuous_toFun := (proposition_2_1_3 b.2.1).restrict.subtype_mk _
    continuous_invFun := (proposition_2_1_3 c.2.1).restrict.subtype_mk _ }⟩
abbrev TopologicalDiscCoordinates := @p156_l32

def band : Set ℂ := {z | -1 < z.im ∧ z.im < 1}
def quadrant : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}
def stripStep (z : ℂ) := (π/2 : ℝ) * (z+I)

private lemma cayAtCenter : HasDerivAt cay (1/(2*I)) I := by
  have m : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  have d := ((hasDerivAt_id' I).sub_const I).div ((hasDerivAt_id' I).add_const I) m
  change HasDerivAt cay ((1*(I+I)-(I-I)*1)/(I+I)^2) I at d
  rw [show (1*(I+I)-(I-I)*1)/(I+I)^2 = 1/(2*I) by
    rw [← two_mul]; field_simp [I_ne_zero] <;> ring] at d
  exact d

private lemma stripAffine : Biholomorphism stripStep band strip := by
  let g := fun z : ℂ => z/((π/2 : ℝ):ℂ)-I
  have n : ((π/2 : ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have l : LeftInvOn g stripStep band := fun z _ => by simp [g,stripStep,n] <;> field_simp
  have r : RightInvOn g stripStep Chapter02.strip := fun z _ => by simp [g,stripStep,n] <;> field_simp
  have e (z : ℂ) : z ∈ band ↔ stripStep z ∈ Chapter02.strip := by
    have k : (stripStep z).im = π/2*(z.im+1) := by simp [stripStep]
    simp only [band,Chapter02.strip,mem_setOf,k]
    rw [show π/2*(z.im+1) < π ↔ z.im+1 < 2 by
      simpa only [show π/2*2 = π by ring] using
        (mul_lt_mul_iff_right₀ (by positivity : 0 < π/2) :
          π/2*(z.im+1) < π/2*2 ↔ z.im+1 < 2),mul_pos_iff_of_pos_left (by positivity)]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  exact ⟨⟨fun _ h => (e _).mp h,l.injOn,r.surjOn (fun w h =>
    (e _).mpr (by rw [r h]; exact h))⟩,fun _ _ => by unfold stripStep; fun_prop,
    g,⟨l,r⟩,fun _ _ => by unfold g; fun_prop⟩

theorem exercise_6_3_2_a : RiemannMap band 0 ((cay ∘ exp) ∘ stripStep) := by
  have e : exp (stripStep 0) = I := by simp [stripStep,exp_pi_div_two_mul_I]
  have d : HasDerivAt stripStep (↑(π/2:ℝ) : ℂ) 0 := by
    unfold stripStep; simpa using! ((hasDerivAt_id' (0:ℂ)).add_const I).const_mul (↑(π/2:ℝ) : ℂ)
  have t := (Complex.hasDerivAt_exp (stripStep 0)).comp 0 d
  have b : HasDerivAt cay (1/(2*I)) (exp (stripStep 0)) := by
    rw [e]; exact cayAtCenter
  refine ⟨composeBio stripAffine exercise_2_2_15_b,by simp [e,cay],π/4,by positivity,
    (b.comp 0 t).deriv.trans ?_⟩
  rw [e]
  push_cast
  field_simp [I_ne_zero] <;> ring
abbrev StripCoordinates := exercise_6_3_2_a

lemma quadrantSquare : Biholomorphism (fun z => z^2) quadrant upper := by
  obtain ⟨b,d,g,i,D⟩ := exercise_2_2_16_b
  have k : upper ⊆ slitPlane := fun _ h => Or.inr (ne_of_gt h)
  have s : quadrant ⊆ right := fun _ h => h.1
  have e (z : ℂ) (h : z ∈ right) : z ∈ quadrant ↔ z^2 ∈ upper := by
    have r : 0 < z.re := h
    simp only [quadrant,upper,mem_setOf,sq,mul_im,r,true_and]
    rw [mul_comm z.im,← two_mul,← mul_assoc,mul_pos_iff_of_pos_left (by positivity)]
  refine ⟨⟨fun _ h => (e _ (s h)).mp h,b.injOn.mono s,?_⟩,fun _ h => d _ (s h),
    g,⟨i.1.mono s,i.2.mono k⟩,fun _ h => D _ (k h)⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := b.surjOn (k hw)
  exact ⟨z,(e _ hz).mpr hw,rfl⟩

def corner := (1+I)/((Real.sqrt 2:ℝ):ℂ)
def squareCayley (z : ℂ) := cay (z^2)

private lemma rootSq : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private lemma cornerSq : corner^2 = I := by
  rw [corner,div_pow,rootSq,add_sq,I_sq]
  ring

private lemma squareAtCorner : HasDerivAt squareCayley (corner/I) corner := by
  have h : HasDerivAt cay (1/(2*I)) (corner^2) := by rw [cornerSq]; exact cayAtCenter
  have t := h.comp corner (hasDerivAt_pow 2 corner)
  have e : 1/(2*I)*(((2:ℕ):ℂ)*corner^((2:ℕ)-1)) = corner/I := by
    norm_num
    <;> field_simp [I_ne_zero] <;> ring
  rw [e] at t
  exact t

theorem exercise_6_3_2_b :
    RiemannMap quadrant corner (fun z => corner * squareCayley z) := by
  have n : ‖corner‖ = 1 := by
    have h : ‖corner‖^2 = 1 := by rw [← norm_pow,cornerSq,norm_I]
    nlinarith [norm_nonneg corner]
  refine ⟨composeBio (composeBio quadrantSquare p035_l15) (Chapter03.rotation n),
    by simp [squareCayley,cornerSq,cay],1,one_pos,(squareAtCorner.const_mul corner).deriv.trans ?_⟩
  rw [← mul_div_assoc,← sq,cornerSq,div_self I_ne_zero,ofReal_one]
abbrev QuadrantCoordinates := exercise_6_3_2_b

def toCorner (z : ℂ) := I*(1-z)/(1+z)

theorem exercise_6_3_2_c_hint : Biholomorphism toCorner halfDisc quadrant := by
  have H (z : ℂ) (n : 1+z ≠ 0) : z ∈ halfDisc ↔ toCorner z ∈ quadrant := by
    have d := normSq_pos.mpr n
    have r : (toCorner z).re = (2*z.im)/normSq (1+z) := by
      unfold toCorner; rw [div_re]; simp; ring
    have j : (toCorner z).im = (1-‖z‖^2)/normSq (1+z) := by
      unfold toCorner; rw [div_im,← normSq_eq_norm_sq,normSq_apply]; simp [normSq_apply]; ring
    simp only [halfDisc,quadrant,mem_setOf,r,j,lt_div_iff₀ d,zero_mul]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith [norm_nonneg z]
  have n {z} (h : z ∈ halfDisc) : 1+z ≠ 0 := by
    intro e
    have q := congrArg im e
    simp at q
    exact h.2.ne' q
  let g := fun w : ℂ => (I-w)/(I+w)
  have m {w} (h : w ∈ quadrant) : I+w ≠ 0 := by
    intro e
    have q := congrArg re e
    simp at q
    exact h.1.ne' q
  have k {w} (h : w ∈ quadrant) : 1+g w ≠ 0 := by
    rw [show 1+g w = 2*I/(I+w) by unfold g; field_simp [m h]; ring]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (m h)
  have r : RightInvOn g toCorner quadrant := by
    intro w hw; unfold toCorner; rw [div_eq_iff (k hw)]
    unfold g; field_simp [m hw]; ring
  have l : LeftInvOn g toCorner halfDisc := by
    intro z hz; unfold g; rw [div_eq_iff (m ((H _ (n hz)).mp hz))]
    unfold toCorner; field_simp [n hz]; ring
  exact ⟨⟨fun _ h => (H _ (n h)).mp h,l.injOn,r.surjOn (fun w h =>
      (H _ (k h)).mpr (by rw [r h]; exact h))⟩,
    fun _ h => ((differentiableAt_const I).mul
      ((differentiableAt_const 1).sub differentiableAt_fun_id)).div
      ((differentiableAt_const 1).add differentiableAt_fun_id) (n h),
    g,⟨l,r⟩,fun _ h => ((differentiableAt_const I).sub differentiableAt_fun_id).div
      ((differentiableAt_const I).add differentiableAt_fun_id) (m h)⟩
abbrev ReflectedInverseCayley := exercise_6_3_2_c_hint

def halfCenter := ((Real.sqrt 2:ℝ)-1 : ℝ) * I

theorem exercise_6_3_2_c :
    RiemannMap halfDisc halfCenter (fun z => -1 * squareCayley (toCorner z)) := by
  let s : ℂ := ↑(Real.sqrt 2)
  have r : s^2 = 2 := rootSq
  have a : 0 < Real.sqrt 2 - 1 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have j : s ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have k : s - 1 ≠ 0 := by simpa [s] using ofReal_ne_zero.mpr a.ne'
  have h : halfCenter = (s-1)*I := by simp [halfCenter,s]
  have n : 1 + halfCenter ≠ 0 := by
    intro t
    have v := congrArg re t
    simp [halfCenter] at v
  have e : toCorner halfCenter = corner := by
    rw [toCorner,corner,div_eq_div_iff n j,h]
    linear_combination r - (s^2-1)*I_sq
  have t : (1+halfCenter)^2 = 2*(s-1)*(1+I) := by
    rw [h]
    linear_combination -r + (s-1)^2*I_sq
  have d : HasDerivAt toCorner (-2*I/(1+halfCenter)^2) halfCenter := by
    have u := ((hasDerivAt_const halfCenter (1:ℂ)).sub (hasDerivAt_id' halfCenter)).const_mul I
    have v := u.div ((hasDerivAt_id' halfCenter).const_add 1) n
    change HasDerivAt toCorner ((I*(0-1)*(1+halfCenter)-I*(1-halfCenter)*1)/(1+halfCenter)^2)
      halfCenter at v
    rwa [show I*(0-1)*(1+halfCenter)-I*(1-halfCenter)*1 = -2*I by ring] at v
  have l : HasDerivAt squareCayley (corner/I) (toCorner halfCenter) := by
    rw [e]; exact squareAtCorner
  have bio := composeBio (composeBio exercise_6_3_2_c_hint (composeBio quadrantSquare p035_l15))
    (Chapter03.rotation (u := -1) (by simp))
  refine ⟨bio,by simp [e,squareCayley,cornerSq,cay],
    1/(Real.sqrt 2*(Real.sqrt 2-1)),by positivity,
    ((l.comp halfCenter d).const_mul (-1)).deriv.trans ?_⟩
  have m : 1+I ≠ 0 := fun v => by simpa using congrArg re v
  rw [t,corner]
  push_cast
  change -1 * ((1+I)/s/I * (-2*I/(2*(s-1)*(1+I)))) = 1/(s*(s-1))
  field_simp [I_ne_zero] <;> ring
abbrev HalfDiscCoordinates := exercise_6_3_2_c

theorem exercise_6_3_3 (s : Simply V) (v : V ≠ univ) (d : Differentiable ℂ f)
    (m : MapsTo f univ V) : ∀ z, f z = f 0 := by
  obtain ⟨g,⟨a,_,_⟩,_⟩ := theorem_6_3_1 s v (m (mem_univ 0))
  obtain ⟨_,e⟩ := boundedConstant (f := g ∘ f)
    (fun z => (a.2.1 _ (m (mem_univ z))).comp z (d z)) (M := 1)
    (fun z => (show ‖g (f z)‖ < 1 from a.1.mapsTo (m (mem_univ z))).le)
  exact fun z => a.1.injOn (m trivial) (m trivial) ((e z).trans (e 0).symm)
abbrev EntireIntoProperSimplyConnected := @exercise_6_3_3

theorem exercise_6_3_4 (s : Simply U) (hp : p ∈ U) (hq : q ∈ U) :
    ∃ f ∈ Automorphisms U, f p = q := by
  by_cases v : U = univ
  · subst U; exact ⟨_,exercise_2_2_14 1 (q-p) one_ne_zero,by ring⟩
  obtain ⟨f,⟨a,z,_⟩,_⟩ := theorem_6_3_1 s v hp
  obtain ⟨g,⟨b,w,_⟩,_⟩ := theorem_6_3_1 s v hq
  obtain ⟨h,c,i⟩ := inverseBio b
  exact ⟨_,composeBio a c,by rw [Function.comp_apply,z,← w,i.1 hq]⟩
abbrev TransitiveAction := @exercise_6_3_4

theorem exercise_6_3_5_a (s : Simply U) (v : U ≠ univ) (hp : p ∈ U) (hq : q ∈ U)
    (n : p ≠ q) (d : Holomorphic f U) (m : MapsTo f U U) (r : f p = p) (t : f q = q) :
    EqOn f id U := by
  obtain ⟨g,⟨b,w,_⟩,_⟩ := theorem_6_3_1 s v hp
  obtain ⟨h,c,i⟩ := inverseBio b
  let F := g ∘ f ∘ h
  have D : Holomorphic F disc := fun z hz =>
    (b.2.1 _ (m (c.1.mapsTo hz))).comp z ((d _ (c.1.mapsTo hz)).comp z (c.2.1 z hz))
  have a : g q ≠ 0 := fun e => n (b.1.injOn hp hq (w.trans e.symm))
  have k : F (g q) = g q := by simp [F,i.1 hq,t]
  obtain ⟨θ,e⟩ := (lemma_3_5_1 D (b.1.mapsTo.comp (m.comp c.1.mapsTo))
    (by simp [F,show h 0 = p by rw [← w,i.1 hp],r,w])).2.2
      (.inl ⟨_,b.1.mapsTo hq,a,congrArg norm k⟩)
  have j : exp (θ*I) = 1 := mul_right_cancel₀ a
    ((e _ (b.1.mapsTo hq)).symm.trans (k.trans (one_mul _).symm))
  intro x hx
  apply b.1.injOn (m hx) hx
  simpa [F,i.1 hx,j] using e _ (b.1.mapsTo hx)
abbrev TwoFixedPoints := @exercise_6_3_5_a

theorem exercise_6_3_5_b : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 0 ∧
    f 1 = 1 ∧ f 2 ≠ 2 :=
  ⟨fun z => z^2,by fun_prop,by norm_num,by norm_num,by norm_num⟩
abbrev SquaringFixesTwo := exercise_6_3_5_b

theorem p160_l07 (b : Biholomorphism f U disc) {a c : ℝ} (l : a ≤ c)
    {g : C(Icc a c,ℂ)} (k : LoopIn U l g) :
    ∃ p ∈ U, FreeHomotopy U l g (.const _ p) := by
  obtain ⟨h,d,i⟩ := inverseBio b
  let H := fun x : unitInterval × Icc a c => (1-(x.1:ℝ)) • f (g x.2)
  have m (x) : H x ∈ disc := by
    change ‖(1-(x.1:ℝ)) • f (g x.2)‖ < 1
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr x.1.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ x.1.property.1)).trans_lt
      (b.1.mapsTo (k.2 _))
  have e : Continuous (f ∘ g) :=
    (proposition_2_1_3 b.2.1).comp_continuous g.continuous k.2
  have C : Continuous H := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (e.comp continuous_snd)
  refine ⟨h 0,d.1.mapsTo zeroDisc,⟨{
    toFun := h ∘ H
    continuous_toFun := (proposition_2_1_3 d.2.1).comp_continuous C m
    map_zero_left := fun t => by simp [H,i.1 (k.2 t)]
    map_one_left := fun _ => by simp [H]
    prop' := fun u => ⟨by simp [H,k.1],fun t => d.1.mapsTo (m (u,t))⟩ }⟩⟩
abbrev ConjugatedRadialContraction := @p160_l07

/-- The converse deferred on p. 113: transport a radial contraction through a Riemann map. -/
theorem p113_l04 (simplyConnected : Simply U) : ContractsLoops U := by
  by_cases wholePlane : U = univ
  · subst U; exact example_4_5_11.1
  have domain : PlaneDomain U := simplyConnected.1
  obtain ⟨p, pointInDomain⟩ := domain.2.nonempty
  obtain ⟨f, ⟨mapToDisc, _, _⟩, _⟩ := theorem_6_3_1 simplyConnected wholePlane pointInDomain
  exact ⟨domain, fun orderedEndpoints _ loopInDomain =>
    p160_l07 mapToDisc orderedEndpoints loopInDomain⟩
abbrev SimplyConnectedLoopsContract := @p113_l04

theorem corollary_6_3_5 : ContractsLoops U ↔ Simply U :=
  ⟨proposition_4_5_10, p113_l04⟩
abbrev PlaneSimpleConnectivity := @corollary_6_3_5

theorem exercise_6_3_10 : ContractsLoops slitPlane :=
  exercise_4_5_5 isOpen_slitPlane ⟨1,one_mem_slitPlane,starConvex_one_slitPlane⟩
abbrev DirectSlitContraction := exercise_6_3_10

theorem exercise_6_3_16_b {k : ℕ} (u : PlaneDomain U) (h : 2 ≤ k)
    (b : HasRoots U k) : Simply U := (p102_l60 u h).mpr b
abbrev UniversalRootCriterion := @exercise_6_3_16_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
