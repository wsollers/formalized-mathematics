import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Principles
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.RiemannMapping

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Metric Complex Function Filter
open scoped Topology ComplexConjugate
local notation "𝔻" => ball (0 : ℂ) 1
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ}

theorem lemma_B_12_i (d : DifferentiableOn ℂ f 𝔻) (m : MapsTo f 𝔻 𝔻) (e : f 0 = 0)
    {z} (hz : z ∈ 𝔻) : ‖f z‖ ≤ ‖z‖ :=
  norm_le_norm_of_mapsTo_ball d (m.mono_right ball_subset_closedBall) e (mem_ball_zero_iff.mp hz)
abbrev SchwarzContraction := @lemma_B_12_i

theorem lemma_B_12_ii (d : DifferentiableOn ℂ f 𝔻) (m : MapsTo f 𝔻 𝔻) (e : f 0 = 0) :
    ‖deriv f 0‖ ≤ 1 :=
  norm_deriv_le_one_of_mapsTo_ball d (by rw [e]; exact m.mono_right ball_subset_closedBall) one_pos
abbrev SchwarzDerivative := @lemma_B_12_ii

theorem lemma_B_12_rigid (d : DifferentiableOn ℂ f 𝔻) (m : MapsTo f 𝔻 𝔻) (e : f 0 = 0)
    (h : (∃ z ∈ 𝔻, z ≠ 0 ∧ ‖f z‖ = ‖z‖) ∨ ‖deriv f 0‖ = 1) :
    ∃ θ : ℝ, EqOn f (fun z => exp (θ * I) * z) 𝔻 := by
  have t : ∃ z ∈ 𝔻, ‖dslope f 0 z‖ = 1 / 1 := by
    rcases h with ⟨z,hz,ne,l⟩|l
    · exact ⟨z,hz,by rw [dslope_of_ne _ ne,slope_def_field,e,sub_zero,sub_zero,
        norm_div,l,div_self (norm_ne_zero_iff.mpr ne),one_div,inv_one]⟩
    exact ⟨0,mem_ball_self one_pos,by simpa [dslope_same] using l⟩
  obtain ⟨c,hc,q⟩ := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' d
    (by rw [e]; exact m.mono_right ball_subset_closedBall) t
  obtain ⟨θ,r⟩ := (Complex.norm_eq_one_iff c).mp (by simpa using hc)
  exact ⟨θ,fun z hz => by simpa [e,r,smul_eq_mul,mul_comm] using q hz⟩
abbrev SchwarzRigidity := @lemma_B_12_rigid

abbrev theorem_B_13 := @Chapter01.theorem_1_4_2
abbrev RiemannMap := @theorem_B_13

def p208_l20 (U V : Set ℂ) (f : ℂ → ℂ) :=
  DifferentiableOn ℂ f U ∧ BijOn f U V ∧ DifferentiableOn ℂ (invFunOn f U) V
abbrev Biholomorphic := p208_l20
abbrev p208_l21 := Biholomorphic 𝔻 𝔻
abbrev DiscAutomorphism := p208_l21

private lemma inverse_near (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (p : a ∈ U) (h : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, g (f a) = a ∧ ∀ᶠ w in 𝓝 (f a),
      g w ∈ U ∧ f (g w) = w ∧ DifferentiableAt ℂ g w := by
  let L := deriv f a • (1 : ℂ →L[ℂ] ℂ)
  have l : HasFDerivAt f L a := hasFDerivAt_iff_hasDerivAt.mpr
    (by simpa [L] using (d.differentiableAt (o.mem_nhds p)).hasDerivAt)
  obtain ⟨g,u,v⟩ := Chapter01.local_inverse o d p l
    (fun x y e => mul_left_cancel₀ h (by simpa [L] using e))
  exact ⟨g,u.self_of_nhds,(v.self_of_nhds.2.continuousAt.eventually
    (o.eventually_mem (show g (f a) ∈ U by rw [u.self_of_nhds]; exact p))).and v⟩

theorem theorem_B_15_ii (o : IsOpen U) (q : IsOpen V) (d : DifferentiableOn ℂ f U)
    (m : MapsTo f U V) (p : a ∈ U) (h : deriv f a ≠ 0) :
    ∃ W ⊆ V, IsOpen W ∧ f a ∈ W ∧ ∃ g : ℂ → ℂ, g (f a) = a ∧ DifferentiableOn ℂ g W ∧
      MapsTo g W U ∧ InjOn g W ∧ RightInvOn g f W := by
  obtain ⟨g,b,t⟩ := inverse_near o d p h
  obtain ⟨W,s,w,u⟩ := _root_.mem_nhds_iff.mp (t.and (q.eventually_mem (m p)))
  have r : RightInvOn g f W := fun _ hy => (s hy).1.2.1
  exact ⟨W,fun _ hy => (s hy).2,w,u,g,b,fun _ hy => (s hy).1.2.2.differentiableWithinAt,
    fun _ hy => (s hy).1.1,fun x hx y hy e => (r hx).symm.trans ((congrArg f e).trans (r hy)),r⟩
abbrev LocalHolomorphicInverse := @theorem_B_15_ii

theorem theorem_B_15_i (o : IsOpen U) (q : IsOpen V) (d : DifferentiableOn ℂ f U)
    (b : BijOn f U V) : Biholomorphic U V f ∧ ∀ x ∈ U, deriv f x ≠ 0 ∧
      deriv (invFunOn f U) (f x) = 1 / deriv f x := by
  have nz := fun x hx => Chapter01.p044_l19 o d b.injOn (a := x) hx
  have g : DifferentiableOn ℂ (invFunOn f U) V := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := b.surjOn hy
    obtain ⟨G,_,t⟩ := inverse_near o d hx (nz x hx)
    refine (t.self_of_nhds.2.2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [t] with w hw
    exact b.injOn (invFunOn_mem ⟨G w,hw.1,hw.2.1⟩) hw.1
      ((invFunOn_eq ⟨G w,hw.1,hw.2.1⟩).trans hw.2.1.symm)
  refine ⟨⟨d,b,g⟩,fun x hx => ⟨nz x hx,(eq_div_iff (nz x hx)).mpr ?_⟩⟩
  have t : invFunOn f U ∘ f =ᶠ[𝓝 x] id :=
    (o.eventually_mem hx).mono fun _ hz => b.injOn.leftInvOn_invFunOn hz
  exact ((g.differentiableAt (q.mem_nhds (b.mapsTo hx))).hasDerivAt.comp x
    (d.differentiableAt (o.mem_nhds hx)).hasDerivAt).unique
      ((hasDerivAt_id x).congr_of_eventuallyEq t)
abbrev GlobalHolomorphicInverse := @theorem_B_15_i

private lemma shift {b : ℂ} (h : b ∈ 𝔻) :
    DifferentiableOn ℂ (Chapter01.p039_l44 b) 𝔻 ∧ BijOn (Chapter01.p039_l44 b) 𝔻 𝔻 := by
  have u (z) (hz : z ∈ 𝔻) := Chapter01.disc_shift (mem_ball_zero_iff.mp h) (mem_ball_zero_iff.mp hz)
  have m : MapsTo (Chapter01.p039_l44 b) 𝔻 𝔻 := fun _ hz => mem_ball_zero_iff.mpr (u _ hz).2.1
  refine ⟨?_,m,fun x hx y hy e => ?_,fun y hy => ⟨_,m hy,(u y hy).2.2⟩⟩
  · unfold Chapter01.p039_l44
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) (fun _ hz => (u _ hz).1)
  exact (u x hx).2.2.symm.trans ((congrArg (Chapter01.p039_l44 b) e).trans (u y hy).2.2)

private lemma compare (o : IsOpen U) (p : a ∈ U) (b : Biholomorphic U 𝔻 f) (e : f a = 0)
    (d : DifferentiableOn ℂ g U) (m : MapsTo g U 𝔻) (z : g a = 0) :
    ‖deriv g a‖ ≤ ‖deriv f a‖ ∧
    (‖deriv g a‖ = ‖deriv f a‖ → ∃ θ : ℝ, EqOn g (fun w => exp (θ*I) * f w) U) := by
  let F := invFunOn f U
  have t : F 0 = a := by rw [← e]; exact b.2.1.injOn.leftInvOn_invFunOn p
  have k := b.2.1.surjOn.mapsTo_invFunOn
  have r := d.comp b.2.2 k
  have h : (g ∘ F) 0 = 0 := by simp [t,z]
  obtain ⟨n,l⟩ := (theorem_B_15_i o isOpen_ball b.1 b.2.1).2 a p
  rw [e] at l
  have L : ‖deriv (g ∘ F) 0‖ = ‖deriv g a‖ / ‖deriv f a‖ := by
    rw [deriv_comp _ (d.differentiableAt (o.mem_nhds (k (mem_ball_self one_pos))))
      (b.2.2.differentiableAt (ball_mem_nhds _ one_pos)),t,show deriv F 0 = _ from l,
      norm_mul,norm_div,norm_one,mul_one_div]
  have p' := norm_pos_iff.mpr n
  refine ⟨(div_le_one p').mp (L ▸ lemma_B_12_ii r (m.comp k) h),fun eq => ?_⟩
  obtain ⟨θ,v⟩ := lemma_B_12_rigid r (m.comp k) h (.inr (by rw [L,eq,div_self p'.ne']))
  exact ⟨θ,fun w hw => by simpa [F,b.2.1.injOn.leftInvOn_invFunOn hw] using v (b.2.1.mapsTo hw)⟩

theorem proposition_B_14 (b : DiscAutomorphism f) :
    ∃ a ∈ 𝔻, ∃ θ : ℝ, EqOn f (fun z => exp (θ*I) * ((z-a)/(1-conj a*z))) 𝔻 := by
  obtain ⟨a,p,e⟩ := b.2.1.surjOn (mem_ball_self one_pos)
  obtain ⟨d,t⟩ := shift p
  have u := (theorem_B_15_i isOpen_ball isOpen_ball d t).1
  have l : Chapter01.p039_l44 a a = 0 := by simp [Chapter01.p039_l44]
  have v := compare isOpen_ball p u l b.1 b.2.1.mapsTo e
  obtain ⟨θ,h⟩ := v.2 (le_antisymm v.1 (compare isOpen_ball p b e d t.mapsTo l).1)
  obtain ⟨φ,q⟩ := (Complex.norm_eq_one_iff (-exp (θ*I))).mp (by simp)
  refine ⟨a,p,φ,fun z hz => ?_⟩
  rw [h hz,q,Chapter01.p039_l44,← neg_sub a z,neg_div,neg_mul,mul_neg,neg_neg]
abbrev DiscAutomorphismFormula := @proposition_B_14

theorem p208_l19 (o : IsOpen U) (s : IsSimplyConnected U) (n : U ≠ univ)
    (b : Biholomorphic U U f) :
    ∃ h, Biholomorphic U 𝔻 h ∧ ∃ a ∈ 𝔻, ∃ θ : ℝ,
      ∀ z ∈ U, h (f z) = exp (θ*I) * ((h z-a)/(1-conj a*h z)) := by
  obtain ⟨h,j,d,e,m,k,l,r⟩ := theorem_B_13 o s n
  have H : BijOn h U 𝔻 := ⟨m,fun _ hx _ hy q =>
    (l hx).symm.trans ((congrArg j q).trans (l hy)),fun y hy => ⟨j y,k hy,r hy⟩⟩
  have J : BijOn j 𝔻 U := ⟨k,fun _ hx _ hy q =>
    (r hx).symm.trans ((congrArg h q).trans (r hy)),fun y hy => ⟨h y,m hy,l hy⟩⟩
  have B : DiscAutomorphism (h ∘ f ∘ j) := (theorem_B_15_i isOpen_ball isOpen_ball
    (d.comp (b.1.comp e k) (b.2.1.mapsTo.comp k)) (H.comp (b.2.1.comp J))).1
  obtain ⟨a,p,θ,t⟩ := proposition_B_14 B
  exact ⟨h,(theorem_B_15_i o isOpen_ball d H).1,a,p,θ,fun z hz =>
    by simpa only [comp_apply,l hz] using t (m hz)⟩
abbrev TransportDiscClassification := @p208_l19

def NormalMap (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) :=
  Biholomorphic U 𝔻 f ∧ f a = 0 ∧ deriv f a = (‖deriv f a‖ : ℂ) ∧ 0 < ‖deriv f a‖

theorem theorem_B_13_normal (o : IsOpen U) (s : IsSimplyConnected U) (n : U ≠ univ)
    (p : a ∈ U) : ∃ f, NormalMap U a f ∧
      (∀ g, NormalMap U a g → EqOn g f U) ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → MapsTo g U 𝔻 → InjOn g U → g a = 0 →
        ‖deriv g a‖ ≤ ‖deriv f a‖ := by
  obtain ⟨h,j,d,_,m,k,l,r⟩ := theorem_B_13 o s n
  obtain ⟨v,t⟩ := shift (m p)
  let H := Chapter01.p039_l44 (h a) ∘ h
  have hd : DifferentiableOn ℂ H U := v.comp d m
  have b : BijOn H U 𝔻 := t.comp ⟨m,fun _ hx _ hy e =>
    (l hx).symm.trans ((congrArg j e).trans (l hy)),fun y hy => ⟨j y,k hy,r hy⟩⟩
  have u := norm_pos_iff.mpr (Chapter01.p044_l19 o hd b.injOn p)
  let c := (‖deriv H a‖ : ℂ) / deriv H a
  have co : ‖c‖ = 1 := by simp [c,norm_div,div_self u.ne']
  have cn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [co]; exact one_ne_zero)
  let f (z) := c * H z
  have bi : BijOn f U 𝔻 := by
    refine ⟨fun x hx => mem_ball_zero_iff.mpr (by simpa [f,norm_mul,co] using
      mem_ball_zero_iff.mp (b.mapsTo hx)),fun _ hx _ hy e => b.injOn hx hy (mul_left_cancel₀ cn e),
      fun y hy => ?_⟩
    obtain ⟨x,hx,q⟩ := b.surjOn (show y / c ∈ 𝔻 from mem_ball_zero_iff.mpr
      (by simpa [norm_div,co] using mem_ball_zero_iff.mp hy))
    exact ⟨x,hx,by simp [f,q,mul_div_cancel₀ _ cn]⟩
  have B := (theorem_B_15_i o isOpen_ball (hd.const_mul c) bi).1
  have z : f a = 0 := by simp [f,H,Chapter01.p039_l44]
  have e : deriv f a = (‖deriv H a‖ : ℂ) := by
    rw [show deriv f a = _ from ((hd.differentiableAt (o.mem_nhds p)).hasDerivAt.const_mul c).deriv]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp u)
  have E : NormalMap U a f := ⟨B,z,by simp [e],by simpa [e] using u⟩
  refine ⟨f,E,fun g G => ?_,fun g D M _ Z => (compare o p B z D M Z).1⟩
  have w := compare o p B z G.1.1 G.1.2.1.mapsTo G.2.1
  have eq := le_antisymm w.1 (compare o p G.1 G.2.1 B.1 B.2.1.mapsTo z).1
  obtain ⟨θ,R⟩ := w.2 eq
  have D : deriv g a = exp (θ*I) * deriv f a :=
    (R.eventuallyEq_of_mem (o.mem_nhds p)).deriv_eq.trans
      ((B.1.differentiableAt (o.mem_nhds p)).hasDerivAt.const_mul _).deriv
  have unit : exp (θ*I) = 1 := mul_right_cancel₀ (norm_pos_iff.mp E.2.2.2) (by
    rw [← D,one_mul,G.2.2.1,eq,← E.2.2.1])
  simpa [unit] using R
abbrev ExtremalNormalizedRiemannMap := @theorem_B_13_normal

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
