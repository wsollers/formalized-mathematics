import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Sheets
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Complex Filter Set Metric Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Real
open scoped Topology Pointwise
variable {γ L : Trace} {g : ℂ → ℂ} {F G : Family}

theorem exercise_10_2_4 :
    ∃ (U V : Set ℂ) (A B : DiscPiece) (γ : Trace) (t : Time),
      PlaneDomain U ∧ PlaneDomain V ∧ Holomorphic A.val U ∧ Holomorphic B.val V ∧
      A.set ⊆ U ∧ B.set ⊆ V ∧ γ 0 ≠ γ 1 ∧ γ 0 ∈ U ∧ γ 1 ∈ V ∧
      0 < t ∧ t < 1 ∧ MapsTo γ (Icc 0 t) A.set ∧ MapsTo γ (Icc t 1) B.set ∧
      EqOn A.val B.val (A.set ∩ B.set) ∧ ¬EqOn A.val B.val (U ∩ V) := by
  let V := -slitPlane
  let h := fun z : ℂ => log (-z) + π*I
  have u := p091_l21.1
  have v : PlaneDomain V := ⟨isOpen_slitPlane.preimage continuous_neg,
    exercise_3_2_15 ⟨-1,by simp [V],starConvex_one_slitPlane.neg⟩⟩
  have d : Holomorphic log slitPlane := fun _ hz => (hasDerivAt_log hz).differentiableAt
  have k : Holomorphic h V := fun z hz =>
    ((differentiableAt_id.neg.clog hz).add_const _)
  have pos (z : ℂ) (hz : z ∈ ball I 1) : 0 < z.im := by
    have a := (abs_im_le_norm (z-I)).trans_lt (show ‖z-I‖ < 1 by
      simpa [mem_ball,dist_eq_norm] using hz)
    simp only [sub_im,I_im,abs_lt] at a; linarith
  have m : ball I 1 ⊆ slitPlane := fun z hz => .inr (pos z hz).ne'
  have n : ball I 1 ⊆ V := fun z hz => .inr (by simp [(pos z hz).ne'])
  have e : EqOn log h (ball I 1) := by
    intro z hz
    have t := differenceConstant (convex_ball I 1).isPreconnected
      ((proposition_2_1_3 d).mono m) ((proposition_2_1_3 k).mono n)
      (fun w hw => by unfold h; rw [exp_log (slitPlane_ne_zero (m hw)),exp_add,
        exp_log (neg_ne_zero.mpr (slitPlane_ne_zero (m hw))),exp_pi_mul_I]; ring)
      hz (mem_ball_self one_pos)
    have q : log I = h I := by unfold h; rw [log_I,log_neg_I]; ring
    rwa [q,sub_self,sub_eq_zero] at t
  let A : DiscPiece := ⟨I,1,log,fun z hz => d z (m hz)⟩
  have i : ball I (1/2) ⊆ ball I 1 := ball_subset_ball (by norm_num)
  let B : DiscPiece := ⟨I,1/2,h,fun z hz => k z (n (i hz))⟩
  let γ : Trace := ⟨fun x => I+(x.val:ℂ)/4,by fun_prop⟩
  have p (x) : γ x ∈ B.set := by
    change I+(x.val:ℂ)/4 ∈ ball I (1/2)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_div,norm_real,Real.norm_eq_abs,
      abs_of_nonneg x.2.1]; norm_num; linarith [x.2.2]
  refine ⟨slitPlane,V,A,B,γ,⟨1/2,by constructor <;> norm_num⟩,u,v,d,k,m,i.trans n,
    by norm_num [γ],m (i (p _)),n (i (p _)),by change (0:ℝ) < 1/2; norm_num,by change (1/2:ℝ) < 1; norm_num,
    fun x _ => i (p x),fun x _ => p x,e.mono inter_subset_left,?_⟩
  intro J
  have H : log (-I) = h (-I) := J (show -I ∈ slitPlane ∩ V by simp [V,mem_slitPlane_iff])
  unfold h at H; rw [neg_neg,log_I,log_neg_I] at H
  apply two_pi_I_ne_zero
  linear_combination -H
abbrev DifferentBranchesOnDisconnectedOverlap := exercise_10_2_4

def LogElements (γ L : Trace) : Family := fun t z => log (z / γ t) + L t

lemma logElement (e : ∀ t, exp (L t) = γ t) (t : Time) :
    AnalyticAt ℂ (LogElements γ L t) (γ t) ∧ LogElements γ L t (γ t) = L t ∧
      exp ∘ LogElements γ L t =ᶠ[𝓝 (γ t)] id := by
  have n : γ t ≠ 0 := by rw [← e]; exact exp_ne_zero _
  have a : AnalyticAt ℂ (fun z => z / γ t) (γ t) := analyticAt_id.div analyticAt_const n
  refine ⟨(a.clog (by simp [n])).add analyticAt_const,by simp [LogElements,n],?_⟩
  filter_upwards [isOpen_compl_singleton.eventually_mem n] with z hz
  simp [LogElements,exp_add,exp_log (div_ne_zero (show z ≠ 0 from hz) n),e,n]

lemma coherentLogLift (e : ∀ t, exp (L t) = γ t) : Coherent γ (LogElements γ L) univ := by
  refine fun t _ => ⟨(logElement e t).1,?_⟩
  obtain ⟨A,b,k⟩ := logElement e t
  have l : ∀ᶠ s in 𝓝 t, LogElements γ L t (γ s) = L s := by
    have c : ContinuousAt (fun s => L s-L t) t := by fun_prop
    have d : ∀ᶠ s in 𝓝 t, (L s-L t).im ∈ Ioo (-π) π :=
      (continuous_im.continuousAt.comp c).eventually (isOpen_Ioo.eventually_mem
        (by simp [Real.pi_pos]))
    filter_upwards [d] with s h
    unfold LogElements
    rw [← e s,← e t,← exp_sub,log_exp h.1 h.2.le,sub_add_cancel]
  filter_upwards [l.filter_mono nhdsWithin_le_nhds,
    (γ.continuous.continuousAt.eventually k.eventuallyEq_nhds).filter_mono nhdsWithin_le_nhds,
    (γ.continuous.continuousAt.eventually A.eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
    with s h y u
  obtain ⟨D,r,w⟩ := logElement e s
  exact example_10_2_9.equalNear D.continuousAt u.continuousAt trivial (r.trans h.symm)
    (w.trans y.symm)

theorem p226_l10 (e : ∀ t, exp (L t) = γ t) (a : γ 0 = 1) (j : L 0 = 0) :
    GermPath log γ (LogElements γ L) ∧ ∀ t, ContinuedValue γ (LogElements γ L) t = L t :=
  ⟨⟨coherentLogLift e,by unfold LogElements; simp [a,j]⟩,fun t => (logElement e t).2.1⟩
abbrev LogarithmFromContinuousLift := @p226_l10

theorem p226_l13 {p : ℂ} {r : ℝ} (a : 0 < r) (v : ball p r ⊆ Punctured) :
    ∃ g, LogBranch 0 (ball p r) g ∧ Unrestricted Punctured (ball p r) p g ∧
      ∃ γ : Trace, γ 0 = p ∧ γ 1 = p ∧ InSet Punctured γ ∧
        ∃ F, GermPath g γ F ∧ ContinuedValue γ F 1 = g p + τ ∧ ContinuedValue γ F 1 ≠ g p := by
  have hp := mem_ball_self (x := p) a
  have n : p ≠ 0 := v hp
  obtain ⟨g,d,k⟩ := p093_l25 (U := ball p r) (p := 0) isOpen_ball
    ⟨p,hp,(convex_ball _ _).starConvex hp⟩ (fun h => v h rfl)
  have H : Holomorphic g (ball p r) := fun z hz => (d z hz).differentiableAt
  have E (z) (hz : z ∈ ball p r) : exp (g z) = z := by simpa using p092_l14.mp (k z hz)
  have J : exp ∘ g =ᶠ[𝓝 p] id := (isOpen_ball.eventually_mem hp).mono fun z hz => E z hz
  let L : Trace := ⟨fun t => g p + (t.val:ℂ)*τ,by fun_prop⟩
  let γ : Trace := ⟨exp ∘ L,by fun_prop⟩
  have y : γ 0 = p := by simp [γ,L,E _ hp]
  have z : γ 1 = p := by simp [γ,L,exp_add,E _ hp,τ,exp_two_pi_mul_I]
  have q : ∀ t, exp (L t) = γ t := fun _ => rfl
  have A := logElement q 0
  have B : GermPath g γ (LogElements γ L) := by
    refine ⟨coherentLogLift q,?_⟩
    rw [y] at A ⊢
    exact example_10_2_9.equalNear A.1.continuousAt (H _ hp).continuousAt trivial
      (A.2.1.trans (by simp [L])) (A.2.2.trans J.symm)
  have t : ContinuedValue γ (LogElements γ L) 1 = g p + τ :=
    (logElement q 1).2.1.trans (by simp [L])
  have b := (exercise_10_2_9 isOpen_univ (f := id) (fun _ _ => differentiableAt_id)
    (mem_univ p) n).2 g (analytic isOpen_ball H _ hp) J
  have u : PlaneDomain Punctured := by
    have h := example_10_2_9
    have w : exp '' (univ : Set ℂ) = Punctured := Subset.antisymm h.maps.image_subset h.onto
    exact ⟨h.2.1,w ▸ isConnected_univ.image _ continuous_exp.continuousOn⟩
  refine ⟨g,⟨d,k⟩,⟨u,ballDomain _ a,v,hp,H,fun σ s m => b σ s (fun x => ⟨trivial,m x⟩)⟩,
    γ,y,z,fun _ => exp_ne_zero _,_,B,t,?_⟩
  rw [t]
  exact fun h => two_pi_I_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
abbrev LogBranchOnAnyPunctureFreeDisc := @p226_l13

lemma liftLog (a : γ 0 = 1) (k : InSet Punctured γ) :
    ∃ L : Trace, L 0 = 0 ∧ ∀ t, exp (L t) = γ t := by
  letI : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)
  letI : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L,⟨u,v⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (a₀ := (0:Time)) γ (show exp 0 = γ 0 by rw [a,exp_zero]) k
  exact ⟨L,u,fun t => congrFun v t⟩

def once : Trace := ⟨fun t => exp ((t.val:ℂ)*τ),by fun_prop⟩

theorem p226_l12 : Everywhere Punctured 1 log ∧ once 0 = 1 ∧ once 1 = 1 ∧
    InSet Punctured once ∧ ∃ F, GermPath log once F ∧ ContinuedValue once F 1 = τ ∧ τ ≠ log 1 := by
  have l : once 0 = 1 := by simp [once]
  refine ⟨fun γ a k => ?_,l,by simp [once,τ,exp_two_pi_mul_I],fun _ => exp_ne_zero _,?_⟩
  · obtain ⟨L,j,e⟩ := liftLog a k; exact ⟨_,(p226_l10 e a j).1⟩
  let L : Trace := ⟨fun t => (t.val:ℂ)*τ,by fun_prop⟩
  have h := p226_l10 (γ := once) (L := L) (fun _ => rfl) l (by simp [L])
  exact ⟨_,h.1,by rw [h.2]; simp [L],by rw [log_one]; exact two_pi_I_ne_zero⟩
abbrev OneTurnChangesLogarithm := p226_l12

def InitialRoot (g : ℂ → ℂ) :=
  AnalyticAt ℂ g 1 ∧ g 1 = 1 ∧ ∀ᶠ z in 𝓝 (1:ℂ), g z ^ 2 = z

theorem p226_l19 : InitialRoot sqrt :=
  ⟨differentiableOn_sqrt.analyticAt (isOpen_slitPlane.mem_nhds one_mem_slitPlane),
    sqrt_one,Eventually.of_forall rootSquare⟩
abbrev NormalizedSquareRootGerm := p226_l19

def RootElements (γ L : Trace) : Family := fun t z => exp (LogElements γ L t z/2)

lemma rootFollow (h : InitialRoot g) (e : ∀ t, exp (L t) = γ t)
    (a : γ 0 = 1) (j : L 0 = 0) :
    GermPath g γ (RootElements γ L) ∧ ∀ t, ContinuedValue γ (RootElements γ L) t = exp (L t/2) := by
  have k := (p226_l10 e a j).1
  have d (t) : AnalyticAt ℂ (RootElements γ L t) (γ t) :=
    ((k.atPoint t).div analyticAt_const two_ne_zero).cexp
  refine ⟨⟨fun t _ => ⟨d t,?_⟩,?_⟩,fun t => by
    simp only [ContinuedValue,p224_l18,RootElements,(logElement e t).2.1]⟩
  · filter_upwards [(k.near t).filter_mono nhdsWithin_le_nhds] with s hs
    filter_upwards [hs] with z hz
    simp [RootElements,hz]
  symm
  have q := d 0
  rw [a] at q ⊢
  apply example_10_2_8.equalNear h.1.continuousAt q.continuousAt (by simp [h.2.1])
    (by simp [RootElements,LogElements,a,j,h.2.1])
  filter_upwards [h.2.2,isOpen_compl_singleton.eventually_mem (one_ne_zero : (1:ℂ) ≠ 0)] with z hz n
  simp only [Function.comp_apply,hz,RootElements,LogElements,a,j,div_one,add_zero,
    sq,← exp_add,add_halves,exp_log (show z ≠ 0 from n)]
  exact (sq _).symm.trans hz

theorem p226_l17 (h : InitialRoot g) : Everywhere Punctured 1 g ∧
    ∀ γ : Trace, γ 0 = 1 → ∀ F, GermPath g γ F → ∀ v,
      logChange (show (0:ℝ) ≤ 1 by norm_num) 0 γ v → ContinuedValue γ F 1 = exp (v/2) := by
  refine ⟨fun γ a k => ?_,?_⟩
  · obtain ⟨L,j,e⟩ := liftLog a k; exact ⟨_,(rootFollow h e a j).1⟩
  rintro γ a F c v ⟨L,e,b⟩
  let A : Trace := ⟨fun t => L t-L 0,by fun_prop⟩
  have w (t) : exp (A t) = γ t := by simp [A,exp_sub,e,a]
  obtain ⟨u,k⟩ := rootFollow h w a (by simp [A])
  exact (c.unique u 1).self_of_nhds.trans ((k 1).trans (by rw [← b]; rfl))
abbrev HalfLogMonodromy := @p226_l17

theorem p226_l21 (h : InitialRoot g) (a : γ 0 = 1) (b : γ 1 = 1) (k : GermPath g γ F) :
    (logChange zero_le_one 0 γ 0 → ContinuedValue γ F 1 = 1) ∧
    (logChange zero_le_one 0 γ τ ∨ logChange zero_le_one 0 γ (-τ) →
      ContinuedValue γ F 1 = -1) := by
  have T := (p226_l17 h).2 γ a F k
  have E : exp (τ/2) = -1 := by rw [show τ/2 = π*I by unfold τ; ring,exp_pi_mul_I]
  refine ⟨fun e => by rw [T _ e,zero_div,exp_zero],?_⟩
  rintro (e|e)
  · exact (T _ e).trans E
  rw [T _ e,neg_div,exp_neg,E,inv_neg,inv_one]
abbrev RootAfterZeroOrOneTurn := @p226_l21

def recipRoot (g : ℂ → ℂ) (z : ℂ) := (1+g z)⁻¹

lemma safeReciprocal (h : GermPath g γ F) (m : ∀ t, 1+F t (γ t) ≠ 0) :
    GermPath (recipRoot g) γ (fun t => recipRoot (F t)) := by
  refine ⟨fun t _ => ⟨(analyticAt_const.add (h.atPoint t)).inv (m t),?_⟩,?_⟩
  · filter_upwards [(h.near t).filter_mono nhdsWithin_le_nhds] with s e
    filter_upwards [e] with z hz; simp [recipRoot,hz]
  filter_upwards [h.2] with z hz; simp [recipRoot,hz]

theorem p226_l29 (h : InitialRoot g) :
    ∃ δ > 0, Everywhere (ball 1 δ) 1 (recipRoot g) := by
  have a : AnalyticAt ℂ (recipRoot g) 1 :=
    (analyticAt_const.add h.1).inv (by simp [h.2.1] <;> norm_num)
  obtain ⟨δ,b,s⟩ := Metric.mem_nhds_iff.mp a.eventually_analyticAt
  exact ⟨δ,b,fun _ _ m => ⟨_,GermPath.constant fun t => s (m t)⟩⟩
abbrev ReciprocalOnSmallLoops := @p226_l29

theorem example_10_2_6 (h : InitialRoot g) :
    (∀ z : ℂ, z ≠ 0 → ∃ γ : Trace, γ 0 = 1 ∧ γ 1 = z ∧ InSet Punctured γ ∧
      ∃ F, GermPath (recipRoot g) γ F) ∧
    (∃ G, GermPath g once G ∧ ContinuedValue once G 1 = -1) ∧
    (¬∃ F, GermPath (recipRoot g) once F) ∧ ¬ Everywhere Punctured 1 (recipRoot g) := by
  let L : Trace := ⟨fun t => (t.val:ℂ)*τ,by fun_prop⟩
  obtain ⟨c,v⟩ := rootFollow h (γ := once) (L := L) (fun _ => rfl) p226_l12.2.1 (by simp [L])
  have b : ContinuedValue once (RootElements once L) 1 = -1 := by
    rw [v,show L 1/2 = π*I by simp [L,τ]; ring,exp_pi_mul_I]
  have fail : ¬ ∃ F, GermPath (recipRoot g) once F := by
    rintro ⟨F,k⟩
    let T : Family := fun t z => (1+RootElements once L t z)*F t z
    have a : GermPath (fun _ => 1) once T := by
      refine ⟨fun t _ => ⟨(analyticAt_const.add (c.atPoint t)).mul (k.atPoint t),?_⟩,?_⟩
      · filter_upwards [(c.near t).filter_mono nhdsWithin_le_nhds,
          (k.near t).filter_mono nhdsWithin_le_nhds] with s i j
        filter_upwards [i,j] with z x y; simp [T,x,y]
      have u : ∀ᶠ z in 𝓝 (once 0), 1+g z ≠ 0 := by
        rw [p226_l12.2.1]
        exact (continuousAt_const.add h.1.continuousAt).eventually
          (isOpen_ne.eventually_mem (by simp [h.2.1] <;> norm_num))
      filter_upwards [c.2,k.2,u] with z x y n
      simp [T,x,y,recipRoot,n]
    have e := (a.unique (GermPath.constant (fun _ => analyticAt_const)) 1).self_of_nhds
    change RootElements once L 1 (once 1) = -1 at b
    simp [T,b] at e
  refine ⟨?_,⟨_,c,b⟩,fail,fun H => fail (H once p226_l12.2.1 p226_l12.2.2.2.1)⟩
  intro z n
  let A : Trace := ⟨fun t => (t.val:ℂ)*log z,by fun_prop⟩
  let γ : Trace := ⟨exp ∘ A,by fun_prop⟩
  have a : γ 0 = 1 := by simp [γ,A]
  obtain ⟨u,w⟩ := rootFollow h (γ := γ) (L := A) (fun _ => rfl) a (by simp [A])
  refine ⟨γ,a,by simp [γ,A,exp_log n],fun _ => exp_ne_zero _,_,safeReciprocal u ?_⟩
  intro t
  change 1 + ContinuedValue γ (RootElements γ A) t ≠ 0
  rw [w]
  intro H
  have e : exp (A t/2) = -1 := by linear_combination H
  have r : (A t/2).im ∈ Ioo (-π) π := by
    change ((t.val:ℂ)*log z/2).im ∈ Ioo (-π) π
    simp only [div_ofNat_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    have l := mul_le_mul_of_nonneg_left (neg_pi_lt_log_im z).le t.2.1
    have u := mul_le_mul_of_nonneg_left (log_im_le_pi z) t.2.1
    constructor <;> nlinarith [t.2.2,Real.pi_pos]
  have j := congrArg im ((log_exp r.1 r.2.le).symm.trans ((congrArg log e).trans log_neg_one))
  exact r.2.ne (by simpa using j)
abbrev ReachEveryPointButNotEveryPath := @example_10_2_6

theorem p226_l35 (h : InitialRoot g) :
    (fun w : ℂ => (1/w-1)^2) ∘ recipRoot g =ᶠ[𝓝 1] id := by
  have n : ∀ᶠ z in 𝓝 (1:ℂ), 1+g z ≠ 0 :=
    (continuousAt_const.add h.1.continuousAt).eventually
      (isOpen_ne.eventually_mem (by simp [h.2.1] <;> norm_num))
  filter_upwards [h.2.2,n] with z e j
  simp [recipRoot,one_div,e]
abbrev InverseGermWithObstructedPath := @p226_l35

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
