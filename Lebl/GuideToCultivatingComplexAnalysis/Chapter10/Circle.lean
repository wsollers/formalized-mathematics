import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Traces
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Inverse
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Divisors

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Complex Filter Set Metric Chapter01 Chapter02 Chapter05
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}

def reflect (z : ℂ) := (conj z)⁻¹

theorem p222_l36 (z : ℂ) : reflect z = (‖z‖^2 : ℝ)⁻¹ • z ∧ ‖reflect z‖ = ‖z‖⁻¹ := by
  refine ⟨?_,by simp [reflect]⟩
  by_cases e : z = 0
  · simp [e,reflect]
  apply mul_right_cancel₀ (show conj z ≠ 0 by simpa)
  rw [reflect,inv_mul_cancel₀ (by simpa),smul_mul_assoc,Complex.mul_conj']
  simp [real_smul, e]
abbrev RadialInversion := p222_l36

def p222_l43 (f : ℂ → ℂ) (z : ℂ) := if ‖z‖ ≤ 1 then f z else reflect (f (reflect z))
abbrev CircularMirror := p222_l43

lemma offCircle (o : IsOpen U) (d : Holomorphic f (U ∩ ball 0 1))
    (s : MapsTo reflect U U) (hz : z ∈ U) (l : 1 < ‖z‖) :
    AnalyticAt ℂ (fun w => conj (f (reflect w))) z := by
  have n : z ≠ 0 := by rintro rfl; norm_num at l
  have a : AnalyticAt ℂ (fun w => f w⁻¹) (conj z) :=
    (analytic (o.inter isOpen_ball) d _ ⟨s hz,mem_ball_zero_iff.mpr (by
      rw [(p222_l36 _).2]; exact inv_lt_one_of_one_lt₀ l)⟩).comp (x := conj z)
        (analyticAt_id.inv (by simpa using n))
  apply DifferentiableOn.analyticAt (s := {w | AnalyticAt ℂ (fun y => f y⁻¹) (conj w)})
  · intro w hw
    have t : AnalyticAt ℂ (fun y => f y⁻¹) (conj w) := hw
    apply DifferentiableAt.differentiableWithinAt
    simpa only [conj_conj,Function.comp_def,reflect] using t.differentiableAt.conj_conj
  exact continuous_conj.continuousAt.preimage_mem_nhds a.eventually_analyticAt

lemma circleSeam (o : IsOpen U) (s : MapsTo reflect U U)
    (c : ContinuousOn f (U ∩ closedBall 0 1)) (d : Holomorphic f (U ∩ ball 0 1))
    (m : ∀ z ∈ U, ‖z‖ = 1 → ‖f z‖ = 1) (hz : z ∈ U) (l : ‖z‖ = 1) :
    AnalyticAt ℂ (CircularMirror f) z := by
  let P := fun w : ℂ => -z * cay w
  let R := {w : ℂ | w+I ≠ 0}
  have ro : IsOpen R := isOpen_ne.preimage (continuous_id.add continuous_const)
  have r0 : (0:ℂ) ∈ R := by simp [R,I_ne_zero]
  have P0 : P 0 = z := by simp [P,cay,neg_div,I_ne_zero]
  have D : Holomorphic P R := fun w hw => (differentiableAt_const _).mul
    ((differentiableAt_id.sub_const I).div (differentiableAt_id.add_const I) hw)
  have normP (w : ℂ) (hw : w ∈ R) (h : ‖P w‖ = 1) : w.im = 0 := by
    rw [show P w = -z * ((w-I)/(w+I)) from rfl,norm_mul,norm_neg,l,one_mul,norm_div,
      div_eq_iff (norm_ne_zero_iff.mpr hw),one_mul] at h
    have e : ‖w+I‖^2 - ‖w-I‖^2 = 4*w.im := by
      simp [← normSq_eq_norm_sq,normSq_apply]; ring
    rw [h] at e
    linarith
  have T : ContinuousAt (CircularMirror f) z := by
    have r : reflect z = z := by simp [(p222_l36 z).1,l]
    have a : ContinuousWithinAt f (U ∩ closedBall 0 1) z := c z ⟨hz,by simpa [mem_closedBall,l]⟩
    have b : ContinuousAt reflect z := continuous_conj.continuousAt.inv₀
      (by simpa using norm_pos_iff.mp (l.symm ▸ one_pos : 0 < ‖z‖))
    have y : ContinuousAt reflect (f z) := continuous_conj.continuousAt.inv₀
      (by simpa using norm_pos_iff.mp (show 0 < ‖f z‖ by rw [m z hz l]; norm_num))
    have e : reflect (f z) = f z := by simp [(p222_l36 _).1,m z hz l]
    rw [ContinuousAt,show CircularMirror f z = f z from if_pos l.le]
    intro B hb
    have h₁ := eventually_nhdsWithin_iff.mp (a.eventually (eventually_mem_set.mpr hb))
    have h₂ := eventually_nhdsWithin_iff.mp (a.eventually
      (y.eventually (eventually_mem_set.mpr (show B ∈ 𝓝 (reflect (f z)) by rwa [e]))))
    have b' : Tendsto reflect (𝓝 z) (𝓝 z) := by simpa only [r] using b.tendsto
    change ∀ᶠ w in 𝓝 z, CircularMirror f w ∈ B
    filter_upwards [o.eventually_mem hz,h₁,b'.eventually h₂] with w hw u v
    change CircularMirror f w ∈ B
    by_cases t : ‖w‖ ≤ 1
    · rw [CircularMirror,p222_l43,if_pos t]
      exact u ⟨hw,mem_closedBall_zero_iff.mpr t⟩
    rw [CircularMirror,p222_l43,if_neg t]
    exact v ⟨s hw,mem_closedBall_zero_iff.mpr (by
      rw [(p222_l36 _).2]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge t)).le)⟩
  let H := CircularMirror f
  have nonzero : ∀ᶠ w in 𝓝 z, H w ≠ 0 :=
    T.eventually (isOpen_ne.mem_nhds (by
      rw [CircularMirror,p222_l43,if_pos l.le]
      exact norm_pos_iff.mp (by rw [m _ hz l]; norm_num)))
  obtain ⟨V,hv,vo,zv⟩ := _root_.mem_nhds_iff.mp ((o.eventually_mem hz).and nonzero)
  have localD (w : ℂ) (hw : w ∈ V) (ne : ‖w‖ ≠ 1) : DifferentiableAt ℂ H w := by
    obtain ⟨u,n⟩ := hv hw
    rcases lt_or_gt_of_ne ne with t|t
    · apply (d w ⟨u,mem_ball_zero_iff.mpr t⟩).congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds t)] with x hx
      exact if_pos hx.le
    have y : conj (f (reflect w)) ≠ 0 := by
      intro e
      exact n (by unfold reflect at e; simp [H,CircularMirror,p222_l43,t.not_ge,reflect,e])
    apply ((offCircle o d s u t).differentiableAt.inv y).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds t)] with x hx
    exact if_neg hx.not_ge
  have k : ContinuousOn H V := by
    apply ContinuousOn.if
    · rintro w ⟨hw,u⟩
      have t : ‖w‖ = 1 := frontier_le_subset_eq continuous_norm continuous_const u
      simp [(p222_l36 w).1,t,(p222_l36 (f w)).1,m w (hv hw).1 t]
    · apply c.mono
      rintro w ⟨hw,u⟩
      exact ⟨(hv hw).1,mem_closedBall_zero_iff.mpr
        (by simpa [(isClosed_le continuous_norm continuous_const).closure_eq] using u)⟩
    rintro w ⟨hw,u⟩
    have t : 1 ≤ ‖w‖ := closure_lt_subset_le continuous_const continuous_norm
      (by simpa only [not_le] using u)
    have n : f (reflect w) ≠ 0 := by
      rcases t.eq_or_lt with h|h
      · rw [show reflect w = w by simp [(p222_l36 _).1,h.symm]]
        exact norm_pos_iff.mp (by rw [m w (hv hw).1 h.symm]; norm_num)
      intro e; exact (hv hw).2 (by unfold reflect at e; simp [H,CircularMirror,p222_l43,h.not_ge,e,reflect])
    apply ContinuousAt.comp_continuousWithinAt (f := f ∘ reflect)
      (show ContinuousAt reflect (f (reflect w)) from continuous_conj.continuousAt.inv₀ (by simpa))
    apply (c _ ⟨s (hv hw).1,mem_closedBall_zero_iff.mpr (by
      rw [(p222_l36 _).2]; exact inv_le_one_of_one_le₀ t)⟩).comp
      (continuous_conj.continuousAt.inv₀ (by simpa using norm_pos_iff.mp (zero_lt_one.trans_le t))).continuousWithinAt
    rintro x ⟨hx,u⟩
    exact ⟨s (hv hx).1,mem_closedBall_zero_iff.mpr (by
      rw [(p222_l36 _).2]; exact inv_le_one_of_one_le₀
        (closure_lt_subset_le continuous_const continuous_norm (by simpa only [not_le] using u)))⟩
  have C := proposition_2_1_3 D
  have O := C.isOpen_inter_preimage ro vo
  have A := p221_l13 O (k.comp (C.mono inter_subset_left) (fun _ hw => hw.2))
    (fun w hw n => (localD (P w) hw.2 (fun h => n (normP w hw.1 h))).comp w (D w hw.1))
  have nz : z ≠ 0 := norm_pos_iff.mp (by rw [l]; norm_num)
  have d0 : deriv P 0 ≠ 0 := by
    have d := hasDerivAt_id' (0:ℂ)
    have h := ((d.sub_const I).div (d.add_const I) r0).const_mul (-z)
    have e : deriv P 0 = -z * ((1 * (0+I) - (0-I) * 1) / (0+I)^2) := h.deriv
    rw [e]
    apply mul_ne_zero (neg_ne_zero.mpr nz)
    apply div_ne_zero _ (pow_ne_zero _ (show (0:ℂ)+I ≠ 0 from r0))
    simpa [sub_eq_add_neg,← two_mul] using mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) I_ne_zero
  obtain ⟨B,sub,_,b,im,_,q,i,y⟩ := exercise_5_6_1 ro D r0 d0
  have h : z ∈ P '' B := ⟨0,b,P0⟩
  have Y := analytic im (f := q) (fun x hx => (y x hx).differentiableAt) z h
  have Q := analytic O A (q z)
    ⟨sub (i.1.mapsTo (surjOn_image P B) h),by change P (q z) ∈ V; rwa [i.2 h]⟩
  apply (Q.comp Y).congr
  filter_upwards [im.eventually_mem h] with x hx
  simp [i.2 hx,H]

theorem corollary_10_1_4 (u : PlaneDomain U) (n : 0 ∉ U) (s : MapsTo reflect U U)
    (c : ContinuousOn f (U ∩ closedBall 0 1)) (d : Holomorphic f (U ∩ ball 0 1))
    (m : ∀ z ∈ U, ‖z‖ = 1 → ‖f z‖ = 1) :
    ∃ S, WithPoles (CircularMirror f) U S ∧
      EqOn (SphereExtension (CircularMirror f) S) (finPt ∘ f) (U ∩ closedBall 0 1) := by
  classical
  let A := U ∩ ball (0:ℂ) 1 ∩ interior {z | f z = 0}
  have o : IsOpen (U ∩ ball 0 1) := u.1.inter isOpen_ball
  have empty : ∀ z ∈ A, False := by
    intro z hz
    have sub : U ⊆ A := u.2.2.subset_of_closure_inter_subset (o.inter isOpen_interior)
      ⟨z,hz.1.1,hz⟩ (by
        rintro w ⟨h,k⟩
        have l : w ∈ closedBall (0:ℂ) 1 := closure_ball_subset_closedBall
          (closure_mono (show A ⊆ ball 0 1 from fun _ t => t.1.2) h)
        have e : f w = 0 := by
          by_contra r
          obtain ⟨x,hx,p⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
            (eventually_nhdsWithin_iff.mp ((c w ⟨k,l⟩).eventually (isOpen_ne.eventually_mem r)))).exists
          exact p ⟨hx.1.1,ball_subset_closedBall hx.1.2⟩ (show f x = 0 from interior_subset (s := {z | f z = 0}) hx.2)
        have b : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp l).lt_of_ne (fun j => by simpa [e] using m w k j))
        refine ⟨⟨k,b⟩,mem_interior_iff_mem_nhds.mpr
          ((analytic o d w ⟨k,b⟩).frequently_zero_iff_eventually_zero.mp ?_)⟩
        by_contra! j
        obtain ⟨x,hx,v⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
          (eventually_nhdsWithin_iff.mp j)).exists
        by_cases q : x = w
        · subst x
          obtain ⟨y,t,p⟩ := (j.and ((eventually_mem_set.mpr
            (mem_interior_iff_mem_nhds.mp hx.2)).filter_mono nhdsWithin_le_nhds)).exists
          exact t p
        exact v q (show f x = 0 from interior_subset (s := {z | f z = 0}) hx.2))
    have l := mem_ball_zero_iff.mp (sub (s hz.1.1)).1.2
    rw [(p222_l36 _).2] at l
    exact l.not_ge (one_le_inv₀ (norm_pos_iff.mpr (ne_of_mem_of_not_mem hz.1.1 n)) |>.mpr
      (mem_ball_zero_iff.mp hz.1.2).le)
  let S := {z ∈ U | 1 < ‖z‖ ∧ f (reflect z) = 0}
  have regular : AnalyticOnNhd ℂ (CircularMirror f) (U \ S) := by
    intro z hz
    rcases lt_trichotomy ‖z‖ 1 with t|t|t
    · apply (analytic o d z ⟨hz.1,mem_ball_zero_iff.mpr t⟩).congr
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds t)] with w hw
      exact (if_pos hw.le).symm
    · exact circleSeam u.1 s c d m hz.1 t
    have y : f (reflect z) ≠ 0 := fun h => hz.2 ⟨hz.1,t,h⟩
    apply ((offCircle u.1 d s hz.1 t).inv (by simpa using y)).congr
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds t)] with w hw
    exact (if_neg hw.not_ge).symm
  have pole (z) (hz : z ∈ S) : Pole (CircularMirror f) z := by
    let G := fun w => conj (f (reflect w))
    have a := offCircle u.1 d s hz.1 hz.2.1
    have b : G z = 0 := by simp [G,hz.2.2]
    have y : ∀ᶠ w in 𝓝[≠] z, G w ≠ 0 := by
      by_contra! t
      have E := a.frequently_zero_iff_eventually_zero.mp t
      have N : reflect z ≠ 0 := by simp [reflect,ne_of_mem_of_not_mem hz.1 n]
      have v : ContinuousAt reflect (reflect z) := continuous_conj.continuousAt.inv₀ (by simpa)
      apply empty (reflect z) ⟨⟨s hz.1,mem_ball_zero_iff.mpr (by
        rw [(p222_l36 _).2]; exact inv_lt_one_of_one_lt₀ hz.2.1)⟩,?_⟩
      apply mem_interior_iff_mem_nhds.mpr
      have t' : Tendsto reflect (𝓝 (reflect z)) (𝓝 z) := by simpa [ContinuousAt,reflect] using v
      filter_upwards [t'.eventually E] with x hx
      simpa [reflect] using hx
    obtain ⟨k,v⟩ := isolatedOrder a b y
    have q := (p126_l37 v).1
    have E : CircularMirror f =ᶠ[𝓝 z] G⁻¹ := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz.2.1)] with x hx
      exact if_neg hx.not_ge
    exact ⟨by
      filter_upwards [q.1,E.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with x h e
      exact h.congr_of_eventuallyEq e,q.2.congr' (E.symm.filter_mono nhdsWithin_le_nhds)⟩
  have avoid (z) (h : DifferentiableAt ℂ (CircularMirror f) z) : z ∉ S := by
    intro hz
    obtain ⟨M,b⟩ := boundedLimit (h.continuousAt.continuousWithinAt
      (s := ({z} : Set ℂ)ᶜ))
    obtain ⟨w,l,j⟩ := (b.and ((tendsto_norm_cobounded_atTop.comp (pole z hz).2).eventually
      (eventually_gt_atTop M))).exists
    exact j.not_ge l
  have O : IsOpen (U \ S) := isOpen_iff_mem_nhds.mpr fun z hz =>
    inter_mem (u.1.mem_nhds hz.1) ((regular z hz).eventually_analyticAt.mono
      fun w a => avoid w a.differentiableAt)
  refine ⟨S,⟨fun _ h => h.1,O,fun z h => (pole z h).1.mono avoid,
    fun z h => (regular z h).differentiableAt,pole⟩,?_⟩
  intro z hz
  have y := mem_closedBall_zero_iff.mp hz.2
  have q : z ∉ S := fun h => h.2.1.not_ge y
  simp [SphereExtension,p130_l36,q,CircularMirror,p222_l43,y]
abbrev SchwarzCircleReflection := @corollary_10_1_4
abbrev exercise_10_1_1 := @corollary_10_1_4
abbrev CircleReflectionWithPoles := @exercise_10_1_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
