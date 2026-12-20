import Trench.IntroductionToRealAnalysis.Chapter05.Squares
import Trench.IntroductionToRealAnalysis.Chapter05.LimitTransfers
import Trench.IntroductionToRealAnalysis.Chapter05.CompactDistance
import Mathlib.Analysis.Calculus.FDeriv.Norm

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Filter Set Metric Real
open scoped Topology RealInnerProductSpace
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial)
variable {n : ℕ} {F : Filter (E n)} {f g : E n → ℝ}

theorem p298_l23_counterexample :
    let a : E 3 := !₂[1,0,0]
    let b : E 3 := !₂[0,1,0]
    b ∉ line a (b-0) ∧ b ∈ line a (b-a) := by
  intro a b
  refine ⟨?_,1,trivial,by simp⟩
  rintro ⟨t,_,e⟩
  have := congrArg (fun y : E 3 => y 0) e
  norm_num [a,b] at this

theorem p303_l31_counterexample :
    ¬Bornology.IsBounded {x : E 2 | x 0 ∈ Icc (0:ℝ) 1 ∧ x 0 ∈ Icc (0:ℝ) 1} := by
  intro h
  obtain ⟨M,b⟩ := h.exists_norm_le
  let z : E 2 := !₂[0,|M|+1]
  have e := (PiLp.norm_apply_le z 1).trans (b z (by simp [z]))
  change ‖|M|+1‖ ≤ M at e
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)] at e
  linarith [le_abs_self M]

theorem p307_l23 [NeZero n] {S : Set (E n)} (h : definition_5_1_21 S) :
    S ⊆ derivedSet (interior S) := by
  intro x hx
  by_cases m : x ∈ interior S
  · exact accPt_iff_frequently_nhdsNE.mpr
      (Eventually.frequently (show ∀ᶠ y in 𝓝[≠] x, y ∈ interior S from
        mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds m)))
  · have a := (p307_l22 h).2 hx
    rw [closure_eq_self_union_derivedSet] at a
    exact a.resolve_left m

theorem hint_5_1_24_a {S : Set (E n)} (c : IsClosed S) (s : S.Nonempty) (x : E n) :
    let K := fun j : ℕ => S ∩ closedBall x (infDist x S+1/((j:ℝ)+1))
    (∀ j, IsCompact (K j)) ∧ Antitone K ∧
    (⋂ j, K j) = {y ∈ S | infDist x S = dist x y} ∧ (⋂ j, K j).Nonempty := by
  intro K
  have k (j) : IsCompact (K j) := (isCompact_closedBall _ _).inter_left c
  have d : Antitone K := by
    intro i j h
    exact inter_subset_inter_right _ (closedBall_subset_closedBall (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) _))
  have ne (j : ℕ) : (K j).Nonempty := by
    obtain ⟨y,hy,h⟩ := (infDist_lt_iff (x := x) s).mp
      (lt_add_of_pos_right (infDist x S) (by positivity : 0 < 1/((j:ℝ)+1)))
    exact ⟨y,hy,mem_closedBall.mpr (by rw [dist_comm]; exact h.le)⟩
  have i (y) (hy : y ∈ S) (he : infDist x S = dist x y) (j) : y ∈ K j := by
    refine ⟨hy,?_⟩
    rw [mem_closedBall,dist_comm,← he]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨k,d,?_,exercise_5_1_22 K (fun j => (k j).isClosed) (k 0).isBounded ne d⟩
  ext y
  constructor
  · intro w
    have m := mem_iInter.mp w
    refine ⟨(m 0).1,le_antisymm (infDist_le_dist_of_mem (m 0).1) ?_⟩
    by_contra! lt
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
    have a := mem_closedBall.mp (m j).2
    rw [dist_comm] at a; linarith
  · exact fun w => mem_iInter.mpr (i y w.1 w.2)

theorem p316_l32_counterexample :
    let a : E 2 := !₂[1,0]
    let x : E 2 := !₂[1/2,0]
    ‖a‖ = 1 ∧ ‖x‖ < 1 ∧ 0 < ‖x-a‖ ∧ ‖x-a‖ < 1/(3/2:ℝ) ∧
      (√(1-‖x‖^2))⁻¹ ≤ 3/2 := by
  intro a x
  have u : ‖a‖ = 1 := lengthOfSquare (by norm_num) (by norm_num [a,Fin.sum_univ_succ])
  have v : ‖x‖ = 1/2 := lengthOfSquare (by norm_num) (by norm_num [x,Fin.sum_univ_succ])
  have w : ‖x-a‖ = 1/2 := lengthOfSquare (by norm_num) (by norm_num [x,a,Fin.sum_univ_succ])
  rw [u,v,w]
  refine ⟨rfl,by norm_num,by norm_num,by norm_num,?_⟩
  have e : 0 < (1:ℝ)-(1/2)^2 := by norm_num
  rw [inv_eq_one_div,div_le_iff₀ (sqrt_pos.mpr e)]
  nlinarith [sq_sqrt e.le,sqrt_nonneg ((1:ℝ)-(1/2)^2)]

theorem p319_l15 {u v : E n → EReal} {s t : EReal}
    (p : Tendsto u F (𝓝 s)) (q : Tendsto v F (𝓝 t))
    (a : s ≠ ⊤ ∨ t ≠ ⊤) (b : s ≠ ⊥ ∨ t ≠ ⊥) :
    Tendsto (fun y => u y-v y) F (𝓝 (s-t)) := by
  have h := transfer_5_2_2_1_28 p q.neg (by simpa [Ne,EReal.neg_eq_bot_iff] using a)
    (by simpa [Ne,EReal.neg_eq_top_iff] using b)
  simpa only [sub_eq_add_neg,Pi.add_apply,Pi.neg_apply] using! h

theorem p319_l16 {s : EReal} {r : ℝ} (u : Tendsto (fun x => (f x : EReal)) F (𝓝 s))
    (v : (r ≠ 0 ∧ Tendsto g F (𝓝 r)) ∨ (r = 0 ∧ (Tendsto g F atTop ∨ Tendsto g F atBot)))
    (a : s ≠ ⊥ ∨ r ≠ 0) (b : s ≠ ⊤ ∨ r ≠ 0) :
    Tendsto (fun x => ((f x/g x : ℝ) : EReal)) F (𝓝 (s * ↑(r⁻¹))) ∧ ∀ᶠ x in F, g x ≠ 0 := by
  have h : Tendsto (fun x => (g x)⁻¹) F (𝓝 r⁻¹) ∧ ∀ᶠ x in F, g x ≠ 0 := by
    rcases v with ⟨e,d⟩|⟨rfl,d|d⟩
    · exact ⟨d.inv₀ e,d.eventually (eventually_ne_nhds e)⟩
    · rw [inv_zero]
      exact ⟨tendsto_inv_atTop_zero.comp d,(d.eventually (eventually_gt_atTop 0)).mono
        fun _ h => h.ne'⟩
    · rw [inv_zero]
      exact ⟨tendsto_inv_atBot_zero.comp d,(d.eventually (eventually_lt_atBot 0)).mono
        fun _ h => h.ne⟩
  refine ⟨?_,h.2⟩
  simpa only [div_eq_mul_inv,EReal.coe_mul] using
    EReal.Tendsto.mul u (EReal.tendsto_coe.mpr h.1) (.inr (by simp)) (.inr (by simp))
      (by simpa using a) (by simpa using b)

theorem answer_5_2_9_e_counterexample :
    let U := {x : E 2 | x 1 < x 0}
    closure U = {x | x 1 ≤ x 0} ∧ closure U ⊂ univ ∧
    Continuous rootTrace ∧ EqOn (fun x => sin (x 0-x 1)/√(x 0-x 1)) rootTrace U := by
  intro U
  have e : closure U = {x | x 1 ≤ x 0} := by
    refine Subset.antisymm (closure_minimal (fun z h => (show z 1 < z 0 from h).le)
      (isClosed_le (coord 1) (coord 0))) ?_
    intro x hx
    have h : Tendsto (fun t : ℝ => x+t • axis 0) (𝓝[>] 0) (𝓝 x) := by
      simpa [path] using! (pathDeriv x (axis 0) 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    apply mem_closure_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [U,axis,EuclideanSpace.single_apply] using
      (show x 1 < x 0+t from lt_add_of_le_of_pos hx ht)
  refine ⟨e,⟨subset_univ _,fun h => ?_⟩,exercise_5_2_9_e.1,
    fun x h => (exercise_5_2_9_e.2.1 x h).symm⟩
  have := h (mem_univ (!₂[0,1]:E 2)); norm_num [e] at this

theorem p335_l38 [NeZero n] : Continuous (fun x : E n => ‖x‖) ∧
    ¬ DifferentiableAt ℝ (fun x : E n => ‖x‖) 0 :=
  ⟨continuous_norm,not_differentiableAt_norm_zero (E n)⟩

theorem p345_l10_counterexample :
    let f := fun x : E 2 => |x 0|
    Continuous f ∧ IsLocalMin f 0 ∧ ¬p345_l09 f 0 := by
  intro f
  refine ⟨(coord _).abs,Eventually.of_forall (fun x => by simp [f]),fun h => ?_⟩
  have d : HasDerivAt (abs : ℝ → ℝ) 0 0 := by
    simpa [f,HasPartial,Lebl.BasicAnalysis2.Chapter08.definition_8_3_8,HasLineDerivAt,axis,
      EuclideanSpace.single_apply] using h 0
  exact not_differentiableAt_abs_zero d.differentiableAt

theorem exercise_5_3_21_a_counterexample (h k : ℝ) (e : h ≠ 0) (a : h ≠ k) :
    let f := fun x : E 2 => x 0*x 1
    Differentiable ℝ f ∧ (∀ i, Differentiable ℝ (slice f i)) ∧
    ∀ u : ℝ, square f 0 0 1 h ≠ h*(part f !₂[u,k] 0-part f !₂[u,0] 0) := by
  intro f
  have r (x : E 2) (i : Fin 2) : part f x i = ![x 1,x 0] i := by
    have d : HasPartial f (![x 1,x 0] i) x i := by
      unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
      convert! (ray x (axis i) 0).mul (ray x (axis i) 1) using 1
      fin_cases i <;> simp [axis,EuclideanSpace.single_apply]
    exact d.lineDeriv
  refine ⟨by unfold f; fun_prop,fun i => ?_,fun u => ?_⟩
  · unfold slice; simp_rw [r]; fin_cases i <;> simp <;> fun_prop
  · rw [r,r]
    simpa [square,axis,EuclideanSpace.single_apply,f] using
      (show h*h ≠ h*k from fun p => a (mul_left_cancel₀ e p))

theorem exercise_5_3_21_b_counterexample :
    let f := fun x : E 2 => if x 0 = 1 ∧ x 1 = 1 then (1:ℝ) else 0
    (∀ x : E 2, |x 0| < 1 → |x 1| < 1 → ∀ i, HasPartial f 0 x i) ∧
    (∀ i, DifferentiableAt ℝ (slice f i) 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1,
      square f 0 0 1 1 ≠ part f !₂[1,t] 1 - part f !₂[0,t] 1 := by
  intro f
  have a (x : E 2) (h : x 1 < 1) (i : Fin 2) : HasPartial f 0 x i := by
    apply (show HasLineDerivAt ℝ (fun _ : E 2 => (0:ℝ)) 0 x (axis i)
      from hasDerivAt_const _ _).congr_of_eventuallyEq
    filter_upwards [(coord 1).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact if_neg (fun p => (show y 1 < 1 from hy).ne p.2)
  refine ⟨fun x _ h => a x (abs_lt.mp h).2,fun i => ?_,fun t ht => ?_⟩
  · apply (differentiableAt_const (𝕜 := ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [(coord 1).continuousAt.eventually
      (gt_mem_nhds (show (0 : E 2) 1 < 1 from zero_lt_one))] with y hy
    exact (a y hy i).lineDeriv
  · unfold part; rw [(a !₂[1,t] ht.2 1).lineDeriv,(a !₂[0,t] ht.2 1).lineDeriv]
    norm_num [square,f,axis,EuclideanSpace.single_apply]

theorem answer_5_3_8_counterexample :
    ∃ (g : E 2 → ℝ) (h : ℝ → ℝ), (∀ y, ¬DifferentiableAt ℝ h y) ∧
      (∀ x, HasPartial g 0 x 0 ∧ HasPartial (slice g 0) 0 x 1) ∧
      ∀ x, HasPartial (fun y => g y+h (y 1)) 0 x 1 := by
  obtain ⟨h,_,a⟩ := Lebl.BasicAnalysis1.Chapter04.p157_l11
  let g := fun x : E 2 => -h (x 1)
  have d (x) : HasPartial g 0 x 0 := by
    change HasDerivAt (fun t : ℝ => g (x+t • axis 0)) 0 0
    simpa [g,axis,EuclideanSpace.single_apply] using hasDerivAt_const (0:ℝ) (-h (x 1))
  refine ⟨g,h,a,fun x => ⟨d x,?_⟩,fun x => ?_⟩
  · have e : slice g 0 = fun _ => 0 := funext fun y => (d y).lineDeriv
    rw [e]; exact hasDerivAt_const _ _
  · simp only [g,neg_add_cancel]; exact hasDerivAt_const _ _

theorem p360_l49 {k : ℕ} {x y : E n} (ne : x ≠ y)
    (h : ∀ t ∈ Icc (0:ℝ) 1, through k f (path x (y-x) t)) :
    ∃ z ∈ segment ℝ x y, z ≠ x ∧ z ≠ y ∧ f y = p361_l57 f k x y +
      definition_5_4_7 (k+1) f z (y-x)/((k+1).factorial:ℝ) := by
  obtain ⟨t,ht,q⟩ := theorem_5_4_8_corrected h
  rw [p298_l22]
  refine ⟨_,⟨t,Ioo_subset_Icc_self ht,rfl⟩,?_,?_,q⟩
  · exact fun e => smul_ne_zero ht.1.ne' (sub_ne_zero.mpr ne.symm) (add_eq_left.mp e)
  · intro e
    apply smul_ne_zero (sub_pos.mpr ht.2).ne' (sub_ne_zero.mpr ne.symm)
    rw [sub_smul,one_smul]
    exact sub_eq_zero.mpr (eq_sub_iff_add_eq'.mpr e).symm

abbrev DirectionFromZeroCanMissTheEndpoint := @p298_l23_counterexample -- 298:22-25
abbrev RepeatedHorizontalBoundGivesAnUnboundedStrip := @p303_l31_counterexample -- 303:29-32
abbrev RegionPointsAccumulateFromWithin := @p307_l23 -- 307:21-23
abbrev DecreasingCompactApproximateMinimizers := @hint_5_1_24_a -- 311:31-38
abbrev ReciprocalThresholdFailsNearTheSphere := @p316_l32_counterexample -- 316:31-35
abbrev ExtendedDifferencesAtOrdinaryAndRadialLimits := @p319_l15 -- 319:13-16
abbrev DivideByANonzeroOrEscapingLimit := @p319_l16 -- 319:14-16
abbrev NaturalBoundaryIsNotAMaximalExtension := @answer_5_2_9_e_counterexample -- 568:34-35
abbrev ContinuityDoesNotGiveATotalDerivative := @p335_l38 -- 335:36-39
abbrev AMinimumWithoutACoordinateSlope := @p345_l10_counterexample -- 345:9-11
abbrev AnIndependentVerticalStepBreaksTheSquareFormula := @exercise_5_3_21_a_counterexample -- 348:5-16
abbrev OpenSquareOmitsTheCorner := @exercise_5_3_21_b_counterexample -- 347:74-348:32
abbrev NowhereDifferentiableSummandCanCancel := @answer_5_3_8_counterexample -- 568:80-81
abbrev TaylorPointOnANondegenerateChord := @p360_l49 -- 360:33-49

end Trench.IntroductionToRealAnalysis.Chapter05
