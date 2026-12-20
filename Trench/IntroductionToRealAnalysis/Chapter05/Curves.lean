import Trench.IntroductionToRealAnalysis.Chapter05.Extensions

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology

def crossRatio (p : E 2) := p 0*p 1/(p 0^2+p 1^2)
def cusp (p : E 2) := p 0^3*p 1^4/(p 0^2+p 1^6)^3

private theorem axesMeet :
    let A := {p : E 2 | p 1 = 0}
    let B := {p : E 2 | p 0 = 0}
    (puncture A 0).NeBot ∧ (puncture B 0).NeBot ∧ A ∩ B = {0} := by
  intro A B
  have h (i : Fin 2) : Tendsto (fun t : ℝ => t • EuclideanSpace.single i (1:ℝ))
      (𝓝[>] 0) (𝓝 (0:E 2)) := by
    simpa using ((show Continuous (fun t : ℝ => t • (EuclideanSpace.single i (1:ℝ) : E 2))
      by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨reach (h 0) ?_,reach (h 1) ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨by simp [A,EuclideanSpace.single_apply],
      smul_ne_zero (show 0 < t from ht).ne' (by simp)⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨by simp [B,EuclideanSpace.single_apply],
      smul_ne_zero (show 0 < t from ht).ne' (by simp)⟩
  ext x
  refine ⟨fun w => mem_singleton_iff.mpr ?_,fun w => by simp [A,B,mem_singleton_iff.mp w]⟩
  ext i; fin_cases i
  · exact w.2
  · exact w.1

theorem theorem_5_2_8_counterexample :
    let A := {p : E 2 | p 1 = 0}
    let B := {p : E 2 | p 0 = 0}
    let f := fun _ : E 2 => (1:ℝ)
    definition_5_2_6 A f 0 ∧ definition_5_2_6 B f 0 ∧
      ¬definition_5_2_6 (A ∩ B) (f+f) 0 := by
  intro A B f
  obtain ⟨a,b,e⟩ := axesMeet
  refine ⟨⟨rfl,a,tendsto_const_nhds⟩,⟨rfl,b,tendsto_const_nhds⟩,fun h => ?_⟩
  have i := Set.Infinite.of_accPt (p319_l20.mp h).2.1
  exact i (by rw [show A ∩ B = {0} from e]; exact finite_singleton _)

theorem exercise_5_2_3_a_counterexample :
    let B := {p : E 2 | p 0 = 0}
    definition_5_2_1 B (fun _ => 0) 0 0 ∧
    Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[≠] 0) (𝓝 0) ∧
    ¬AccPt (0:ℝ) (𝓟 {t : ℝ | (!₂[t,0] : E 2) ∈ B}) := by
  intro B
  refine ⟨⟨axesMeet.2.1,tendsto_const_nhds⟩,tendsto_const_nhds,fun a => ?_⟩
  exact Set.Infinite.of_accPt a (by simpa [B] using (finite_singleton (0:ℝ)))

theorem exercise_5_2_3_a_corrected {f : E 2 → ℝ} {a b L : ℝ} {y : ℝ → ℝ} {D : Set (E 2)}
    (h : definition_5_2_1 D f !₂[a,b] L) (k : Tendsto y (𝓝[≠] a) (𝓝 b))
    (d : ∀ᶠ t in 𝓝[≠] a, (!₂[t,y t] : E 2) ∈ D) :
    Tendsto (fun t => f !₂[t,y t]) (𝓝[≠] a) (𝓝 L) := by
  apply h.2.comp (f := fun t => (!₂[t,y t] : E 2))
  refine tendsto_nhdsWithin_iff.mpr ⟨vecLimit.mpr ?_,?_⟩
  · intro i; fin_cases i; exact nhdsWithin_le_nhds; exact k
  · filter_upwards [d,self_mem_nhdsWithin] with t ht e
    exact ⟨ht,fun w => e (congrArg (fun p : E 2 => p 0) w)⟩

theorem p325_l18 {f : E 2 → ℝ} {a b L : ℝ} {y : ℝ → ℝ} {D : Set (E 2)} {U : Set ℝ}
    (h : definition_5_2_1 D f !₂[a,b] L) (k : Tendsto y (𝓝[U \ {a}] a) (𝓝 b))
    (s : AccPt a (𝓟 (U ∩ {t | (!₂[t,y t] : E 2) ∈ D}))) :
    let V := U ∩ {t | (!₂[t,y t] : E 2) ∈ D}
    (𝓝[V \ {a}] a).NeBot ∧ Tendsto (fun t => f !₂[t,y t]) (𝓝[V \ {a}] a) (𝓝 L) := by
  intro V
  refine ⟨accPt_principal_iff_nhdsWithin.mp s,?_⟩
  apply h.2.comp (f := fun t => (!₂[t,y t] : E 2))
  refine tendsto_nhdsWithin_iff.mpr ⟨vecLimit.mpr ?_,?_⟩
  · intro i; fin_cases i
    · exact nhdsWithin_le_nhds
    · exact k.mono_left (nhdsWithin_mono _ fun _ ht => ⟨ht.1.1,ht.2⟩)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨ht.1.2,fun w => ht.2 (congrArg (fun p : E 2 => p 0) w)⟩

private theorem slopeTrace {y : ℝ → ℝ} {a : ℝ} (e : y 0 = 0) (h : HasDerivAt y a 0) :
    Tendsto (fun t => y t/t) (𝓝[≠] 0) (𝓝 a) := by
  simpa [e,smul_eq_mul,div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp h

theorem exercise_5_2_3_b {y : ℝ → ℝ} {a : ℝ} (e : y 0 = 0) (h : HasDerivAt y a 0) :
    Tendsto (fun t => crossRatio !₂[t,y t]) (𝓝[≠] 0) (𝓝 (a/(1+a^2))) := by
  have t := slopeTrace e h
  apply (t.div ((t.pow 2).const_add 1) (by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have p : z ≠ 0 := hz
  change (y z/z)/(1+(y z/z)^2) = z*y z/(z^2+y z^2)
  have k : 0 < z^2+y z^2 := by positivity
  field_simp

theorem example_5_2_3 :
    (∀ t : ℝ, t ≠ 0 → crossRatio !₂[t,t] = 1/2 ∧ crossRatio !₂[t,-t] = -1/2) ∧
    ¬∃ L, Tendsto crossRatio (𝓝[≠] 0) (𝓝 L) := by
  have r (t : ℝ) (h : t ≠ 0) : crossRatio !₂[t,t] = 1/2 ∧ crossRatio !₂[t,-t] = -1/2 := by
    norm_num [crossRatio]; constructor <;> field_simp <;> ring
  refine ⟨r,?_⟩
  rintro ⟨L,k⟩
  have a (f : ℝ → ℝ) (c : Continuous f) (e : f 0 = 0) :
      Tendsto (fun t => crossRatio !₂[t,f t]) (𝓝[≠] 0) (𝓝 L) := by
    apply k.comp (f := fun t => (!₂[t,f t] : E 2))
    refine tendsto_nhdsWithin_iff.mpr ⟨vecLimit.mpr ?_,?_⟩
    · intro i; fin_cases i
      · exact nhdsWithin_le_nhds
      · simpa [e] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        fun w => ht (congrArg (fun x : E 2 => x 0) w)
  have g : L = 1/2 := tendsto_nhds_unique (a id continuous_id rfl)
    (tendsto_const_nhds.congr' ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t h => (r t h).1.symm))
  have j : L = -1/2 := tendsto_nhds_unique (a Neg.neg continuous_id.neg neg_zero)
    (tendsto_const_nhds.congr' ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t h => (r t h).2.symm))
  linarith

theorem example_5_2_11 (g : E 2 → ℝ) (e : EqOn crossRatio g {0}ᶜ) :
    ¬ ContinuousAt g 0 := fun h => example_5_2_3.2
      ⟨g 0,(h.continuousWithinAt (s := {0}ᶜ)).tendsto.congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx => (e hx).symm)⟩

theorem exercise_5_2_11 : ¬ContinuousAt crossRatio 0 ∧
    Continuous (fun x : ℝ => crossRatio !₂[x,0]) ∧ Continuous (fun y : ℝ => crossRatio !₂[0,y]) :=
  ⟨example_5_2_11 _ (fun _ _ => rfl),by simp [crossRatio]; exact continuous_const,by simp [crossRatio]; exact continuous_const⟩

theorem exercise_5_2_3_c_corrected :
    (∀ (y : ℝ → ℝ) (a : ℝ), y 0 = 0 → HasDerivAt y a 0 →
      Tendsto (fun t => cusp !₂[t,y t]) (𝓝[≠] 0) (𝓝 0)) ∧
    ¬∃ L, Tendsto cusp (𝓝[≠] 0) (𝓝 L) := by
  have t : Tendsto (fun z : ℝ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  constructor
  · intro y a e h
    have u := slopeTrace e h
    have k := (t.mul (u.pow 4)).div
      ((((t.pow 4).mul (u.pow 6)).const_add 1).pow 3) (by norm_num)
    norm_num at k
    refine k.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have p : z ≠ 0 := hz
    simp [cusp]; field_simp
  · rintro ⟨L,k⟩
    have w : Tendsto (fun z : ℝ => (!₂[z^3,z] : E 2)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨vecLimit.mpr ?_,?_⟩
      · intro i; fin_cases i; simpa using t.pow 3; exact t
      · filter_upwards [self_mem_nhdsWithin] with z hz using
          fun he => hz (congrArg (fun x : E 2 => x 1) he)
    have z := (k.comp w).mul (t.pow 5)
    have q : Tendsto (fun _ : ℝ => (1/8:ℝ)) (𝓝[≠] 0) (𝓝 (L*0^5)) := by
      apply z.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      have e : r ≠ 0 := hr
      simp [Function.comp_def,cusp]; field_simp; ring
    have g := tendsto_nhds_unique q tendsto_const_nhds; norm_num at g

theorem exercise_5_2_3_c :
    (∀ (y : ℝ → ℝ) (a : ℝ), y 0 = 0 → HasDerivAt y a 0 →
      Tendsto (fun t => cusp !₂[t,y t]) (𝓝[≠] 0) (𝓝 0)) ∧
    ¬∃ L, Tendsto crossRatio (𝓝[≠] 0) (𝓝 L) :=
  ⟨exercise_5_2_3_c_corrected.1,example_5_2_3.2⟩

def phase4 (x : E 3) := x 0+2*x 1+4*x 2
def sinePole (x : E 3) := sin (phase4 x)/(phase4 x)^2

theorem posTrace {α : Type*} {F : Filter α} {u : α → ℝ} (h : Tendsto u F (𝓝 0))
    (p : ∀ᶠ t in F, 0 < u t) : Tendsto u F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨h,p⟩

theorem exercise_5_2_4_a : definition_5_2_4 {x | phase4 x ≠ 0} (fun x => |sinePole x|)
    !₂[2,-1,0] true := by
  let F := puncture {x | phase4 x ≠ 0} !₂[2,-1,0]
  have t : Tendsto phase4 F (𝓝 0) := by
    have eq : phase4 !₂[2,-1,0] = 0 := by change (2:ℝ)+2*(-1)+4*0 = 0; norm_num
    simpa only [eq] using! (show Continuous phase4 by unfold phase4; fun_prop).continuousWithinAt
      (s := {x | phase4 x ≠ 0} \ {!₂[2,-1,0]}) (x := !₂[2,-1,0]) |>.tendsto
  have m : ∀ᶠ x in F, phase4 x ≠ 0 := (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun x h => h.1
  have h : Tendsto (fun x => |sinc (phase4 x)|) F (𝓝 1) := by
    simpa using ((continuous_sinc.tendsto _).comp t).abs
  refine ⟨?_,(h.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp
    (posTrace (by simpa using t.abs) (m.mono fun _ e => abs_pos.mpr e)))).congr' ?_⟩
  · apply reach (c := fun s => !₂[2+s,-1,0])
    · apply vecLimit.mpr; intro i; fin_cases i
      · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from Filter.tendsto_id).const_add 2).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      all_goals exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have p : 0 < s := hs
      have e : phase4 !₂[2+s,-1,0] ≠ 0 := by change 2+s+2*(-1)+4*0 ≠ 0; linarith
      exact ⟨e,fun k => e (by rw [k]; change (2:ℝ)+2*(-1)+4*0 = 0; norm_num)⟩
  · filter_upwards [m] with x hx
    simp [sinePole,sinc_of_ne_zero hx,abs_div,abs_pow,div_eq_mul_inv,pow_two,mul_assoc]

theorem exercise_5_2_4_b : definition_5_2_4 {p : E 2 | p 1 < p 0}
    (fun p => (√(p 0-p 1))⁻¹) 0 true := by
  have a : (!₂[0,0] : E 2) = 0 := by ext i; fin_cases i <;> rfl
  refine ⟨a ▸ offDiag 0 {p | p 1 < p 0} (fun _ h => h),tendsto_inv_nhdsGT_zero.comp
    (posTrace ?_ ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun x hx => sqrt_pos.mpr (sub_pos.mpr hx.1)))⟩
  simpa [Pi.sub_def,puncture] using! (((coord (n := 2) 0).sub (coord 1)).sqrt.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {p : E 2 | p 1 < p 0} \ {0}))

theorem exercise_5_2_4_d : definition_5_2_4 {p : E 2 | p 0 ≠ 2*p 1}
    (fun p => (4*p 1^2-p 0^2)/(p 0-2*p 1)^3) !₂[2,1] false := by
  let F := puncture {p : E 2 | p 0 ≠ 2*p 1} !₂[2,1]
  have u : Tendsto (fun p : E 2 => p 0) F (𝓝 2) := (coord 0).continuousWithinAt
  have v : Tendsto (fun p : E 2 => p 1) F (𝓝 1) := (coord 1).continuousWithinAt
  have m : ∀ᶠ p in F, p 0-2*p 1 ≠ 0 := (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => sub_ne_zero.mpr h.1
  have k := posTrace (u := fun p => (p 0-2*p 1)^2)
    (by simpa using (u.sub (v.const_mul 2)).pow 2) (m.mono fun _ h => sq_pos_of_ne_zero h)
  refine ⟨?_,(((u.add (v.const_mul 2)).neg).neg_mul_atTop (by norm_num)
    (tendsto_inv_nhdsGT_zero.comp k)).congr' ?_⟩
  · apply reach (c := fun t => !₂[2+t,1])
    · apply vecLimit.mpr; intro i; fin_cases i
      · have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using z.const_add 2
      · exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have p : 0 < s := hs
      exact ⟨by norm_num; linarith,fun h => by
        have := congrArg (fun x : E 2 => x 0) h; norm_num at this; linarith⟩
  · filter_upwards [m] with p hp; simp only [Function.comp_apply]; field_simp; ring

abbrev SeparateDomainsCanMeetAtOnePoint := @theorem_5_2_8_counterexample -- 321:3-4
abbrev AGraphWithNoPuncturedDomain := @exercise_5_2_3_a_counterexample -- 325:17-22
abbrev LimitsAlongAdmissibleGraphs := @exercise_5_2_3_a_corrected -- 325:17-22
abbrev RestrictTheCurveToItsActualTraceDomain := @p325_l18 -- 325:17-22
abbrev SlopeDependentTrace := @exercise_5_2_3_b -- 325:23-30
abbrev OppositeDiagonalLimits := @example_5_2_3 -- 315:9-34
abbrev NoRepairAtOnePoint := @example_5_2_11 -- 320:34-41
abbrev ContinuousAxesDiscontinuousJointly := @exercise_5_2_11 -- 326:34-37
abbrev CuspDefeatsFiniteSlopeTests := @exercise_5_2_3_c_corrected -- 325:31-37
abbrev FiniteSlopeTestsWithTheEarlierFunction := @exercise_5_2_3_c -- 325:31-37
abbrev AbsoluteSinePole := @exercise_5_2_4_a -- 325:40-44
abbrev InverseRootAtDiagonal := @exercise_5_2_4_b -- 325:45-49
abbrev NegativeCubicPole := @exercise_5_2_4_d -- 325:54-57

end Trench.IntroductionToRealAnalysis.Chapter05
