import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Applications
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Inverses
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Boundary
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Punctures
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Schwarz
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Powers
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology

theorem p125_l05 : SimplePole (fun z : ℂ => 1/z) 0 := by
  simpa [one_div,Pi.inv_def] using! p126_l37 (centeredSimple 0)
abbrev ReciprocalAtZero := p125_l05

theorem p125_l06 {f : ℂ → ℂ} {p : ℂ} (d : Isolated f p) (h : ¬Removable f p) :
    ∀ M : ℝ, ∃ᶠ z in 𝓝[≠] p, M < ‖f z‖ :=
  fun M j => h ((boundedExtension d).mp ⟨M,j.mono fun _ k => le_of_not_gt k⟩)
abbrev UnboundedNearNonremovable := @p125_l06

theorem p123_l41 {f : ℂ → ℂ} {p : ℂ} {k : ℕ} {U : Set ℂ}
    (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f U) (v : ZeroOfOrder f p k) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∃ g, IsOpen (g '' V) ∧ Biholomorphism g V (g '' V) ∧
      g p = 0 ∧ ∀ z ∈ V, f z = g z^k := by
  obtain ⟨W,s,t,h,g,a,b,c,e⟩ := theorem_5_1_3 o hp d v
  obtain ⟨V,u,l,m,i,_⟩ := exercise_5_6_1_a t a h c
  have j := theorem_5_6_3 l (fun z hz => a z (u hz)) i
  exact ⟨V,u.trans s,l,m,g,j.1,j.2.2,b,fun z hz => e z (u hz)⟩
abbrev BiholomorphicZeroCoordinate := @p123_l41

theorem exercise_5_1_4 {f : ℂ → ℂ} {p : ℂ} {k : ℕ} {U : Set ℂ}
    (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f U) (v : ZeroOfOrder f p k) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : Fin k → ℝ → ℂ,
      (∀ i, γ i 0 = p ∧ deriv (γ i) 0 ≠ 0 ∧ ContDiffOn ℝ 1 (γ i) (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, γ i t ∈ U ∧ (f (γ i t)).re = 0) ∧
      ∀ i j, i ≠ j → ∀ t ∈ Ioo (-ε) ε, ∀ u ∈ Ioo (-ε) ε,
        γ i t = γ j u → γ i t = p := by
  obtain ⟨V,s,_,m,g,a,⟨_,_,G,J,D⟩,b,e⟩ := p123_l41 o hp d v
  have q : (0:ℂ) ∈ g '' V := ⟨p,m,b⟩
  have Q : G 0 = p := by rw [← b]; exact J.1 m
  have L (w) (hw : w ∈ g '' V) : G w ∈ V := by
    obtain ⟨z,hz,rfl⟩ := hw
    rwa [J.1 hz]
  have N := lemma_5_6_1 a D (fun x hx y hy h =>
    (J.2 hx).symm.trans ((congrArg g h).trans (J.2 hy))) 0 q
  let R := fun i : Fin k =>
    exp ((Real.log 1 + (Real.pi:ℂ)*I)/k) * exp (2*Real.pi*I/k)^i.val
  obtain ⟨A,B,C,_⟩ := p040_l13 k v.1.ne' 1 Real.pi one_pos
  let u := fun i => Complex.sqrt (R i)
  have H (i) : (u i ^ k)^2 = I^2 := by
    rw [← pow_mul,mul_comm k,pow_mul,rootSquare,I_sq]
    simpa using (B (R i)).mpr ⟨i,rfl⟩
  have E (i) : ‖u i‖ = 1 := by
    have j : ‖u i‖^2 = 1 := by rw [← norm_pow,rootSquare]; simpa [R] using C i
    nlinarith [norm_nonneg (u i)]
  obtain ⟨ε,h,r⟩ := Metric.mem_nhds_iff.mp (a.mem_nhds q)
  let X := fun (i : Fin k) (t : ℝ) => (t:ℂ)*u i
  have T (i) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : X i t ∈ g '' V := by
    apply r
    simpa [X,mem_ball_zero_iff,norm_mul,E,abs_lt] using ht
  have Y (i) : X i 0 = 0 := by simp [X]
  refine ⟨ε,h,fun i => G ∘ X i,?_,?_⟩
  · intro i
    refine ⟨by simp [Y,Q],?_,?_,?_⟩
    · have n : u i ≠ 0 := norm_pos_iff.mp (by rw [E]; exact one_pos)
      have j : HasDerivAt (X i) (u i) 0 := by
        simpa [X] using (hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (u i)
      have k₀ := (D _ (T i (show (0:ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr h,h⟩))).hasDerivAt
      rw [(k₀.scomp 0 j).deriv,smul_eq_mul,Y]
      exact mul_ne_zero n N
    · intro t ht
      have j : ContDiffAt ℝ 1 G (X i t) := (analytic a D _ (T i ht)).contDiffAt.restrict_scalars ℝ
      exact (j.comp t (show ContDiffAt ℝ 1 (X i) t by unfold X; exact ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)).contDiffWithinAt
    · intro t ht
      have j := L _ (T i ht)
      refine ⟨s j,?_⟩
      dsimp only; rw [Function.comp_apply,e _ j,J.2 (T i ht)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (H i) with w|w <;>
        simp [X,mul_pow,w,← ofReal_pow]
  · intro i j hij t ht y hy eq
    have w : X i t = X j y :=
      (J.2 (T i ht)).symm.trans ((congrArg g eq).trans (J.2 (T j hy)))
    by_cases n : t = 0
    · simp [n,Y,Q]
    have z : |t| = |y| := by simpa [X,norm_mul,E] using congrArg norm w
    have w' := congrArg (fun a : ℂ => a^2) w
    have k₀ : (t:ℂ)^2 = (y:ℂ)^2 := by
      exact_mod_cast (show t^2 = y^2 by rw [← sq_abs t,z,sq_abs])
    simp only [X,mul_pow,u,rootSquare,← k₀] at w'
    exact (hij (A (mul_left_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr n)) w'))).elim
abbrev RealPartNodalCurves := @exercise_5_1_4

theorem exercise_5_1_5_power {k : ℕ} (h : 0 < k) :
    ¬IsLocalMin (fun z : ℂ => (z^k).re) 0 ∧ ¬IsLocalMax (fun z : ℂ => (z^k).re) 0 := by
  apply exercise_5_1_5 (analyticAt_id.pow k)
  intro a
  obtain ⟨z,hz,n⟩ := ((a.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact pow_ne_zero k (show z ≠ 0 from n) (hz.trans (zero_pow h.ne'))
abbrev PowerSaddle := @exercise_5_1_5_power

theorem exercise_5_1_5_order {f : ℂ → ℂ} {p : ℂ} {k : ℕ}
    (v : ZeroOfOrder (fun z => f z-f p) p k) (d : DifferentiableAt ℂ f p)
    (h : HasFDerivAt (fun z => (f z).re) (0 : ℂ →L[ℝ] ℝ) p) : 2 ≤ k := by
  have r := (reCLM.hasFDerivAt.comp p d.hasDerivAt.complexToReal_fderiv).unique h
  have a := DFunLike.congr_fun r (1:ℂ)
  have b := DFunLike.congr_fun r I
  have e : deriv f p = 0 := by
    apply Complex.ext
    · simpa [ContinuousLinearMap.comp_apply] using a
    · simpa [ContinuousLinearMap.comp_apply,mul_im,mul_re] using b
  have t := v.1
  by_contra! j
  obtain rfl : k = 1 := by omega
  exact simpleDeriv v (by rwa [deriv_sub_const])
abbrev CriticalFiberOrder := @exercise_5_1_5_order

def p134_l09 (r : ℝ) (f : ℂ → ℂ) :=
  side (-r) r f + Line (circleMap 0 r) 0 Real.pi f
abbrev UpperSemicircleIntegral := p134_l09

def p135_l67 (F : ℂ → ℂ) (c t : ℝ) (w : ℂ) :=
  0 ≤ t ∧ (∀ z : ℂ, c ≤ z.re → AnalyticAt ℂ F z) ∧
    Tendsto (fun r : ℝ => τ⁻¹ * side ((c:ℂ)-I*r) ((c:ℂ)+I*r)
    (fun z => exp (z*t)*F z)) atTop (𝓝 w)
abbrev BromwichValue := p135_l67

theorem p135_l67_counterexample :
    (∀ z : ℂ, AnalyticAt ℂ (fun _ => (1:ℂ)) z) ∧
      ∀ c : ℝ, ¬∃ w, BromwichValue (fun _ => 1) c 0 w := by
  refine ⟨fun _ => analyticAt_const,?_⟩
  rintro c ⟨w,_,_,h⟩
  have L : Tendsto (fun r : ℝ => 2*|r|) atTop (𝓝 ‖τ*w‖) := by
    apply (tendsto_const_nhds.mul h).norm.congr'
    filter_upwards with r
    have e := sidePrimitive (x := (c:ℂ)-I*r) (y := (c:ℂ)+I*r) (f := fun _ => 1)
      (F := id) (subset_univ _) continuousOn_const (fun z _ => (hasDerivAt_id z).hasDerivWithinAt)
    simp only [mul_inv_cancel_left₀ tau_ne,ofReal_zero,mul_zero,exp_zero,one_mul,e,id_eq]
    rw [show (c:ℂ)+I*r-(c-I*r) = 2*I*r by ring,norm_mul,norm_mul,norm_I,norm_real,
      Real.norm_eq_abs,mul_one]
    norm_num
  have J : Tendsto (fun r : ℝ => 2*|r|) atTop atTop :=
    tendsto_atTop_mono (fun r => by rw [id_eq]; linarith [le_abs_self r,abs_nonneg r]) tendsto_id
  exact not_tendsto_nhds_of_tendsto_atTop J _ L
abbrev SingularitiesAloneDoNotInvert := p135_l67_counterexample

theorem p136_l58_counterexample :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ WithPoles f U ∅ ∧
      (∃ p ∈ U, f p ≠ 0) ∧ ¬(U \ Good f).Countable := by
  let U := {z : ℂ | z.im ≠ 1}
  let f : ℂ → ℂ := fun z => if z.im < 1 then 0 else 1
  have o : IsOpen U := isOpen_ne.preimage continuous_im
  have D : Holomorphic f U := by
    intro z hz
    rcases lt_or_gt_of_ne (show z.im ≠ 1 from hz) with l|l
    · apply (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds l)] with t ht
      exact if_pos ht
    apply (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds l)] with t ht
    exact if_neg (not_lt_of_ge (le_of_lt ht))
  refine ⟨U,f,o,withoutPoles o D,⟨2*I,by norm_num [U],by norm_num [f]⟩,?_⟩
  intro j
  apply (Set.not_countable_univ (α := ℝ))
  apply (j.preimage ofReal_injective).mono
  intro t _
  refine ⟨by simp [U],?_⟩
  exact fun h => h.2 (by simp [f])
abbrev ZeroComponentObstruction := p136_l58_counterexample

theorem exercise_5_4_7 {U : Set ℂ} {g : ℂ → ℂ} {p : ℂ} (m : p ∉ U)
    (d : Holomorphic g U) (v : ∀ z ∈ U, g z^2 = z-p)
    (T : Track U) (e : T.closed) : τ⁻¹*T.run (poleAt p) ≠ 1 := by
  have s := T.path.lt.le
  have C := (proposition_2_1_3 d).comp (p052_l28 T.path) T.inside
  have N (t) (ht : t ∈ Icc T.start T.stop) : g (T.curve t) ≠ 0 := by
    intro h
    have E := v _ (T.inside ht)
    rw [h,zero_pow (by decide)] at E
    exact m ((sub_eq_zero.mp E.symm) ▸ T.inside ht)
  obtain ⟨L,a,_⟩ := p093_l32 s C (p := 0) (by rintro ⟨t,ht,j⟩; exact N t ht j)
    (exp_log (by rw [sub_zero]; exact N _ (left_mem_Icc.mpr s)))
  have z (t) (ht : t ∈ Icc T.start T.stop) : exp (L t) = g (T.curve t) := by
    simpa using a.2 t ht
  obtain ⟨j,w⟩ := exp_eq_exp_iff_exists_int.mp ((z _ (right_mem_Icc.mpr s)).trans (by
    rw [z _ (left_mem_Icc.mpr s),show T.curve T.start = T.curve T.stop from e]))
  have F : follows T.curve p T.start T.stop (fun t => (↑(2:ℕ):ℂ)*L t) :=
    ⟨continuousOn_const.mul a.1,fun t ht => by rw [exp_nat_mul,z t ht,v _ (T.inside ht)]⟩
  have E : T.run (poleAt p) = τ*(2*(j:ℂ)) := by
    rw [Track.run,p095_l03 T.path (fun i => m (T.inside.image_subset i)) F,w,τ]
    push_cast
    ring
  rw [E,inv_mul_cancel_left₀ tau_ne]
  intro l
  have : 2*j = 1 := by exact_mod_cast l
  omega
abbrev SquareRootExcludesOneTurn := @exercise_5_4_7

theorem example_5_4_5 :
    let P := fun z : ℂ => z^4+12*z^3+24*z^2+4*z+6
    count P (ball 0 1) = 2 ∧ (∀ r : ℝ, 46 < r → count P (ball 0 r) = 4) ∧
      ∀ z, P z = 0 → ‖z‖ ≤ 46 := by
  intro P
  have D : Holomorphic P univ := by intro z _; unfold P; fun_prop
  let Q := fun z : ℂ => (24:ℂ)*z^2
  have H : Holomorphic Q univ := by intro z _; unfold Q; fun_prop
  have E : count Q (ball 0 1) = 2 := by
    have A := analytic isOpen_univ H 0 trivial
    have v : ZeroOfOrder Q 0 2 :=
      ⟨by decide,A,(factorIff isOpen_univ H trivial).mpr
        ⟨fun _ => 24,fun _ _ => differentiableAt_const _,by norm_num,by simp [Q,mul_comm]⟩⟩
    simpa [Pi.sub_def] using! countOnly (mem_ball_self one_pos)
      (fun z _ => analytic isOpen_univ H z trivial) v (by intro z _; simp [Q])
  have L (z : ℂ) (l : 46 < ‖z‖) : ‖z^4-P z‖ < ‖z^4‖ := by
    rw [show z^4-P z = -(((12*z^3+24*z^2)+4*z)+6) by unfold P; ring,norm_neg,norm_pow]
    have a := norm_add_le (12*z^3+24*z^2+4*z) 6
    have b := norm_add_le (12*z^3+24*z^2) (4*z)
    have c := norm_add_le (12*z^3) (24*z^2)
    norm_num [norm_mul,norm_pow] at a b c
    have j : 1 ≤ ‖z‖ := by linarith
    have m := mul_lt_mul_of_pos_right l (pow_pos (zero_lt_one.trans_le j) 3)
    nlinarith [pow_le_pow_right₀ j (by decide : 2 ≤ 3),pow_le_pow_right₀ j (by decide : 1 ≤ 3),
      one_le_pow₀ (n := 3) j]
  refine ⟨?_,fun r hr => ?_,fun z hz => le_of_not_gt fun l => by simpa [hz] using L z l⟩
  · rw [← E]
    symm
    apply strictDisc isOpen_univ one_pos (subset_univ _) H D
    intro z hz
    have h : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    rw [show Q z-P z = -(z^4+12*z^3+4*z+6) by unfold Q P; ring,norm_neg]
    have a := norm_add_le (z^4+12*z^3+4*z) 6
    have b := norm_add_le (z^4+12*z^3) (4*z)
    have c := norm_add_le (z^4) (12*z^3)
    norm_num [Q,norm_mul,norm_pow,h] at a b c ⊢
    linarith
  have h : 0 < r := by linarith
  have j := strictDisc (p := 0) isOpen_univ h (subset_univ _)
    (f := fun z => z^4) (fun _ _ => differentiableAt_fun_id.pow _) D (by
      intro z hz
      exact L z (by rwa [show ‖z‖ = r by simpa [mem_sphere] using hz]))
  simpa [originPower h (by decide : 0 < 4)] using j.symm
abbrev QuarticCounts := example_5_4_5

def stepSize (n : ℕ) : ℝ := 1/((n:ℝ)+1)

lemma smallStep (n : ℕ) : 0 < stepSize n ∧ stepSize n ≤ 1 := by
  unfold stepSize
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩

theorem p142_l32 :
    let F := fun n : ℕ => fun z : ℂ => z-(1-(stepSize n:ℂ))
    let G := fun n : ℕ => fun z : ℂ => z-(1+(stepSize n:ℂ))
    let f := fun z : ℂ => z-1
    TendstoUniformly F f atTop ∧ TendstoUniformly G f atTop ∧
      (∀ n, count (F n) (ball 0 1) = 1 ∧ count (G n) (ball 0 1) = 0) ∧
      count f (ball 0 1) = 0 ∧ f 1 = 0 := by
  intro F G f
  have h (c : ℂ) (u : ‖c‖ < 1) : count (fun z => z-c) (ball 0 1) = 1 := by
    simpa [Pi.sub_def] using! countOnly (mem_ball_zero_iff.mpr u)
      (fun _ _ => analyticAt_id.sub analyticAt_const) (centeredSimple c)
      (fun _ _ => sub_eq_zero.mp)
  have m (c : ℂ) (u : 1 ≤ ‖c‖) : count (fun z => z-c) (ball 0 1) = 0 :=
    countNone (fun _ _ => analyticAt_id.sub analyticAt_const)
      (fun z hz => sub_ne_zero.mpr fun e => u.not_gt (e ▸ mem_ball_zero_iff.mp hz))
  have l : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Metric.tendstoUniformly_iff.mpr ?_,Metric.tendstoUniformly_iff.mpr ?_,
    fun n => ⟨h _ ?_,m _ ?_⟩,m 1 (by simp),sub_self _⟩
  · intro ε hε
    filter_upwards [l.eventually (gt_mem_nhds hε)] with n hn
    intro z
    rw [dist_eq_norm,show f z-F n z = -(stepSize n:ℂ) by unfold f F; ring]
    simpa [abs_of_pos (smallStep n).1] using hn
  · intro ε hε
    filter_upwards [l.eventually (gt_mem_nhds hε)] with n hn
    intro z
    rw [dist_eq_norm,show f z-G n z = (stepSize n:ℂ) by unfold f G; ring]
    simpa [abs_of_pos (smallStep n).1] using hn
  · rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (smallStep n).2)]
    exact sub_lt_self _ (smallStep n).1
  rw [← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs]
  exact (le_add_of_nonneg_right (smallStep n).1.le).trans (le_abs_self _)
abbrev BoundaryZeroInstability := p142_l32

theorem example_5_4_8_real :
    TendstoUniformly (fun n x => x^2+stepSize n) (fun x : ℝ => x^2) atTop ∧
    (∀ n (x : ℝ), x^2+stepSize n ≠ 0) ∧
    analyticOrderAt (fun x : ℝ => x^2) 0 = 2 := by
  have l : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Metric.tendstoUniformly_iff.mpr ?_,
    fun n x => (add_pos_of_nonneg_of_pos (sq_nonneg x) (smallStep n).1).ne',?_⟩
  · intro ε h
    filter_upwards [l.eventually (gt_mem_nhds h)] with n hn
    intro x
    simpa [Real.dist_eq,abs_of_pos (smallStep n).1] using hn
  simpa using (show analyticOrderAt (fun x : ℝ => (x-0)^2) 0 = ↑(2:ℕ) from
    analyticOrderAt_centeredMonomial)
abbrev RealHurwitzFailure := example_5_4_8_real

theorem example_5_4_8_complex :
    let F := fun n : ℕ => fun z : ℂ => z^2+(stepSize n:ℂ)
    TendstoUniformly F (fun z => z^2) atTop ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, count (F n) (ball 0 ε) = 2) ∧
    ∀ n z, F n z = 0 ↔ z = I/Real.sqrt ((n:ℝ)+1) ∨ z = -(I/Real.sqrt ((n:ℝ)+1)) := by
  intro F
  have l : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have D (n) : Holomorphic (F n) univ := fun _ _ => (differentiableAt_fun_id.pow 2).add_const _
  refine ⟨Metric.tendstoUniformly_iff.mpr ?_,fun ε h => ?_,fun n z => ?_⟩
  · intro ε h
    filter_upwards [l.eventually (gt_mem_nhds h)] with n hn
    intro z
    simpa [F,dist_eq_norm,abs_of_pos (smallStep n).1] using hn
  · filter_upwards [l.eventually (gt_mem_nhds (sq_pos_of_pos h))] with n hn
    have E := strictDisc (p := 0) isOpen_univ h (subset_univ _) (f := fun z => z^2)
      (fun _ _ => differentiableAt_fun_id.pow _) (D n) (by
        intro z hz
        have a : ‖z‖ = ε := by simpa [mem_sphere] using hz
        simpa [F,norm_pow,a,abs_of_pos (smallStep n).1] using hn)
    simpa [originPower h (by decide : 0 < 2)] using E.symm
  rw [← sq_eq_sq_iff_eq_or_eq_neg,div_pow,I_sq,← ofReal_pow,Real.sq_sqrt (by positivity)]
  simp [F,stepSize,add_eq_zero_iff_eq_neg,div_eq_mul_inv]
abbrev ComplexSplitPair := example_5_4_8_complex

theorem exercise_5_4_19_a :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, F n ∈ Automorphisms disc) ∧ CompactLimit F (fun _ => -1) disc := by
  let a := fun n => 1-stepSize n
  have A (n) : (a n:ℂ) ∈ disc := by
    change ‖(a n:ℂ)‖ < 1
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (smallStep n).2)]
    exact sub_lt_self _ (smallStep n).1
  refine ⟨fun n => Shift (a n),fun n => (exercise_3_5_4_iii (A n)).1,?_⟩
  intro K s k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε h
  rcases K.eq_empty_or_nonempty with rfl|m
  · simp
  obtain ⟨x,hx,b⟩ := k.exists_isMaxOn m continuous_norm.continuousOn
  have H : ‖x‖ < 1 := s hx
  have L : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [L.eventually (gt_mem_nhds (show 0 < ε*(1-‖x‖)/2 by
    exact half_pos (mul_pos h (sub_pos.mpr H))))] with n hn
  intro z hz
  have Z : ‖z‖ < 1 := s hz
  have N : 1-(a n:ℂ)*z ≠ 0 := by simpa using denom (A n) Z.le
  have W : 1-‖x‖ ≤ ‖1-(a n:ℂ)*z‖ := by
    have t : ‖(a n:ℂ)*z‖ ≤ ‖x‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖(a n:ℂ)‖ ≤ 1 from
        (show ‖(a n:ℂ)‖ < 1 from A n).le)).trans (b hz)
    have u := norm_sub_norm_le (1:ℂ) ((a n:ℂ)*z)
    rw [norm_one] at u
    linarith
  have E : Shift (a n) z-(-1) = (stepSize n:ℂ)*(1+z)/(1-(a n:ℂ)*z) := by
    simp only [Shift,p088_l29,conj_ofReal]
    rw [sub_eq_add_neg,neg_neg,div_add_one N,div_left_inj' N]
    simp [a]
    <;> ring
  rw [dist_comm,dist_eq_norm,E,norm_div,div_lt_iff₀ (norm_pos_iff.mpr N),norm_mul,
    norm_real,Real.norm_eq_abs,abs_of_pos (smallStep n).1]
  have R : ‖1+z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  exact (mul_le_mul_of_nonneg_left R (smallStep n).1.le).trans_lt
    ((by linarith : stepSize n*2 < ε*(1-‖x‖)).trans_le (mul_le_mul_of_nonneg_left W h.le))
abbrev AutomorphismsCollapseOnCompacta := exercise_5_4_19_a

theorem exercise_5_4_19_hint {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (a : ∀ n, F n ∈ Automorphisms disc) (l : TendstoUniformlyOn F f atTop (closedBall 0 1)) :
    InjOn f disc ∧ ∀ z ∈ disc, deriv f z ≠ 0 := by
  have L : CompactLimit F f disc := fun _ s _ => l.mono
    (s.trans (by rw [unitDisc]; exact ball_subset_closedBall))
  have c : IsPreconnected disc := by rw [unitDisc]; exact (convex_ball _ _).isPreconnected
  have D (n) : Holomorphic (F n) disc := (a n).2.1
  have i := corollary_5_4_9 discOpen c D L (fun n => (a n).1.injOn)
  suffices h : InjOn f disc from ⟨h,lemma_5_6_1 discOpen (limitHolo discOpen D L) h⟩
  refine i.resolve_right ?_
  rintro ⟨q,e⟩
  obtain ⟨n,h⟩ := (Metric.tendstoUniformlyOn_iff.mp l (1/4) (by norm_num)).exists
  have B (w) (hw : w ∈ disc) : dist q w < 1/4 := by
    obtain ⟨z,hz,rfl⟩ := (a n).1.surjOn hw
    rw [← e z hz]
    exact h z (ball_subset_closedBall (by rwa [← unitDisc]))
  have H := dist_triangle (0:ℂ) q (1/2)
  rw [dist_comm (0:ℂ) q] at H
  have v : (1/2:ℂ) ∈ disc := by norm_num [disc,norm_div]
  norm_num [norm_div] at H
  have b₀ := B 0 zeroDisc
  rw [dist_zero_right] at b₀
  linarith [B _ v]
abbrev ClosedDiscLimitUnivalent := @exercise_5_4_19_hint

theorem exercise_5_4_19_b {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (a : ∀ n, F n ∈ Automorphisms disc) (l : TendstoUniformlyOn F f atTop (closedBall 0 1)) :
    f ∈ Automorphisms disc := by
  have s : disc ⊆ closedBall (0:ℂ) 1 := by rw [unitDisc]; exact ball_subset_closedBall
  have D := limitHolo discOpen (F := F) (f := f) (fun n => (a n).2.1)
    (fun _ k _ => l.mono (k.trans s))
  have i := (exercise_5_4_19_hint a l).1
  have j : ¬∃ w, ∀ z ∈ disc, f z = w := by
    rintro ⟨w,m⟩
    exact noFlatInj discOpen i zeroDisc ((discOpen.eventually_mem zeroDisc).mono
      fun z hz => (m z hz).trans (m 0 zeroDisc).symm)
  have c : IsConnected disc := by rw [unitDisc]; exact (convex_ball _ _).isConnected ⟨_,mem_ball_self one_pos⟩
  have E : f '' disc = disc := by
    refine (exercise_5_5_5 discOpen c (by rw [unitDisc]; exact isBounded_ball) D j ?_).trans unitDisc.symm
    intro p hp
    apply Metric.tendsto_nhds.mpr
    intro ε h
    obtain ⟨n,H⟩ := (Metric.tendstoUniformlyOn_iff.mp l (ε/2) (half_pos h)).exists
    have t : closedBall (0:ℂ) (1-ε/2) ⊆ disc := by
      rw [unitDisc]; exact closedBall_subset_ball (sub_lt_self _ (half_pos h))
    have K := p089_l18 (a n) t (isCompact_closedBall _ _)
    have u : p ∉ disc := by simpa [discOpen.interior_eq] using hp.2
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (K.isClosed.compl_mem_nhds (fun m => u m.1))] with z hz v
    have b : 1-ε/2 < ‖F n z‖ := lt_of_not_ge fun k => v ⟨hz,mem_closedBall_zero_iff.mpr k⟩
    have w : ‖F n z‖ < 1 := (a n).1.mapsTo hz
    have r := (abs_norm_sub_norm_le (f z) (F n z)).trans_lt
      (show ‖f z-F n z‖ < ε/2 by rw [← dist_eq_norm]; exact H z (s hz))
    rw [abs_lt] at r
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have B := (theorem_5_6_3 discOpen D i).2.2
  rwa [E] at B
abbrev UniformDiscAutomorphismLimit := @exercise_5_4_19_b

def realPerturbation (n : ℕ) (x : ℝ) :=
  let a := 1/((n:ℝ)+1)
  x*(x-a)*(x+a)/(a^2+x^2)

theorem exercise_5_4_20_a : TendstoUniformly realPerturbation id atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε h
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)] with n hn
  intro x
  let a := 1/((n:ℝ)+1)
  have k : 0 < a := by unfold a; positivity
  have v : 0 < a^2+x^2 := by positivity
  rw [Real.dist_eq,id_eq,show x-realPerturbation n x = 2*x*a^2/(a^2+x^2) by
    change x-x*(x-a)*(x+a)/(a^2+x^2) = _
    field_simp
    <;> ring,abs_div,abs_of_pos v,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine lt_of_le_of_lt ((div_le_iff₀ v).mpr ?_) (show a < ε from hn)
  have H := mul_nonneg k.le (sq_nonneg (|x|-a))
  nlinarith [show |x|^2*a = x^2*a by rw [sq_abs]]
abbrev RealPerturbationUniform := exercise_5_4_20_a

theorem exercise_5_4_20_b {ε : ℝ} (h : 0 < ε) :
    (∀ᶠ n in atTop, ∃ a ∈ Ioo (0:ℝ) ε, ∀ x : ℝ, realPerturbation n x = 0 ↔
      x = -a ∨ x = 0 ∨ x = a) ∧
      (∀ x : ℝ, id x = 0 ↔ x = 0) ∧ deriv (id : ℝ → ℝ) 0 = 1 := by
  refine ⟨?_,fun x => Iff.rfl,by simp⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds h)] with n hn
  let a := 1/((n:ℝ)+1)
  have k : 0 < a := by unfold a; positivity
  refine ⟨a,⟨k,hn⟩,fun x => ?_⟩
  have j : 0 < a^2+x^2 := by positivity
  change x*(x-a)*(x+a)/(a^2+x^2) = 0 ↔ _
  simp only [div_eq_zero_iff,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,j.ne']
  tauto
abbrev ThreeRealZeros := @exercise_5_4_20_b

def complexPerturbation (n : ℕ) (z : ℂ) :=
  let a := (stepSize n:ℂ)
  z*(z-a)*(z+a)/(a^2+z^2)

theorem exercise_5_4_20_c {ε : ℝ} (h : 0 < ε) (f : ℂ → ℂ) :
    ¬TendstoUniformlyOn complexPerturbation f atTop (ball 0 ε) := by
  intro l
  have L : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have E (z : ℂ) (hz : z ∈ ball 0 ε) (n : z ≠ 0) : f z = z := by
    let g := fun t : ℝ => z*(z-t)*(z+t)/((t:ℂ)^2+z^2)
    have c : ContinuousAt g 0 := by
      unfold g
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [n])
    have e : g 0 = z := by simp [g]; field_simp
    have k := c.tendsto.comp L
    rw [e] at k
    exact tendsto_nhds_unique (l.tendsto_at hz) k
  obtain ⟨n,j,k⟩ := ((Metric.tendstoUniformlyOn_iff.mp l 1 one_pos).and
    (L.eventually (gt_mem_nhds (half_pos h)))).exists
  let a := stepSize n
  have u : 0 < a := (smallStep n).1
  let z : ℂ := I*a*(1+a)
  have N : ‖z‖ = a*(1+a) := by
    unfold z
    rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos u,
      ← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hz : z ∈ ball 0 ε := mem_ball_zero_iff.mpr (by
    rw [N]
    nlinarith [(smallStep n).2,show a < ε/2 from k,show a ≤ 1 from (smallStep n).2])
  have b := j z hz
  rw [E z hz (norm_pos_iff.mp (by rw [N]; positivity)),dist_eq_norm] at b
  have m : (a:ℂ)^2 + z^2 = -(a:ℂ)^3*(2+a) := by
    unfold z
    rw [mul_pow,mul_pow,I_sq]
    ring
  have n₀ : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr u.ne'
  have n₁ : (2:ℂ)+a ≠ 0 := by exact_mod_cast (show 2+a ≠ 0 by positivity)
  have X : z-complexPerturbation n z = -I*((2*(1+a)/(2+a):ℝ):ℂ) := by
    change z-z*(z-a)*(z+a)/((a:ℂ)^2+z^2) = _
    rw [show z*(z-a)*(z+a) = z*((a:ℂ)^2+z^2)-2*z*(a:ℂ)^2 by ring,m]
    push_cast
    field_simp [n₀,n₁]
    <;> unfold z
    <;> ring
  rw [X,norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),div_lt_iff₀ (by positivity)] at b
  linarith
abbrev NoComplexUniformLimit := @exercise_5_4_20_c

theorem exercise_5_6_4 {U V : Set ℂ} {k : ℕ} {f : ℂ → ℂ}
    (o : IsOpen U) (d : Holomorphic f U) (m : MapsTo f U V)
    (b : ∀ w ∈ V, {z ∈ U | f z = w}.Finite ∧ {z ∈ U | f z = w}.ncard = k) :
    ∀ p ∈ U, deriv f p ≠ 0 := by
  classical
  intro p hp
  let S := {z ∈ U | f z = f p}
  have a : p ∈ S := ⟨hp,rfl⟩
  have s : S.Finite := (b _ (m hp)).1
  obtain ⟨W,u,l⟩ := s.t2_separation
  let D := fun z => U ∩ W z
  have H : ∀ᶠ w in 𝓝 (f p), ∀ z ∈ S, w ∈ f '' D z := by
    apply (eventually_all_finite s).mpr
    intro z hz
    have v : ¬∀ᶠ y in 𝓝 z, f y = f z := by
      intro e
      obtain ⟨y,⟨hy,j⟩,n⟩ := ((((o.eventually_mem hz.1).and e).filter_mono
        nhdsWithin_le_nhds).and (offFinite s z)).exists
      exact n ⟨hy,j.trans hz.2⟩
    rw [← hz.2]
    exact imageNhd (analytic o d _ hz.1) v (inter_mem (o.mem_nhds hz.1) ((u z).2.mem_nhds (u z).1))
  obtain ⟨B,t,r,h⟩ := _root_.mem_nhds_iff.mp H
  let A := D p ∩ f ⁻¹' B
  have K : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem ((o.inter (u p).2).mem_nhds hz.1)
      ((d z hz.1.1).continuousAt.preimage_mem_nhds (r.mem_nhds hz.2))
  refine lemma_5_6_1 K (fun z hz => d z hz.1.1) ?_ p ⟨⟨hp,(u p).1⟩,h⟩
  intro x hx y hy e
  have M : ∀ z ∈ S, ∃ q ∈ D z, f q = f x := t hx.2
  choose! g hg j using M
  have i : InjOn g S := by
    intro z hz w hw E
    by_contra v
    exact Set.disjoint_left.mp (l hz hw v) (hg z hz).2 (E.symm ▸ (hg w hw).2)
  have L : g '' S = {z ∈ U | f z = f x} := by
    apply Set.eq_of_subset_of_ncard_le _ _ (b _ (m hx.1.1)).1
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hg z hz).1,j z hz⟩
    rw [i.ncard_image,(b _ (m hx.1.1)).2]
    exact (b _ (m hp)).2.ge
  have J (z) (hz : z ∈ D p) (eq : f z = f x) : z = g p := by
    obtain ⟨w,hw,rfl⟩ := (show z ∈ g '' S by rw [L]; exact ⟨hz.1,eq⟩)
    have R : w = p := by_contra fun v =>
      Set.disjoint_left.mp (l hw a v) (hg w hw).2 hz.2
    rw [R]
  exact (J x hx.1 rfl).trans (J y hy.1 e.symm).symm
abbrev ConstantFiniteFiberRegularity := @exercise_5_6_4

theorem exercise_5_6_5_c (g : ℂ → ℂ) (h : ∀ w, g w ^ 2 = w) : ¬ Continuous g :=
  fun k => p037_l35 ⟨g,k.continuousOn,fun z _ => h z⟩
abbrev NoContinuousQuadraticLabel := exercise_5_6_5_c

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
