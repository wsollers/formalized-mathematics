import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Density
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.OpenMapping
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Metric Complex Bornology Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {f g : ℂ → ℂ} {p : ℂ} {U S : Set ℂ} {M : ℝ}

lemma fillDiscrete (o : IsOpen U) (u : IsOpen (U \ S))
    (s : ∀ p ∈ U, p ∈ S → ∀ᶠ z in 𝓝[≠] p, z ∉ S)
    (d : Holomorphic f (U \ S)) (b : ∀ z ∈ U \ S, ‖f z‖ ≤ M) :
    ∃ F, Holomorphic F U ∧ EqOn f F (U \ S) ∧ ∀ z ∈ U, ‖F z‖ ≤ M := by
  classical
  let F := fun p => if p ∈ S then limUnder (𝓝[≠] p) f else f p
  have E : EqOn f F (U \ S) := fun z hz => by simp [F,hz.2]
  suffices C : ∀ z ∈ U, DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M from
    ⟨F,fun z hz => (C z hz).1,E,fun z hz => (C z hz).2⟩
  intro z hz
  by_cases h : z ∈ S
  · have H : ∀ᶠ x in 𝓝[≠] z, x ∈ U \ S :=
      ((o.eventually_mem hz).filter_mono nhdsWithin_le_nhds).and (s _ hz h)
    have D : Isolated f z := H.mono d
    have B := H.mono b
    obtain ⟨q,t⟩ := finiteLimit ((boundedExtension D).mp ⟨M,B⟩)
    have V : F z = q := by simp [F,h,t.limUnder_eq]
    refine ⟨(fillLimit D t).differentiableAt.congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [eventually_nhdsWithin_iff.mp H] with x hx
      by_cases e : x = z
      · simp [e,V]
      rw [Function.update_of_ne e]
      exact (E (hx e)).symm
    rw [V]
    exact le_of_tendsto t.norm B
  have j : z ∈ U \ S := ⟨hz,h⟩
  exact ⟨(d z j).congr_of_eventuallyEq ((u.eventually_mem j).mono fun _ k => (E k).symm),
    by rw [← E j]; exact b _ j⟩

theorem exercise_5_2_1 (c : IsClosed S) (s : ∀ p ∈ S, ∀ᶠ z in 𝓝[≠] p, z ∉ S)
    (d : Holomorphic f Sᶜ) (b : MapsTo f Sᶜ (ball 0 1)) :
    ∃ a, ∀ z ∉ S, f z = a := by
  have h : Holomorphic f (univ \ S) := by simpa [Set.compl_eq_univ_sdiff] using d
  obtain ⟨F,D,E,B⟩ := fillDiscrete isOpen_univ (isOpen_univ.sdiff c)
    (fun p _ => s p) h (M := 1) (fun _ hz => (mem_ball_zero_iff.mp (b hz.2)).le)
  obtain ⟨a,m⟩ := boundedConstant (f := F) (fun z => D z trivial) (fun z => B z trivial)
  exact ⟨a,fun z hz => (E ⟨trivial,hz⟩).trans (m z)⟩
abbrev BoundedOffDiscreteConstant := @exercise_5_2_1

theorem exercise_5_2_4 {x : ℕ → ℂ} (o : IsOpen U) (hp : p ∈ U)
    (l : Tendsto x atTop (𝓝 p)) (d : Holomorphic f (U \ insert p (range x)))
    (b : ∀ z ∈ U \ insert p (range x), ‖f z‖ ≤ M) :
    ∃ F, Holomorphic F U ∧ EqOn f F (U \ insert p (range x)) := by
  let V := U \ {p}
  have O : IsOpen V := o.sdiff isClosed_singleton
  have H : V \ (insert p (range x)) = U \ insert p (range x) := by unfold V; ext; simp; tauto
  have s : ∀ z ∈ V, z ∈ insert p (range x) → ∀ᶠ w in 𝓝[≠] z, w ∉ insert p (range x) := by
    intro z hz _
    obtain ⟨A,B,a,j,u,v,e⟩ := t2_separation (show z ≠ p from hz.2)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (l.eventually (j.mem_nhds v))
    let T := x '' (↑(Finset.range N) : Set ℕ)
    have hT : IsClosed (T \ {z}) := ((Finset.range N).finite_toSet.image x).sdiff.isClosed
    filter_upwards [nhdsWithin_le_nhds (a.mem_nhds u),self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hT.compl_mem_nhds (show z ∉ T \ {z} by simp))] with w hw k t
    rintro (rfl|⟨i,rfl⟩)
    · exact Set.disjoint_left.mp e hw v
    rcases lt_or_ge i N with m|m
    · exact t ⟨⟨i,Finset.mem_range.mpr m,rfl⟩,k⟩
    exact Set.disjoint_left.mp e hw (hN i m)
  obtain ⟨G,D,E,B⟩ := fillDiscrete O (by rw [H]; exact o.sdiff l.isCompact_insert_range.isClosed)
    s (f := f) (M := M) (by rwa [H]) (by rwa [H])
  rw [H] at E
  obtain ⟨F,a,t⟩ := theorem_5_2_2 o hp D
    ⟨M,by filter_upwards [nhdsWithin_le_nhds (o.mem_nhds hp),self_mem_nhdsWithin]
      with z hz j; exact B z ⟨hz,j⟩⟩
  exact ⟨F,a,fun z hz => (E hz).trans (t ⟨hz.1,fun e => hz.2 (Or.inl e)⟩)⟩
abbrev RemoveConvergingSequence := @exercise_5_2_4

private lemma sineBoundary (z : ℂ) (h : 1 ≤ |z.im| ∨ |Real.sin z.re| = 1) :
    Real.exp |z.im| ≤ 4 * ‖sin z‖ := by
  rcases h with h|h
  · have E : Real.exp |z.im| - Real.exp (-|z.im|) ≤ 2*‖sin z‖ := by
      have a := norm_sub_norm_le (exp (-z*I)) (exp (z*I))
      have b := norm_sub_norm_le (exp (z*I)) (exp (-z*I))
      rw [norm_sub_rev] at b
      simp only [norm_exp,mul_I_re,neg_im,neg_neg] at a b
      rw [neg_mul] at a b
      rw [Complex.sin,norm_div,norm_mul,norm_I,mul_one]
      norm_num
      rcases le_total 0 z.im with u|u
      · rw [abs_of_nonneg u]; linarith
      · rw [abs_of_nonpos u,neg_neg]; linarith
    have l : Real.exp (-|z.im|) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg z.im))
    linarith [Real.add_one_le_exp |z.im|]
  have B := abs_re_le_norm (sin z)
  have E : (sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [Complex.sin_eq,← ofReal_sin,← ofReal_cos,← ofReal_cosh,← ofReal_sinh]
    simp [mul_re,mul_im,← ofReal_sin]
  rw [E,abs_mul,h,one_mul,Real.cosh_eq] at B
  have G := (le_abs_self _).trans B
  rcases le_total 0 z.im with u|u
  · rw [abs_of_nonneg u]; linarith [Real.exp_pos (-z.im),norm_nonneg (sin z)]
  · rw [abs_of_nonpos u]; linarith [Real.exp_pos z.im,norm_nonneg (sin z)]

theorem exercise_5_2_6 (d : Differentiable ℂ f) (b : ∀ z, ‖f z‖ ≤ Real.exp |z.im|)
    (j : deriv f 0 = 1) (v : ∀ n : ℤ, f (n*Real.pi) = 0) : f = sin := by
  let G := fun z => if sin z = 0 then deriv f z/cos z else f z/sin z
  have Z (z) (h : sin z = 0) : f z = 0 := by
    obtain ⟨n,rfl⟩ := Complex.sin_eq_zero_iff.mp h
    exact v n
  have D : Differentiable ℂ G := by
    intro p
    by_cases a : sin p = 0
    case neg =>
      apply ((d p).div (differentiable_sin p) a).congr_of_eventuallyEq
      filter_upwards [continuous_sin.continuousAt.eventually_ne a] with z hz using if_neg hz
    have k : cos p ≠ 0 := by
      rcases Complex.sin_eq_zero_iff_cos_eq.mp a with e|e <;> simp [e]
    have ds : Differentiable ℂ (dslope sin p) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
        differentiable_sin.differentiableOn)
    have df : Differentiable ℂ (dslope f p) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr d.differentiableOn)
    have K : dslope sin p p ≠ 0 := by rw [dslope_same,(hasDerivAt_sin p).deriv]; exact k
    apply ((df p).div (ds p) K).congr_of_eventuallyEq
    filter_upwards [(ds p).continuousAt.eventually_ne K] with z hz
    by_cases u : z = p
    · simp [G,u,a,dslope_same,(hasDerivAt_sin p).deriv]
    rw [dslope_of_ne _ u,slope_def_field,a,sub_zero] at hz
    have l : sin z ≠ 0 := fun q => hz (by rw [q,zero_div])
    simp only [G,if_neg l,Pi.div_apply,dslope_of_ne _ u,slope_def_field,Z p a,a,sub_zero]
    field_simp [sub_ne_zero.mpr u]
  have B (z : ℂ) : ‖G z‖ ≤ 4 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (|z.re|/Real.pi)
    let R := Real.pi/2+n*Real.pi
    let S := |z.im|+1
    have t : |z.re| < R := by
      unfold R
      linarith [(div_lt_iff₀ Real.pi_pos).mp hn,Real.pi_pos]
    have l : |z.im| < S := lt_add_one _
    have r := (abs_nonneg _).trans_lt t
    have s := (abs_nonneg _).trans_lt l
    have J : |Real.sin R| = 1 := by
      simp [R,Real.sin_add_nat_mul_pi,abs_pow]
    let V := reProdIm (Ioo (-R) R) (Ioo (-S) S)
    have u : z ∈ V := ⟨abs_lt.mp t,abs_lt.mp l⟩
    refine norm_le_of_forall_mem_frontier_norm_le
      ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) D.diffContOnCl ?_ (subset_closure u)
    intro w hw
    have L : Real.exp |w.im| ≤ 4*‖sin w‖ := by
      apply sineBoundary
      rw [frontier_reProdIm,frontier_Ioo (neg_lt_self r),frontier_Ioo (neg_lt_self s)] at hw
      rcases hw with hw|hw
      · left
        have i : 1 ≤ S := by unfold S; linarith [abs_nonneg z.im]
        rcases hw.2 with e|e <;> simpa [show w.im = _ from e,abs_of_pos s] using i
      · right
        rcases hw.1 with e|e <;> simpa [show w.re = _ from e] using J
    have N : 0 < ‖sin w‖ := by linarith [Real.exp_pos |w.im|]
    rw [show G w = f w/sin w from if_neg (norm_pos_iff.mp N),norm_div,div_le_iff₀ N]
    exact (b w).trans L
  obtain ⟨c,E⟩ := boundedConstant D B
  have Y : c = 1 := by simpa [G,j] using (E 0).symm
  ext1 z
  by_cases l : sin z = 0
  · exact (Z z l).trans l.symm
  have M : f z / sin z = 1 := by simpa [G,l,Y] using E z
  simpa using (div_eq_iff l).mp M
abbrev SineGrowthRigidity := @exercise_5_2_6

theorem exercise_5_2_7 (a : Differentiable ℂ f) (b : Differentiable ℂ g)
    (h : ∀ z, ‖f z‖ ≤ ‖g z‖) : ∃ c : ℂ, ∀ z, f z = c*g z := by
  have B (z) (hz : g z = 0) : f z = 0 :=
    norm_eq_zero.mp (le_antisymm (by simpa [hz] using h z) (norm_nonneg _))
  have d : Holomorphic g univ := fun z _ => b z
  rcases p122_l05 isOpen_univ isPreconnected_univ d with e|e
  · exact ⟨0,fun z => by rw [B z (e trivial),zero_mul]⟩
  let S := {z | g z = 0}
  have t : IsClosed S := isClosed_eq b.continuous continuous_const
  have n (z) (_ : z ∈ (univ : Set ℂ)) (hz : z ∈ S) : ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
    obtain ⟨_,v⟩ := e z trivial hz
    exact zeroGerm v
  obtain ⟨F,D,E,m⟩ := fillDiscrete isOpen_univ (isOpen_univ.sdiff t) n
    (f := f/g) (M := 1) (fun z hz => (a z).div (b z) hz.2)
    (fun z hz => by rw [Pi.div_apply,norm_div]; exact
      (div_le_one (norm_pos_iff.mpr (show g z ≠ 0 from hz.2))).mpr (h z))
  obtain ⟨c,C⟩ := boundedConstant (f := F) (fun z => D z trivial) (fun z => m z trivial)
  refine ⟨c,fun z => ?_⟩
  by_cases j : g z = 0
  · rw [B z j,j,mul_zero]
  exact (div_eq_iff j).mp ((E ⟨trivial,j⟩).trans (C z))
abbrev EntireDomination := @exercise_5_2_7

theorem exercise_5_2_12 (d : Holomorphic f (ball 0 1 \ {0}))
    (n : ¬EqOn f 0 (ball 0 1 \ {0}))
    (h : {z ∈ ball (0:ℂ) (1/2) \ {0} | f z = 0}.Infinite) : Essential f 0 := by
  have i := puncture isOpen_ball (mem_ball_self one_pos) d
  apply (wild i).mpr
  intro b
  have A := analytic (isOpen_ball.sdiff isClosed_singleton) d
  have m : MeromorphicOn f (ball 0 1) := by
    intro z hz
    by_cases e : z = 0
    · rwa [e]
    exact (A z ⟨hz,e⟩).meromorphicAt
  have u := (m.exists_meromorphicOrderAt_ne_top_iff_forall
    (show IsConnected (ball (0:ℂ) 1) from
      ⟨⟨0,mem_ball_self one_pos⟩,(convex_ball _ _).isPreconnected⟩)).mp
  have v : ∀ z : ball (0:ℂ) 1, meromorphicOrderAt f z ≠ ⊤ := by
    apply u
    by_contra! j
    apply n
    intro z hz
    have t := j ⟨z,hz.1⟩
    by_contra e
    rw [(A z hz).meromorphicOrderAt_eq,(A z hz).analyticOrderAt_eq_zero.mpr e] at t
    simp at t
  obtain ⟨z,hz,e⟩ := h.exists_accPt_of_subset_isCompact (isCompact_closedBall (0:ℂ) (1/2))
    (fun _ k => ball_subset_closedBall k.1.1)
  have k := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hz
  obtain ⟨w,hw,q⟩ := ((accPt_iff_frequently_nhdsNE.mp e).and_eventually
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (m z k)).mp (v ⟨z,k⟩))).exists
  exact q hw.2
abbrev AccumulatingDiscZeros := @exercise_5_2_12

theorem exercise_5_2_16 (a : AnalyticAt ℂ f 0) (e : f 0 = 0)
    (n : ¬∀ᶠ z in 𝓝 (0:ℂ), f z = f 0) (d : Isolated g 0) :
    Isolated (g ∘ f) 0 ∧ (Removable (g ∘ f) 0 ↔ Removable g 0) ∧
      (Pole (g ∘ f) 0 ↔ Pole g 0) ∧ (Essential (g ∘ f) 0 ↔ Essential g 0) := by
  have t : Tendsto f (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [e] using
      (a.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)),?_⟩
    have q : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 :=
      a.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun h => n (by simpa [e] using h))
    exact q
  have inv (P : ℂ → Prop) (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), P (f z)) : ∀ᶠ w in 𝓝[≠] (0:ℂ), P w := by
    have H := imageNhd a n (eventually_nhdsWithin_iff.mp h)
    rw [e] at H
    filter_upwards [nhdsWithin_le_nhds H,self_mem_nhdsWithin] with w hw j
    obtain ⟨z,hz,rfl⟩ := hw
    exact hz fun u => j (by rw [show z = 0 from u,e]; rfl)
  have D : Isolated (g ∘ f) 0 := by
    filter_upwards [a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,t.eventually d]
      with z hz k
    exact k.comp z hz.differentiableAt
  have R : Removable (g ∘ f) 0 ↔ Removable g 0 := by
    rw [← boundedExtension D,← boundedExtension d]
    exact ⟨fun ⟨M,h⟩ => ⟨M,inv (fun z => ‖g z‖ ≤ M) h⟩,fun ⟨M,h⟩ => ⟨M,t.eventually h⟩⟩
  have S : Pole (g ∘ f) 0 ↔ Pole g 0 :=
    ⟨fun h => ⟨d,fun K hK => inv (fun z => g z ∈ K) (h.2 hK)⟩,fun h => ⟨D,h.2.comp t⟩⟩
  exact ⟨D,R,S,by simp only [Essential,p124_l46,D,d,R,S]⟩
abbrev CompositionPreservesType := @exercise_5_2_16

theorem exercise_5_2_16_order {k : ℕ} (a : AnalyticAt ℂ f 0) (e : f 0 = 0)
    (j : deriv f 0 ≠ 0) (h : PoleOfOrder g 0 k) : PoleOfOrder (g ∘ f) 0 k := by
  have v : SimpleZero f 0 := ⟨one_pos,a,by simpa using a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e j⟩
  have n : ¬∀ᶠ z in 𝓝 (0:ℂ), f z = f 0 := by
    intro l
    obtain ⟨z,b,c⟩ := ((zeroGerm v).and (l.filter_mono nhdsWithin_le_nhds)).exists
    exact b (c.trans e)
  have t : Tendsto f (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [e] using
      (a.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)),zeroGerm v⟩
  obtain ⟨G,b,c⟩ := p126_l39 h
  have P := (exercise_5_2_16 a e n h.1.1).2.2.1.mpr h.1
  have A : AnalyticAt ℂ (G ∘ f) 0 := (show AnalyticAt ℂ G (f 0) by rw [e]; exact b.2.1).comp a
  refine reciprocalOrder P (g := G ∘ f) ⟨b.1,A,?_⟩ (t.eventually c)
  obtain ⟨u,hu,bu,eu⟩ := a.analyticOrderAt_eq_natCast.mp v.2.2
  obtain ⟨w,hw,bw,ew⟩ := b.2.1.analyticOrderAt_eq_natCast.mp b.2.2
  apply A.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun z => u z^k*w (f z),(hu.pow _).mul
    ((show AnalyticAt ℂ w (f 0) by rwa [e]).comp a),mul_ne_zero (pow_ne_zero _ bu)
      (by rwa [e]),?_⟩
  have L := a.continuousAt.tendsto
  rw [e] at L
  filter_upwards [eu,L.eventually ew] with z m l
  rw [Function.comp_apply,l,smul_eq_mul,smul_eq_mul,sub_zero,sub_zero]
  simp only [smul_eq_mul,sub_zero,pow_one] at m
  exact by rw [show f z ^ k = z^k*u z^k by rw [m,mul_pow]]; ring
abbrev UnramifiedPoleOrder := @exercise_5_2_16_order

lemma poleCoversInfinity (h : Pole f p) (V : Set ℂ) (m : V ∈ 𝓝[≠] p) :
    f '' V ∈ cobounded ℂ := by
  obtain ⟨g,k,v,e⟩ := inverseZero h
  have a := zeroValue v
  have n : ¬∀ᶠ z in 𝓝 p, g z = g p := by
    intro j
    obtain ⟨z,u,t⟩ := ((zeroGerm v).and (j.filter_mono nhdsWithin_le_nhds)).exists
    exact u (t.trans a)
  have H := imageNhd v.2.1 n (eventually_nhdsWithin_iff.mp
    ((eventually_mem_set.mpr m).and e))
  rw [a] at H
  filter_upwards [tendsto_inv₀_cobounded H,
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with w hw l
  obtain ⟨z,hz,t⟩ := hw
  have b : z ≠ p := by
    rintro rfl
    exact inv_ne_zero (norm_pos_iff.mp l) (t.symm.trans a)
  exact ⟨z,(hz b).1,inv_injective ((hz b).2.trans t)⟩

theorem exercise_5_2_17 (h : Pole f p) : Essential (fun z => exp (f z)) p := by
  have D : Isolated (fun z => exp (f z)) p := h.1.mono fun _ t => t.cexp
  have B (b : ℝ) : ∃ᶠ z in 𝓝[≠] p, ‖exp (f z)‖ = Real.exp b := by
    intro j
    have u := poleCoversInfinity h _ j
    have t : Tendsto (fun x : ℝ => (b:ℂ)+x*I) atTop (cobounded ℂ) := by
      apply tendsto_norm_atTop_iff_cobounded.mp
      exact tendsto_atTop_mono (fun x => (le_abs_self x).trans
        (by simpa using abs_im_le_norm ((b:ℂ)+x*I))) tendsto_id
    obtain ⟨x,z,hz,e⟩ := (t.eventually (eventually_mem_set.mpr u)).exists
    exact hz (by simp [norm_exp,e])
  refine ⟨D,?_,?_⟩
  · intro a
    obtain ⟨M,m⟩ := (boundedExtension D).mpr a
    obtain ⟨z,hz,l⟩ := ((B M).and_eventually m).exists
    exact (Real.add_one_le_exp M).not_gt (by rw [← hz]; linarith)
  intro a
  obtain ⟨z,hz,l⟩ := ((B 0).and_eventually
    ((tendsto_norm_cobounded_atTop.comp a.2).eventually (eventually_gt_atTop 1))).exists
  exact l.ne (by simpa using hz.symm)
abbrev ExponentiatePole := @exercise_5_2_17

theorem exercise_5_2_17_simple (h : SimplePole f p) : Essential (fun z => exp (f z)) p :=
  exercise_5_2_17 h.1
abbrev ExponentiateSimplePole := @exercise_5_2_17_simple

theorem exercise_5_1_6_b :
    let F := fun z : ℂ => exp (-1/z^2)
    Holomorphic F {0}ᶜ ∧ ∀ c, ¬ContinuousAt (Function.update F 0 c) 0 := by
  intro F
  have a : ZeroOfOrder (fun z : ℂ => z^2) 0 2 := by
    simpa using (show ZeroOfOrder (fun z : ℂ => (z-0)^2) 0 2 from
      ⟨by norm_num,(analyticAt_id.sub analyticAt_const).pow _,analyticOrderAt_centeredMonomial⟩)
  have P := (p126_l37 a).1
  have D : Holomorphic (fun z : ℂ => -1/z^2) {0}ᶜ :=
    fun _ hz => (differentiableAt_const _).div (differentiableAt_fun_id.pow _) (pow_ne_zero _ hz)
  have H : Pole (fun z : ℂ => -1/z^2) 0 := by
    refine ⟨by filter_upwards [self_mem_nhdsWithin] with z hz; exact D z hz,?_⟩
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa [Function.comp_def,norm_div,one_div] using tendsto_norm_cobounded_atTop.comp P.2
  have E := exercise_5_2_17 H
  exact ⟨fun z hz => (D z hz).cexp,fun c h => E.2.1
    ⟨_,fillLimit E.1 (continuousAt_update_same.mp h),fillEq F 0 c⟩⟩
abbrev ComplexFlatFormulaFails := exercise_5_1_6_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
