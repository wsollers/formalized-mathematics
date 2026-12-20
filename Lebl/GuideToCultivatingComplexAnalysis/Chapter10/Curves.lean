import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Reflection
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.SeriesAlgebra

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Complex Metric Chapter01 Chapter02 Chapter05
open scoped Topology ComplexConjugate
variable {U V W C D : Set ℂ} {f g φ ψ : ℂ → ℂ}

def p221_l39 (C : Set ℂ) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → ℂ), a < b ∧ AnalyticOnNhd ℝ γ (Ioo a b) ∧
    InjOn γ (Ioo a b) ∧ (∀ t ∈ Ioo a b, deriv γ t ≠ 0) ∧ γ '' Ioo a b = C
abbrev RegularAnalyticParametrization := p221_l39

theorem p221_l42 {γ : ℝ → ℂ} {t : ℝ} :
    AnalyticAt ℝ γ t ↔ ∃ F : ℂ → ℂ, AnalyticAt ℂ F t ∧ (F ∘ ofReal) =ᶠ[𝓝 t] γ := by
  constructor
  · rintro ⟨p,k⟩
    have e : ∀ᶠ y : ℝ in 𝓝 t, HasSum (Term p.coeff (t:ℂ) (y:ℂ)) (γ y) := by
      filter_upwards [k.eventually_hasSum_sub] with y hy
      unfold Term p041_l06
      simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,real_smul,
        ofReal_pow,ofReal_sub,Term,p041_l06,mul_comm] using! hy
    obtain ⟨y,a,b⟩ := ((e.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)).and
      eventually_mem_nhdsWithin).exists
    have r := radiusLower a.tendsto_sum_nat
    have j : 0 < Radius p.coeff :=
      lt_of_lt_of_le (by simp [sub_ne_zero,show y ≠ t from b]) r
    exact ⟨Chapter02.value p.coeff t,(formal (expValue _ le_rfl) j).analyticAt,
      e.mono fun _ h => h.tsum_eq⟩
  rintro ⟨F,a,k⟩
  exact (a.restrictScalars.comp (ofRealCLM.analyticAt t)).congr k
abbrev ComplexifyRealAnalyticGerm := @p221_l42

theorem p221_l43 {J : Set ℝ} {γ : ℝ → ℂ} (o : IsOpen J) :
    AnalyticOnNhd ℝ γ J ↔
      ∃ V F, IsOpen V ∧ ofReal ⁻¹' V = J ∧ Holomorphic F V ∧ EqOn (F ∘ ofReal) γ J := by
  classical
  constructor
  · intro h
    have pieces (t : J) : ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧
        AnalyticOnNhd ℂ F (ball (t.val:ℂ) r) ∧
        ∀ z ∈ ball (t.val:ℂ) r, z.re ∈ J ∧ F z.re = γ z.re := by
      obtain ⟨F,a,e⟩ := p221_l42.mp (h _ t.2)
      obtain ⟨r,b,s⟩ := Metric.mem_nhds_iff.mp (a.eventually_analyticAt.and
        (continuous_re.continuousAt.eventually
          (show ∀ᶠ x in 𝓝 (t.val:ℂ).re, x ∈ J ∧ F x = γ x from (o.eventually_mem t.2).and e)))
      exact ⟨r,F,b,fun _ hz => (s hz).1,fun _ hz => (s hz).2⟩
    choose r F a d k using pieces
    let B (t : J) := ball (t.val:ℂ) (r t)
    let V := ⋃ t, B t
    have agree (s t : J) (z : ℂ) (l : z ∈ B s) (m : z ∈ B t) : F s z = F t z := by
      have proj (i) (hz : z ∈ B i) : (z.re:ℂ) ∈ B i := by
        have u := abs_re_le_norm (z-(i.val:ℂ))
        rw [sub_re,ofReal_re] at u
        simpa [B,mem_ball,dist_eq_norm,← ofReal_sub] using
          u.trans_lt (show ‖z-(i.val:ℂ)‖ < r i from by simpa [B,mem_ball,dist_eq_norm] using hz)
      have w : (z.re:ℂ) ∈ B s ∩ B t := ⟨proj s l,proj t m⟩
      refine ((d s).mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
        ((d t).mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
          w ?_ ⟨l,m⟩
      intro neg
      have u : Tendsto ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.continuousWithinAt,?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact fun e => hx (ofReal_injective e)
      obtain ⟨x,hx,n⟩ := ((u.eventually
        (((isOpen_ball.inter isOpen_ball).eventually_mem w).filter_mono nhdsWithin_le_nhds)).and
        (u.eventually neg)).exists
      exact n ((k s _ hx.1).2.trans (k t _ hx.2).2.symm)
    have val (z) (hz : z ∈ V) : ∃ v, ∀ t, z ∈ B t → v = F t z := by
      obtain ⟨s,l⟩ := mem_iUnion.mp hz
      exact ⟨F s z,fun t m => agree s t z l m⟩
    choose! G H using val
    have matchOn (t : J) : EqOn G (F t) (B t) :=
      fun z hz => H z (mem_iUnion.mpr ⟨t,hz⟩) t hz
    refine ⟨V,G,isOpen_iUnion fun _ => isOpen_ball,?_,?_,?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨t,l⟩ := mem_iUnion.mp (show (x:ℂ) ∈ V from hx)
        exact (k t _ l).1
      exact fun hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (a _)⟩
    · intro z hz
      obtain ⟨t,l⟩ := mem_iUnion.mp hz
      exact (d t z l).differentiableAt.congr_of_eventuallyEq
        ((matchOn t).eventuallyEq_of_mem (isOpen_ball.mem_nhds l))
    intro x hx
    let t : J := ⟨x,hx⟩
    have l : (x:ℂ) ∈ B t := mem_ball_self (a t)
    exact (matchOn t l).trans (k t _ l).2
  rintro ⟨V,F,v,m,d,e⟩ x hx
  have y : (x:ℂ) ∈ V := show x ∈ ofReal ⁻¹' V by rwa [m]
  exact p221_l42.mpr ⟨F,analytic v d _ y,e.eventuallyEq_of_mem (o.mem_nhds hx)⟩
abbrev GlueComplexExtensionsAlongRealSet := @p221_l43

def Chart (V : Set ℂ) (φ : ℂ → ℂ) (C : Set ℂ) :=
  PlaneDomain V ∧ Holomorphic φ V ∧ InjOn φ V ∧
    (∃ a b : ℝ, a < b ∧ ofReal ⁻¹' V = Ioo a b) ∧ φ '' (V ∩ {z | z.im = 0}) = C

def definition_10_1_2 (C : Set ℂ) := ∃ V φ, Chart V φ C
abbrev AnalyticArc := definition_10_1_2

theorem p221_l45 (h : AnalyticArc C) : RegularAnalyticParametrization C := by
  obtain ⟨V,φ,u,d,i,⟨a,b,l,e⟩,rfl⟩ := h
  have m (t) (ht : t ∈ Ioo a b) : (t:ℂ) ∈ V := by
    change t ∈ ofReal ⁻¹' V; rwa [e]
  refine ⟨a,b,φ ∘ ofReal,l,fun t ht => p221_l42.mpr
    ⟨φ,analytic u.1 d _ (m t ht),.rfl⟩,fun x hx y hy j =>
      ofReal_injective (i (m x hx) (m y hy) j),?_,?_⟩
  · intro t ht
    rw [show deriv (φ ∘ ofReal) t = deriv φ (t:ℂ) from
      (d _ (m t ht)).hasDerivAt.comp_ofReal.deriv]
    exact (theorem_5_6_3 u.1 d i).2.1 _ (m t ht)
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,⟨m t ht,by simp⟩,rfl⟩
  rintro ⟨w,⟨hw,k⟩,rfl⟩
  have y : (w.re:ℂ) = w := by apply Complex.ext <;> simp [show w.im = 0 from k]
  exact ⟨w.re,by rw [← e,mem_preimage,y]; exact hw,congrArg φ y⟩
abbrev ChartGivesRegularParametrization := @p221_l45

def p222_l03 (V : Set ℂ) (φ : ℂ → ℂ) :=
  (φ '' (V ∩ {z | 0 < z.im}), φ '' (V ∩ {z | z.im < 0}))
abbrev ArcSides := p222_l03

theorem p222_l14 (a : Chart W ψ D) :
    IsOpen (ψ '' W) ∧ D ⊆ ψ '' W ∧
    ∃ q, Holomorphic q (ψ '' W) ∧ InvOn q ψ W (ψ '' W) ∧
      MapsTo q (ψ '' W) W ∧ InjOn q (ψ '' W) ∧ ∀ z ∈ D, (q z).im = 0 := by
  obtain ⟨o,_,b,_,q,i,j⟩ := theorem_5_6_3 a.1.1 a.2.1 a.2.2.1
  rw [← a.2.2.2.2]
  refine ⟨o,image_mono inter_subset_left,q,j,i,i.1.mapsTo b.surjOn,i.2.injOn,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [i.1 ht.1]; exact ht.2
abbrev StraightenTargetArc := @p222_l14

-- The excluded left endpoint returns to an interior point with a different tangent.
theorem p221_l44_counterexample :
    ∃ C, RegularAnalyticParametrization C ∧ ¬AnalyticArc C := by
  let P := fun z : ℂ => z*(z+1)*(1+z*I)
  let γ := P ∘ ofReal
  let J := Ioo (-1:ℝ) 1
  have A : AnalyticOnNhd ℝ γ J := fun t _ => p221_l42.mpr
    ⟨P,by unfold P; fun_prop,.rfl⟩
  have B : InjOn γ J := by
    intro x hx y hy e
    have a := congrArg re e
    have b := congrArg im e
    simp [γ,P] at a b
    by_cases n : x = 0
    · subst x
      have l : y+1 ≠ 0 := by linarith [hy.1]
      simpa [l,eq_comm] using a
    apply mul_left_cancel₀ (mul_ne_zero n (show x+1 ≠ 0 by linarith [hx.1]))
    linear_combination b - y*a
  have D (t : ℝ) : deriv γ t ≠ 0 := by
    have h := hasDerivAt_id' (t:ℂ)
    have k := ((h.mul (h.add_const 1)).mul ((h.mul_const I).const_add 1)).comp_ofReal
    intro e
    have a := congrArg re (k.deriv.symm.trans e)
    have b := congrArg im (k.deriv.symm.trans e)
    simp at a b
    have q : t = -1/2 := by linarith
    rw [q] at b
    norm_num at b
  refine ⟨γ '' J,⟨-1,1,γ,by norm_num,A,B,fun t _ => D t,rfl⟩,?_⟩
  rintro ⟨V,φ,H⟩
  obtain ⟨_,s,q,d,_,_,i,r⟩ := p222_l14 H
  let f := re ∘ q ∘ γ
  have E : γ (-1) = γ 0 := by simp [γ,P]
  have m : MapsTo γ (Icc (-1) 0) (γ '' J) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,E]; exact mem_image_of_mem _ (by norm_num [J])
    exact mem_image_of_mem _ ⟨e,ht.2.trans_lt zero_lt_one⟩
  have c : ContinuousOn f (Icc (-1) 0) := continuous_re.comp_continuousOn
    ((proposition_2_1_3 d).comp (by unfold γ P; fun_prop) (fun _ ht => s (m ht)))
  have u : InjOn f J := by
    intro x hx y hy e
    have l := mem_image_of_mem γ hx
    have k := mem_image_of_mem γ hy
    exact B hx hy (i (s l) (s k) (Complex.ext e ((r _ l).trans (r _ k).symm)))
  let b : ℝ := -1/2
  have n : f b ≠ f 0 := fun h => (show b ≠ 0 by norm_num [b])
    (u (by norm_num [J,b]) (by norm_num [J]) h)
  have v : f (-1) = f 0 := congrArg (re ∘ q) E
  let y := (f b + f 0)/2
  have l : -1 < b := by norm_num [b]
  have k : b < 0 := by norm_num [b]
  have mid (u v : ℝ) (e : u ≤ v) : (u+v)/2 ∈ Icc u v := by constructor <;> linarith
  have end₁ (u v : ℝ) (e : v = (u+v)/2) : u = v := by linarith
  have end₂ (u v : ℝ) (e : u = (u+v)/2) : u = v := by linarith
  have w : y ∈ Set.uIcc (f b) (f 0) := by
    rcases le_total (f b) (f 0) with a|a
    · rw [uIcc_of_le a]; exact mid _ _ a
    rw [uIcc_of_ge a]; unfold y; rw [add_comm]; exact mid _ _ a
  obtain ⟨x,hx,p⟩ := intermediate_value_uIcc (a := -1) (b := b)
    (show ContinuousOn f (Set.uIcc (-1) b) by
      rw [uIcc_of_le l.le]; exact c.mono (Icc_subset_Icc_right k.le))
    (show y ∈ Set.uIcc (f (-1)) (f b) by rwa [v,uIcc_comm])
  obtain ⟨z,hz,q⟩ := intermediate_value_uIcc (a := b) (b := 0)
    (show ContinuousOn f (Set.uIcc b 0) by
      rw [uIcc_of_le k.le]; exact c.mono (Icc_subset_Icc_left l.le)) w
  rw [uIcc_of_le l.le] at hx
  rw [uIcc_of_le k.le] at hz
  have j : -1 < x := hx.1.lt_of_ne (by
    intro e; rw [← e,v] at p; exact n (end₁ _ _ p))
  have eq := u ⟨j,hx.2.trans_lt (k.trans zero_lt_one)⟩
    ⟨l.trans_le hz.1,hz.2.trans_lt zero_lt_one⟩ (p.trans q.symm)
  rw [le_antisymm hx.2 (eq.symm ▸ hz.1)] at p
  exact n (end₂ _ _ p)
abbrev ReturningEndObstructsChart := p221_l44_counterexample

theorem corollary_10_1_3 (o : IsOpen U) (a : Chart V φ C) (b : C ⊆ frontier U)
    (i : (ArcSides V φ).1 ⊆ U) (j : Disjoint (ArcSides V φ).2 U)
    (c : ContinuousOn f (U ∪ C)) (d : Holomorphic f U)
    (r : AnalyticArc D) (m : MapsTo f C D) :
    ∃ N F, IsOpen N ∧ C ⊆ N ∧ Holomorphic F (U ∪ N) ∧ EqOn F f (U ∪ C) := by
  classical
  obtain ⟨W,ψ,h⟩ := r
  obtain ⟨l,k,q,A,B,M,_,R⟩ := p222_l14 h
  obtain ⟨v,_,_,_,P,L,H⟩ := theorem_5_6_3 a.1.1 a.2.1 a.2.2.1
  have trace (z : ℂ) (hz : z ∈ V) (e : z.im = 0) : φ z ∈ C :=
    a.2.2.2.2 ▸ mem_image_of_mem φ (show z ∈ V ∩ {z | z.im = 0} from ⟨hz,e⟩)
  have cv : ContinuousOn (f ∘ φ) (V ∩ {z | 0 ≤ z.im}) := by
    apply c.comp (fun z hz => (a.2.1 _ hz.1).continuousAt.continuousWithinAt)
    rintro z ⟨hz,hz'⟩
    rcases (show 0 ≤ z.im from hz').eq_or_lt with e|e
    · exact .inr (trace z hz e.symm)
    exact .inl (i ⟨z,⟨hz,e⟩,rfl⟩)
  let T := interior {z : ℂ | z ∈ V ∩ {w | 0 ≤ w.im} → f (φ z) ∈ ψ '' W}
  have t : IsOpen T := isOpen_interior
  let S := (V ∩ T) ∩ conj ⁻¹' (V ∩ T)
  have so : IsOpen S := (a.1.1.inter t).inter ((a.1.1.inter t).preimage continuous_conj)
  have ok (z) (sz : z ∈ S) (e : 0 ≤ z.im) : f (φ z) ∈ ψ '' W := by
    exact (interior_subset sz.1.2) ⟨sz.1.1,e⟩
  let G := Mirror (q ∘ f ∘ φ)
  have E : Holomorphic G S := (theorem_10_1_1 so
    (fun z hz => ⟨hz.2,by simpa using hz.1⟩)
    ((show ContinuousOn q (ψ '' W) from
        fun z hz => (A z hz).continuousAt.continuousWithinAt).comp
      (cv.mono (fun z hz => ⟨hz.1.1.1,hz.2⟩)) (fun z hz => ok z hz.1 hz.2))
    (fun z hz => (A _ (ok z hz.1 (le_of_lt hz.2))).comp z
      ((d _ (i ⟨z,⟨hz.1.1.1,hz.2⟩,rfl⟩)).comp z (a.2.1 _ hz.1.1.1)))
    (fun z hz u => R _ (m (trace z hz.1.1 u)))).1
  let Y := S ∩ G ⁻¹' W
  have yo : IsOpen Y := (show ContinuousOn G S from
    fun z hz => (E _ hz).continuousAt.continuousWithinAt).isOpen_inter_preimage so h.1.1
  have ys : Y ⊆ V := fun _ hz => hz.1.1.1
  have N := injectiveOpen yo (fun z hz => a.2.1 z (ys hz)) (a.2.2.1.mono ys)
  have cn : C ⊆ φ '' Y := by
    rw [← a.2.2.2.2]
    apply image_mono
    rintro z ⟨hz,e⟩
    have w : f (φ z) ∈ ψ '' W := k (m (trace z hz e))
    have y : z ∈ V ∩ {z | 0 ≤ z.im} := ⟨hz,le_of_eq (Eq.symm e)⟩
    have a' : z ∈ V ∩ T := ⟨hz,mem_interior_iff_mem_nhds.mpr
      (eventually_nhdsWithin_iff.mp ((cv z y).eventually (l.eventually_mem w)))⟩
    exact ⟨⟨a',by simpa [conj_eq_iff_im.mpr e] using a'⟩,by
      change G z ∈ W
      simpa [G,Mirror,p220_l26,show z.im = 0 from e] using M w⟩
  let J := ψ ∘ G ∘ P
  have same : EqOn J f ((U ∪ C) ∩ φ '' Y) := by
    rintro _ ⟨hx,z,hz,rfl⟩
    have e : 0 ≤ z.im := by
      by_contra! n
      rcases hx with u|u
      · exact Set.disjoint_left.mp j ⟨z,⟨ys hz,n⟩,rfl⟩ u
      rw [← a.2.2.2.2] at u
      obtain ⟨w,hw,lw⟩ := u
      exact n.ne (by rw [← a.2.2.1 hw.1 (ys hz) lw]; exact hw.2)
    simp only [J,Function.comp_apply,L.1 (ys hz),G,Mirror,p220_l26,if_pos e]
    exact B.2 (ok z hz.1 e)
  let F := fun x => if x ∈ φ '' Y then J x else f x
  have agree : EqOn F f (U ∪ C) := fun z hz => by
    by_cases y : z ∈ φ '' Y
    · exact (if_pos y).trans (same ⟨hz,y⟩)
    exact if_neg y
  refine ⟨φ '' Y,F,N,cn,?_,agree⟩
  rintro x (hx|⟨z,hz,rfl⟩)
  · exact (d x hx).congr_of_eventuallyEq
      (agree.eventuallyEq_of_mem (mem_of_superset (o.mem_nhds hx) subset_union_left))
  have D' : DifferentiableAt ℂ J (φ z) := by
    have y : P (φ z) ∈ Y := by rwa [L.1 (ys hz)]
    exact (h.2.1 _ y.2).comp (φ z) ((E _ y.1).comp _ (H _ (mem_image_of_mem _ (ys hz))))
  apply D'.congr_of_eventuallyEq
  filter_upwards [N.eventually_mem (mem_image_of_mem _ hz)] with w hw
  exact if_pos hw
abbrev ReflectAcrossAnalyticArcs := @corollary_10_1_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
