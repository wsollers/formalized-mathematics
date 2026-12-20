import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.OpenMapping
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Dixon
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {U V : Set ℂ} {f g : ℂ → ℂ} {p w : ℂ} {r : ℝ}

theorem exercise_5_6_1_hint (a : AnalyticAt ℂ f p) (h : deriv f p ≠ 0) :
    SimpleZero (fun z => f z-f p) p := by
  have v : AnalyticAt ℂ (fun z => f z-f p) p := a.sub analyticAt_const
  exact ⟨one_pos,v,by simpa using v.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self _) (by simpa only [deriv_sub_const] using h)⟩
abbrev RegularPointSimpleFiber := @exercise_5_6_1_hint

theorem p146_l23 :
    let f := fun x : ℝ => x^3
    Function.Injective f ∧ deriv f 0 = 0 ∧
      ∀ g : ℝ → ℝ, Function.LeftInverse g f → ¬DifferentiableAt ℝ g 0 := by
  intro F
  have H : HasDerivAt F 0 0 := by simpa [F,Pi.pow_def] using (hasDerivAt_id' (0:ℝ)).pow 3
  refine ⟨(show Odd 3 by decide).pow_injective,H.deriv,fun G j h => ?_⟩
  have e : G ∘ F = id := funext j
  have t : DifferentiableAt ℝ G (F 0) := by simpa [F] using h
  have k := (t.hasDerivAt.comp 0 H).deriv
  simp [e] at k
abbrev RealCubeInverseObstruction := p146_l23

theorem exercise_5_6_1_a (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U)
    (n : deriv f p ≠ 0) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ InjOn f V ∧ ∀ z ∈ V, deriv f z ≠ 0 := by
  have h := (exercise_4_2_1 o d).1.continuousAt
    (prod_mem_nhds (o.mem_nhds hp) (o.mem_nhds hp))
  have t : ∀ᶠ x : ℂ × ℂ in 𝓝 (p,p), dslope f x.1 x.2 ≠ 0 :=
    h.eventually (isOpen_ne.mem_nhds (by simpa [dslope_same] using n))
  obtain ⟨S,T,a,hS,b,hT,m⟩ := mem_nhds_prod_iff'.mp t
  refine ⟨U ∩ (S ∩ T),inter_subset_left,o.inter (a.inter b),⟨hp,hS,hT⟩,?_,?_⟩
  · intro x hx y hy e
    by_contra j
    have H : dslope f x y ≠ 0 := m (show (x,y) ∈ S ×ˢ T from ⟨hx.2.1,hy.2.2⟩)
    simp [dslope_of_ne f (Ne.symm j),slope_def_field,e] at H
  intro z hz
  have H : dslope f z z ≠ 0 := m (show (z,z) ∈ S ×ˢ T from hz.2)
  simpa [dslope_same] using H
abbrev LocalInjectivityBySecants := @exercise_5_6_1_a

theorem exercise_5_6_1_b (o : IsOpen V) (d : Holomorphic f V) (i : InjOn f V) :
    IsOpen (f '' V) ∧ ∃ g, InvOn g f V (f '' V) ∧ ContinuousOn g (f '' V) :=
  ⟨injectiveOpen o d i,_,i.bijOn_image.invOn_invFunOn,
    exercise_5_5_1 o d i.bijOn_image i.bijOn_image.invOn_invFunOn⟩
abbrev OpenLocalInverse := @exercise_5_6_1_b

theorem exercise_5_6_1_c (o : IsOpen V) (d : Holomorphic f V) (i : InjOn f V)
    (j : InvOn g f V (f '' V)) (n : ∀ z ∈ V, deriv f z ≠ 0) (hw : w ∈ f '' V) :
    HasDerivAt g (1 / deriv f (g w)) w := by
  have a : g w ∈ V := by obtain ⟨x,hx,rfl⟩ := hw; rwa [j.1 hx]
  have u := (injectiveOpen o d i).mem_nhds hw
  have l := (exercise_5_5_1 o d i.bijOn_image j).continuousAt u
  have C := (exercise_4_2_1 o d).1.continuousAt (prod_mem_nhds (o.mem_nhds a) (o.mem_nhds a))
  have L : Tendsto (fun z => dslope f (g w) (g z)) (𝓝 w) (𝓝 (deriv f (g w))) := by
    simpa [Function.comp_def,dslope_same] using
      C.tendsto.comp (tendsto_const_nhds.prodMk_nhds l.tendsto)
  rw [one_div,hasDerivAt_iff_tendsto_slope]
  apply ((L.inv₀ (n _ a)).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nhdsWithin_le_nhds u,self_mem_nhdsWithin] with z hz h
  have k : g z ≠ g w := fun t => h ((j.2 hz).symm.trans ((congrArg f t).trans (j.2 hw)))
  rw [dslope_of_ne f k,slope_def_field,slope_def_field,j.2 hz,j.2 hw,inv_div]
abbrev ReciprocalDifferenceQuotient := @exercise_5_6_1_c

theorem exercise_5_6_1 (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U)
    (n : deriv f p ≠ 0) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ IsOpen (f '' V) ∧ BijOn f V (f '' V) ∧
      ∃ g, InvOn g f V (f '' V) ∧ ∀ w ∈ f '' V, HasDerivAt g (1 / deriv f (g w)) w := by
  obtain ⟨V,s,t,h,i,a⟩ := exercise_5_6_1_a o d hp n
  have D : Holomorphic f V := fun z hz => d z (s hz)
  obtain ⟨b,g,j,_⟩ := exercise_5_6_1_b t D i
  exact ⟨V,s,t,h,b,i.bijOn_image,g,j,fun _ => exercise_5_6_1_c t D i j a⟩
abbrev ComplexInverseWithoutRealIFT := @exercise_5_6_1

lemma collisions {k : ℕ} (h : 1 < k) (H : V ∈ 𝓝 (0:ℂ)) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x^k = y^k := by
  let ζ := exp (2*Real.pi*I/k)
  have A : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have t : Tendsto (fun x => ζ*x) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id' : Continuous (fun x : ℂ => ζ*x)).tendsto 0
  obtain ⟨x,⟨hx,y⟩,j⟩ := ((((eventually_mem_set.mpr H).and (t.eventually
    (eventually_mem_set.mpr H))).filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  refine ⟨x,hx,ζ*x,y,fun e => A.ne_one h (mul_right_cancel₀ (show x ≠ 0 from j)
    (e.symm.trans (one_mul x).symm)),?_⟩
  rw [mul_pow,A.pow_eq_one,one_mul]

theorem lemma_5_6_1 (o : IsOpen U) (d : Holomorphic f U) (i : InjOn f U)
    (p : ℂ) (hp : p ∈ U) : deriv f p ≠ 0 := by
  let F := fun z => f z-f p
  have D : Holomorphic F U := fun z hz => (d z hz).sub_const _
  obtain ⟨k,v⟩ := isolatedOrder (analytic o D _ hp) (sub_self _) (by
    filter_upwards [nhdsWithin_le_nhds (o.mem_nhds hp),self_mem_nhdsWithin] with z hz h
    exact sub_ne_zero.mpr fun e => h (i hz hp e))
  suffices k = 1 by
    subst k
    simpa [F,deriv_sub_const] using simpleDeriv v
  have pos := v.1
  by_contra h
  obtain ⟨V,s,t,hp',g,a,b,c,e⟩ := theorem_5_1_3 o hp D v
  obtain ⟨W,u,ow,pw,j,_⟩ := exercise_5_6_1_a t a hp' c
  have H := (injectiveOpen ow (fun z hz => a z (u hz)) j).mem_nhds (mem_image_of_mem _ pw)
  rw [b] at H
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,m,l⟩ := collisions (k := k) (by omega) H
  have E : f x-f p = f y-f p := (e x (u hx)).trans (l.trans (e y (u hy)).symm)
  exact m (congrArg g (i (s (u hx)) (s (u hy)) (by linear_combination E)))
abbrev UnivalentDerivative := @lemma_5_6_1

theorem lemma_5_6_2 (o : IsOpen U) (d : Holomorphic f U) (i : InjOn f U)
    (s : closedBall p r ⊆ U) (j : LeftInvOn g f U) (hw : w ∈ f '' ball p r) :
    g w = τ⁻¹ * circleIntegral (fun z => deriv f z*z/(f z-w)) p r := by
  obtain ⟨x,hx,rfl⟩ := hw
  have h := lt_of_le_of_lt dist_nonneg (mem_ball.mp hx)
  have b := s (ball_subset_closedBall hx)
  have D : Holomorphic (fun z => f z-f x) U := fun z hz => (d z hz).sub_const _
  have v := exercise_5_6_1_hint (analytic o d x b) (lemma_5_6_1 o d i x b)
  obtain ⟨A,n,t⟩ := circleData h s
  have E := p138_l18 o A n D (by
    rw [roundTrace]
    intro z hz e
    have k := i (s (sphere_subset_closedBall hz)) b (sub_eq_zero.mp e)
    exact (mem_ball.mp hx).ne (k ▸ mem_sphere.mp hz)) (by rwa [t]) v (by
      rw [t]; exact fun z hz e => i (s (ball_subset_closedBall hz)) b (sub_eq_zero.mp e))
  rw [roundAlong] at E
  rw [j b]
  simpa only [deriv_sub_const,mul_div_assoc,mul_comm] using E.symm
abbrev InverseContourFormula := @lemma_5_6_2

theorem theorem_5_6_3 (o : IsOpen U) (d : Holomorphic f U) (i : InjOn f U) :
    IsOpen (f '' U) ∧ (∀ z ∈ U, deriv f z ≠ 0) ∧ Biholomorphism f U (f '' U) := by
  have n := lemma_5_6_1 o d i
  obtain ⟨b,g,j,_⟩ := exercise_5_6_1_b o d i
  exact ⟨b,n,i.bijOn_image,d,g,j,fun w hw => (exercise_5_6_1_c o d i j n hw).differentiableAt⟩
abbrev HolomorphicInverse := @theorem_5_6_3

theorem exercise_5_6_2 (o : IsOpen U) (d : Holomorphic f U) (s : closedBall (0:ℂ) 1 ⊆ U)
    (m : ∀ z ∈ ball (0:ℂ) 1, ∀ x ∈ sphere (0:ℂ) 1, f x ≠ f z)
    (h : ∀ z ∈ ball (0:ℂ) 1, circleIntegral (fun x => deriv f x/(f x-f z)) 0 1 = τ) :
    Biholomorphism f (ball 0 1) (f '' ball 0 1) := by
  refine (theorem_5_6_3 isOpen_ball (fun z hz => d z (s (ball_subset_closedBall hz))) ?_).2.2
  intro x hx y hy e
  have D : Holomorphic (fun z => f z-f x) U := fun z hz => (d z hz).sub_const _
  have b (z) (hz : z ∈ sphere (0:ℂ) 1) : f z-f x ≠ 0 := sub_ne_zero.mpr (m x hx z hz)
  obtain ⟨a,n,t⟩ := circleData one_pos s
  have E := p137_l06 o a n (withoutPoles o D) (goodTrace o D (by rwa [roundTrace]))
  rw [roundAlong,t] at E
  have l : count (fun z => f z-f x) (ball 0 1) = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [← E,Int.cast_one]
    unfold ld
    simp only [deriv_sub_const]
    rw [h x hx,inv_mul_cancel₀ tau_ne]
  exact (countOne o one_pos s D b l).unique ⟨hx,sub_self _⟩ ⟨hy,sub_eq_zero.mpr e.symm⟩
abbrev IntegralCriterionForUnivalence := @exercise_5_6_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
