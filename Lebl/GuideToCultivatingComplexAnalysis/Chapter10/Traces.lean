import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Reflection

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Complex Filter Set Metric Chapter01 Chapter02 Chapter05
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {f g : ℂ → ℂ} {a b r : ℝ}

def Quadrant : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}

theorem exercise_10_1_2 (c : ContinuousOn f Quadrant)
    (d : Holomorphic f {z | 0 < z.re ∧ 0 < z.im})
    (r : ∀ z ∈ Quadrant, z.im = 0 → (f z).im = 0)
    (i : ∀ z ∈ Quadrant, z.re = 0 → (f z).re = 0) :
    ∃ F, Differentiable ℂ F ∧ EqOn F f Quadrant := by
  have k : ContinuousOn (Mirror f) {z | 0 ≤ z.re} := by
    apply ContinuousOn.if
    · rintro z ⟨hz,h⟩
      have e : z.im = 0 := (frontier_le_subset_eq continuous_const continuous_im h).symm
      simp [conj_eq_iff_im.mpr e,conj_eq_iff_im.mpr (r z ⟨hz,e.ge⟩ e)]
    · simpa [(isClosed_le continuous_const continuous_im).closure_eq,Quadrant,Set.setOf_and] using c
    apply continuous_conj.comp_continuousOn
    apply c.comp continuous_conj.continuousOn
    rintro z ⟨hz,h⟩
    have e : z.im ≤ 0 := closure_lt_subset_le continuous_im continuous_const
      (by simpa only [not_le] using h)
    exact ⟨hz,by simpa⟩
  have D := (theorem_10_1_1 (U := {z | 0 < z.re}) (isOpen_lt continuous_const continuous_re)
    (fun _ h => h) (c.mono (fun _ h => ⟨le_of_lt h.1,h.2⟩)) d
    (fun z hz h => r z ⟨le_of_lt hz,h.ge⟩ h)).1
  let G := fun w => -I * Mirror f (-I*w)
  have H := theorem_10_1_1 (U := univ) (f := G) isOpen_univ (mapsTo_univ _ _)
    (continuousOn_const.mul (k.comp (by fun_prop) (fun z hz => by
      change 0 ≤ (-I*z).re; simpa using hz.2)))
    (fun z hz => (differentiableAt_const _).mul ((D _ (by
      change 0 < (-I*z).re; simpa using hz.2)).comp z (by fun_prop))) (by
      intro z _ e
      let w := -I*z
      have l : w.re = 0 := by simp [w,e]
      have h : (Mirror f w).re = 0 := by
        by_cases n : 0 ≤ w.im
        · simpa [Mirror,p220_l26,n] using i w ⟨l.ge,n⟩ l
        have t := i (conj w) ⟨l.ge,by simpa using (lt_of_not_ge n).le⟩ l
        simpa [Mirror,p220_l26,n] using t
      simpa [G,w] using h)
  refine ⟨fun z => I * Mirror G (I*z),
    fun z => (differentiableAt_const _).mul ((H.1 _ (mem_univ _)).comp z (by fun_prop)),?_⟩
  intro z hz
  dsimp only
  rw [H.2 (show I*z ∈ univ ∩ {w | 0 ≤ w.im} from ⟨trivial,by simpa using hz.1⟩)]
  simp [G,← mul_assoc,Mirror,p220_l26,hz.2]
abbrev ReflectQuadrantTwice := @exercise_10_1_2

lemma zeroTrace (o : IsOpen U) (k : IsPreconnected U)
    (c : ContinuousOn f (U ∩ {z | 0 ≤ z.im})) (d : Holomorphic f (U ∩ {z | 0 < z.im}))
    (r : ∀ z ∈ U, z.im = 0 → f z = 0) (l : ∃ z ∈ U, z.im < 0) :
    EqOn f 0 (U ∩ {z | 0 ≤ z.im}) := by
  let F := fun z : ℂ => if 0 ≤ z.im then f z else 0
  have e (z : ℂ) (h : z.im < 0) : F =ᶠ[𝓝 z] 0 := by
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact if_neg (not_le.mpr hw)
  have H : Holomorphic F U := by
    apply p221_l13 o
    · apply ContinuousOn.if
      · rintro z ⟨hz,h⟩
        exact r z hz (frontier_le_subset_eq continuous_const continuous_im h).symm
      · simpa [(isClosed_le continuous_const continuous_im).closure_eq] using c
      exact continuousOn_const
    intro z hz n
    rcases lt_or_gt_of_ne n with a|a
    · exact (differentiableAt_const _).congr_of_eventuallyEq (e z a)
    apply (d z ⟨hz,a⟩).congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds a)] with w hw
    exact if_pos (le_of_lt hw)
  obtain ⟨z,hz,h⟩ := l
  have T := (analytic o H).eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ (0 : ℂ → ℂ) U from fun _ _ => analyticAt_const) k hz (e z h)
  exact fun w hw => (show F w = f w from if_pos hw.2).symm.trans (T hw.1)

theorem exercise_10_1_3 (u : PlaneDomain U) (s : U ⊆ {z | 0 < z.im}) (v : 0 < r)
    (h : ball (a:ℂ) r ∩ frontier U = ball (a:ℂ) r ∩ {z | z.im = 0})
    (c : ContinuousOn f (U ∪ (ball (a:ℂ) r ∩ {z | z.im = 0})))
    (d : Holomorphic f U) (e : EqOn f 0 (ball (a:ℂ) r ∩ {z | z.im = 0})) :
    EqOn f 0 (U ∪ (ball (a:ℂ) r ∩ {z | z.im = 0})) := by
  let B := ball (a:ℂ) r
  have n : (a:ℂ) ∈ B ∩ frontier U := h.symm ▸ ⟨mem_ball_self v,by simp⟩
  obtain ⟨z,hz,j⟩ := mem_closure_iff_nhds.mp n.2.1 B (ball_mem_nhds _ v)
  have m : B ∩ {z | 0 < z.im} ⊆ U :=
    ((convex_ball _ _).inter (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0)).isPreconnected.subset_of_closure_inter_subset u.1 ⟨z,⟨hz,s j⟩,j⟩ (by
        rintro w ⟨t,b,l⟩
        by_contra y
        have t' : w ∈ B ∩ frontier U := ⟨b,t,fun t => y (interior_subset t)⟩
        rw [show B ∩ frontier U = _ from h] at t'
        exact (show 0 < w.im from l).ne' t'.2)
  have Z := zeroTrace (U := B) isOpen_ball (convex_ball _ _).isPreconnected
    (c.mono (fun w hw => (show 0 ≤ w.im from hw.2).eq_or_lt.elim
      (fun q => .inr ⟨hw.1,q.symm⟩) (fun q => .inl (m ⟨hw.1,q⟩))))
    (fun w hw => d w (m hw)) (fun w hw q => e ⟨hw,q⟩)
    ⟨conj z,by simpa [B,mem_ball] using (show dist (conj z) (conj (a:ℂ)) < r by rwa [dist_conj_conj]),
      by simpa using (show 0 < z.im from s j)⟩
  apply EqOn.union _ e
  exact (analytic u.1 d).eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    u.2.2 j (Z.eventuallyEq_of_mem (inter_mem (isOpen_ball.mem_nhds hz)
      (continuous_im.continuousAt.eventually (le_mem_nhds (show 0 < z.im from s j)))))
abbrev VanishingOnBoundaryDiameter := @exercise_10_1_3

def Arc (a b : ℝ) := (fun t : ℝ => exp (t*I)) '' Ioo a b

theorem exercise_10_1_4 (l : a < b)
    (c : ContinuousOn f (ball 0 1 ∪ Arc a b)) (k : ContinuousOn g (ball 0 1 ∪ Arc a b))
    (d : Holomorphic f (ball 0 1)) (j : Holomorphic g (ball 0 1))
    (e : EqOn f g (Arc a b)) : EqOn f g (ball 0 1) := by
  let V := {z : ℂ | a < z.re ∧ z.re < b}
  let P := fun z : ℂ => exp (z*I)
  have o : IsOpen V := isOpen_Ioo.preimage continuous_re
  have cv : Convex ℝ V := (convex_halfSpace_gt reCLM.toLinearMap.isLinear a).inter
    (convex_halfSpace_lt reCLM.toLinearMap.isLinear b)
  have t (z : ℂ) (hz : z ∈ V) (r : z.im = 0) : P z ∈ Arc a b :=
    ⟨z.re,hz,by simp [P,show (z.re:ℂ) = z by apply Complex.ext <;> simp [r]]⟩
  have m (z : ℂ) (h : 0 < z.im) : P z ∈ ball (0:ℂ) 1 := by
    simpa [mem_ball,P,norm_exp] using h
  obtain ⟨x,hx⟩ := exists_between l
  have H := zeroTrace (f := (f-g) ∘ P) o cv.isPreconnected
    ((c.sub k).comp (by unfold P; fun_prop) (fun z hz => (show 0 ≤ z.im from hz.2).eq_or_lt.elim
      (fun r => .inr (t z hz.1 r.symm)) (fun r => .inl (m z r))))
    (fun z hz => ((d _ (m z hz.2)).sub (j _ (m z hz.2))).comp z (by unfold P; fun_prop))
    (fun z hz r => sub_eq_zero.mpr (e (t z hz r)))
    ⟨x-I,by simpa [V] using hx,by simp⟩
  let z : ℂ := x+I
  have z₀ : z ∈ V := by simpa [z,V] using hx
  have z₁ : 0 < z.im := by simp [z]
  have A : AnalyticAt ℂ P z := by unfold P; fun_prop
  have dh : HasDerivAt P (exp (z*I)*I) z := by
    simpa [P] using ((hasDerivAt_id' z).mul_const I).cexp
  have n : ¬∀ᶠ y in 𝓝 z, P y = P z := fun h => by
    have eq : P =ᶠ[𝓝 z] fun _ => P z := h
    have := dh.deriv.symm.trans eq.deriv_eq
    simp [exp_ne_zero,I_ne_zero] at this
  apply (analytic isOpen_ball d).eqOn_of_preconnected_of_eventuallyEq
    (analytic isOpen_ball j) (convex_ball _ _).isPreconnected (m z z₁)
  filter_upwards [imageNhd A n (inter_mem (o.mem_nhds z₀)
    (continuous_im.continuousAt.eventually (lt_mem_nhds z₁)))] with w hw
  obtain ⟨y,⟨hy,u⟩,rfl⟩ := hw
  exact sub_eq_zero.mp (H ⟨hy,(show 0 < y.im from u).le⟩)
abbrev UnitArcDeterminesDiscFunction := @exercise_10_1_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
