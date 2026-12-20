import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Lifting
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.OmittedValues
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Collars

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter06
open scoped Topology
variable {U V W K : Set ℂ} {f g : ℂ → ℂ}

lemma Cover.before (c : Cover f U V) (b : Biholomorphism g W U) (w : IsOpen W) :
    Cover (f ∘ g) W V := by
  obtain ⟨q,a,j⟩ := inverseBio b
  refine ⟨w,c.2.1,fun x hx => (c.hol _ (b.1.mapsTo hx)).comp x (b.2.1 x hx),
    c.maps.comp b.1.mapsTo,c.onto.comp b.1.surjOn,fun y hy => ?_⟩
  obtain ⟨B,o,m,k,s⟩ := c.split y hy
  refine ⟨B,o,m,k,fun x hx e => ?_⟩
  obtain ⟨h,d,l⟩ := s _ (b.1.mapsTo hx) e
  refine ⟨q ∘ h,⟨fun z hz => (a.2.1 _ (d.2.1 hz)).comp z (d.1 z hz),
    a.1.mapsTo.comp d.2.1,fun z hz => ?_⟩,by simp [l,j.1 hx]⟩
  simp only [Function.comp_apply,j.2 (d.2.1 hz),d.2.2 _ hz]

lemma Cover.after (c : Cover f U V) (b : Biholomorphism g V W) :
    Cover (g ∘ f) U W := by
  obtain ⟨q,a,j⟩ := inverseBio b
  have w : IsOpen W := b.1.image_eq ▸ injectiveOpen c.2.1 b.2.1 b.1.injOn
  refine ⟨c.1,w,fun x hx => (b.2.1 _ (c.maps hx)).comp x (c.hol x hx),
    b.1.mapsTo.comp c.maps,b.1.surjOn.comp c.onto,fun y hy => ?_⟩
  obtain ⟨B,o,m,k,s⟩ := c.split _ (a.1.mapsTo hy)
  have t := injectiveOpen o.1 (fun z hz => b.2.1 z (k hz)) (b.1.injOn.mono k)
  have i : MapsTo q (g '' B) B := by
    rintro _ ⟨z,hz,rfl⟩; rwa [j.1 (k hz)]
  refine ⟨g '' B,⟨t,o.2.image _ ((proposition_2_1_3 b.2.1).mono k)⟩,
    ⟨q y,m,j.2 hy⟩,image_subset_iff.mpr (fun _ hz => b.1.mapsTo (k hz)),fun x hx e => ?_⟩
  have p := i e
  simp only [Function.comp_apply,j.1 (c.maps hx)] at p
  obtain ⟨h,d,l⟩ := s _ hx p
  have u : g '' B ⊆ W := image_subset_iff.mpr (fun _ hz => b.1.mapsTo (k hz))
  exact ⟨h ∘ q,⟨fun z hz => (d.1 _ (i hz)).comp z (a.2.1 z (u hz)),
    d.2.1.comp i,fun z hz => by simp only [Function.comp_apply,d.2.2 _ (i hz),j.2 (u hz)]⟩,
    by simp [j.1 (c.maps hx),l]⟩

lemma Cover.restrict (c : Cover f U V) (w : IsOpen W) (s : W ⊆ V) :
    Cover f (U ∩ f ⁻¹' W) W := by
  refine ⟨(proposition_2_1_3 c.hol).isOpen_inter_preimage c.1 w,w,
    fun _ hz => c.hol _ hz.1,fun _ hz => hz.2,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := c.onto (s hz)
    exact ⟨x,⟨hx,hz⟩,rfl⟩
  intro y hy
  obtain ⟨B,b,m,_,j⟩ := c.split _ (s hy)
  obtain ⟨r,l,k⟩ := Metric.isOpen_iff.mp (b.1.inter w) y ⟨m,hy⟩
  refine ⟨_,ballDomain y l,mem_ball_self l,fun _ hz => (k hz).2,fun x hx e => ?_⟩
  obtain ⟨q,d,t⟩ := j _ hx.1 (k e).1
  exact ⟨q,⟨fun _ hz => d.1 _ (k hz).1,fun z hz => ⟨d.2.1 (k hz).1,by
    change f (q z) ∈ W; rw [d.2.2 _ (k hz).1]; exact (k hz).2⟩,
    fun _ hz => d.2.2 _ (k hz).1⟩,t⟩

def LeftHalf : Set ℂ := {z | z.re < 0}

theorem exercise_10_2_11 : Universal exp LeftHalf punctured := by
  have k := example_10_2_9.restrict (W := punctured)
    ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne) (fun _ h => h.2)
  have e : univ ∩ exp ⁻¹' punctured = LeftHalf := by
    ext z; simp [punctured,LeftHalf,norm_exp,exp_ne_zero]
  rw [e] at k
  exact ⟨exercise_4_3_1_a k.1 ⟨-1,by simp [LeftHalf],
    (convex_halfSpace_lt reCLM.toLinearMap.isLinear 0).starConvex
      (show (-1:ℂ).re < 0 by simp)⟩,k⟩
abbrev PuncturedDiscUniversalExponential := exercise_10_2_11

theorem exercise_10_2_14 : Universal (jouk ∘ exp) LeftHalf Chapter02.cut :=
  ⟨exercise_10_2_11.1,exercise_10_2_11.2.after exercise_2_2_17.2⟩
abbrev SlitSegmentUniversalCover := exercise_10_2_14

lemma simpleDisc : Simply disc := by rw [unitDisc]; exact p099_l31.2.1

theorem exercise_10_2_15 (k : IsCompact K) (c : IsConnected K) (n : K.Nontrivial)
    (h : IsConnected Kᶜ) : ∃ g, Universal g disc Kᶜ := by
  obtain ⟨f,a⟩ := exercise_6_3_12 k c h n
  obtain ⟨g,b,_⟩ := inverseBio a
  have e : (closedBall (0:ℂ) 1)ᶜ = outer := by ext; simp [outer,mem_closedBall]
  rw [e] at b
  have i : Biholomorphism (fun z : ℂ => z⁻¹) punctured outer := by
    have d : Holomorphic (fun z : ℂ => z⁻¹) punctured := fun z hz => differentiableAt_id.inv hz.2
    have E : (fun z : ℂ => z⁻¹) '' punctured = outer := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact show 1 < ‖w⁻¹‖ by rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr hw.2)]; exact hw.1
      intro hz
      have t : 1 < ‖z‖ := hz
      exact ⟨z⁻¹,⟨by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ t,
        inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans t))⟩,inv_inv _⟩
    exact E ▸ (theorem_5_6_3 exercise_10_2_11.2.2.1 d (fun _ _ _ _ e => inv_injective e)).2.2
  have t : LeftHalf ≠ univ := fun l => (lt_irrefl (0:ℝ))
    (show (0:ℂ).re < 0 from show (0:ℂ) ∈ LeftHalf by rw [l]; trivial)
  obtain ⟨φ,⟨B,_⟩,_⟩ := theorem_6_3_1 exercise_10_2_11.1 t (show -1 ∈ LeftHalf by simp [LeftHalf])
  obtain ⟨q,Q,_⟩ := inverseBio B
  exact ⟨_,simpleDisc,((exercise_10_2_11.2.before Q discOpen).after i).after b⟩
abbrev UniversalDiscOverContinuumComplement := @exercise_10_2_15

theorem p230_l15 : Universal exp univ {0}ᶜ ∧
    Biholomorphism (fun z : ℂ => 2*z) univ univ ∧
    Universal (fun z : ℂ => exp (2*z)) univ {0}ᶜ ∧ ∀ z : ℂ, exp z ^ 2 = exp (2*z) := by
  have b : Biholomorphism (fun z : ℂ => 2*z) univ univ :=
    ⟨⟨mapsTo_univ _ _,fun _ _ _ _ e => mul_left_cancel₀ two_ne_zero e,
      fun y _ => ⟨y/2,trivial,by ring⟩⟩,fun _ _ => by fun_prop,fun z => z/2,
      ⟨fun _ _ => by ring,fun _ _ => by ring⟩,fun _ _ => by fun_prop⟩
  exact ⟨⟨p099_l31.1,example_10_2_9⟩,b,⟨p099_l31.1,example_10_2_9.before b isOpen_univ⟩,
    fun z => by rw [sq,← exp_add,two_mul]⟩
abbrev ExponentialDoublingDiagram := p230_l15

abbrev p229_l35 := @p130_l08
abbrev PicardOmissionBound := @p229_l35

theorem p229_l37 (v : PlaneDomain V) :
    (∃ f, Universal f univ V) ↔ V = univ ∨ ∃ p : ℂ, V = {p}ᶜ := by
  constructor
  · rintro ⟨f,_,h⟩
    have a : ¬∃ z, ∀ x, f x = z := by
      rintro ⟨z,t⟩
      obtain ⟨T,l,i⟩ := h.loc (mem_univ 0)
      obtain ⟨x,hx,n⟩ := (((eventually_mem_set.mpr l).filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)).and eventually_mem_nhdsWithin).exists
      exact n (i hx (mem_of_mem_nhds l) ((t _).trans (t _).symm))
    have s := p229_l35 (fun z => h.hol z trivial) a
    have e : range f = V := by simpa using
      (Subset.antisymm h.maps.image_subset h.onto : f '' univ = V)
    rw [e] at s
    by_cases n : V = univ
    · exact .inl n
    obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr n
    exact .inr ⟨p,by rw [← s.eq_singleton_of_mem hp,compl_compl]⟩
  rintro (rfl|⟨p,rfl⟩)
  · refine ⟨id,p099_l31.1,isOpen_univ,isOpen_univ,fun _ _ => differentiableAt_id,
      mapsTo_id _,fun y _ => ⟨y,trivial,rfl⟩,fun y _ => ?_⟩
    exact ⟨univ,p099_l31.1.1,trivial,Subset.rfl,fun x _ _ =>
      ⟨id,⟨fun _ _ => differentiableAt_id,mapsTo_id _,fun _ _ => rfl⟩,rfl⟩⟩
  have b : Biholomorphism (fun z => z+p) {0}ᶜ {p}ᶜ := by
    have j : (fun z => z+p) '' ({0}ᶜ : Set ℂ) = {p}ᶜ := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩; simpa using hx
      intro hz
      exact ⟨z-p,sub_ne_zero.mpr hz,sub_add_cancel _ _⟩
    exact j ▸ (theorem_5_6_3 isOpen_compl_singleton
      (fun z _ => differentiableAt_id.add_const p) (fun _ _ _ _ e => add_right_cancel e)).2.2
  exact ⟨_,p099_l31.1,example_10_2_9.after b⟩
abbrev ExactlyTwoPlaneCoverTypes := @p229_l37

theorem p229_l34_conditional (a : Universal f U V) :
    (∃ g, Universal g univ V) ∨ ∃ g, Universal g disc V := by
  by_cases t : U = univ
  · exact .inl ⟨f,t ▸ a⟩
  obtain ⟨p,hp⟩ := a.1.1.2.1
  obtain ⟨_,⟨b,_⟩,_⟩ := theorem_6_3_1 a.1 t hp
  obtain ⟨_,j,_⟩ := inverseBio b
  exact .inr ⟨_,simpleDisc,a.2.before j discOpen⟩
abbrev NormalizeExistingUniversalCover := @p229_l34_conditional

theorem p229_l38_conditional (v : PlaneDomain V) (a : Universal f U V)
    (p q : ℂ) (i : p ∉ V) (j : q ∉ V) (n : p ≠ q) : ∃ g, Universal g disc V := by
  rcases p229_l34_conditional a with h | h
  · rcases (p229_l37 v).mp h with e|⟨x,e⟩
    · exact (i (by rw [e]; trivial)).elim
    rw [e] at i j
    simp at i j
    exact (n (i.trans j.symm)).elim
  exact h
abbrev DiscWhenTwoValuesAreMissing := @p229_l38_conditional

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
