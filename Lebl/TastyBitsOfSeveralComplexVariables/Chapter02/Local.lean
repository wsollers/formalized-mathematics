import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Comparison

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Complex InnerProductSpace Metric Set Filter
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {f : ℂ → EReal} {g : ℂ → ℝ}

lemma usc_translate (hf : UpperSemicontinuousOn f U) (hg : ContinuousOn g U) :
    UpperSemicontinuousOn (fun z => f z + (g z : EReal)) U :=
  hf.add' (continuous_coe_real_ereal.comp_continuousOn hg).upperSemicontinuousOn
    fun z _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

lemma translate (hf : p078_l30 U f) (hg : HarmonicOnNhd g U) :
    p078_l30 U (fun z => f z + (g z : EReal)) := by
  refine ⟨fun z hz => ?_,usc_translate hf.2.1 hg.continuousOn,?_⟩
  · have h := EReal.add_lt_add_right_coe (hf.1 z hz).lt_top (g z)
    exact (h.trans_le le_top).ne
  intro a r hr s h hc hh e x hx
  have t (z : ℂ) : f z + g z ≤ h z ↔ f z ≤ ↑(h z - g z) := by
    rw [EReal.coe_sub,EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
  exact (t x).mpr (hf.2.2 _ _ hr s (h-g) (hc.sub (hg.continuousOn.mono s))
    (hh.sub (hg.mono (ball_subset_closedBall.trans s))) (fun y hy => (t y).mp (e y hy)) x hx)

theorem exercise_2_4_10 (hg : HarmonicOnNhd g U) :
    p078_l30 U f ↔ p078_l30 U (fun z => f z - (g z : EReal)) := by
  constructor
  · intro h
    simpa only [Pi.neg_apply,EReal.coe_neg,sub_eq_add_neg] using translate h hg.neg
  · intro h
    simpa only [EReal.sub_add_cancel] using translate h hg
abbrev HarmonicTranslation := @exercise_2_4_10

-- A quadratic perturbation at an interior maximum would give an affine
-- harmonic majorant on a small circle which misses its centre.
private lemma no_interior_max {x : ℂ} {t : ℝ} (ht : 0 < t) (hx : x ∈ U)
    (o : IsOpen U) (hf : p078_l30 U f) (fin : f x ≠ ⊥)
    (m : ∀ y ∈ U, f y + ↑(t * ‖y‖^2) ≤ f x + ↑(t * ‖x‖^2)) : False := by
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
  let b := (f x).toReal
  have eb : (b : EReal) = f x := EReal.coe_toReal (hf.1 x hx) fin
  let h (y : ℂ) := b - t * (r^2 + 2 * (conj x * (y-x)).re)
  have hh : HarmonicOnNhd h univ := by
    have hd : Differentiable ℂ (fun y => conj x * (y-x)) := by fun_prop
    have hd' : HarmonicOnNhd (fun y => (conj x * (y-x)).re) univ :=
      fun y _ => (hd.analyticAt y).harmonicAt_re
    exact (harmonicOnNhd_const b).sub (((harmonicOnNhd_const (r^2)).add
      (hd'.const_smul (c := 2))).const_smul (c := t))
  have bound (y : ℂ) (hy : y ∈ sphere x r) : f y ≤ h y := by
    have a := m y (s (sphere_subset_closedBall hy))
    rw [← eb,← EReal.coe_add,← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)),← EReal.coe_sub] at a
    have q := mem_sphere.mp hy
    rw [dist_eq_norm] at q
    have e : b + t * ‖x‖^2 - t * ‖y‖^2 = h y := by
      unfold h
      rw [← q,← normSq_eq_norm_sq,← normSq_eq_norm_sq,← normSq_eq_norm_sq]
      simp only [normSq_apply,sub_re,sub_im,mul_re,conj_re,conj_im]; ring
    rwa [e] at a
  have k := hf.2.2 x r hr s h (hh.continuousOn.mono (subset_univ _))
    (hh.mono (subset_univ _)) bound x (mem_ball_self hr)
  rw [← eb,EReal.coe_le_coe_iff] at k
  simp only [h,sub_self,mul_zero,zero_re,add_zero] at k
  linarith [mul_pos ht (sq_pos_of_pos hr)]

lemma local_maximum (o : IsOpen U) (b : Bornology.IsBounded U)
    (c : UpperSemicontinuousOn f (closure U))
    (localSub : ∀ z ∈ U, 0 < f z → ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ p078_l30 W f)
    (e : ∀ z ∈ frontier U, f z ≤ 0) : ∀ z ∈ U, f z ≤ 0 := by
  intro x hx
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := EReal.exists_between_coe_real h
  have ha0 : 0 < a := by exact_mod_cast ha
  obtain ⟨w,_,hw⟩ := b.isCompact_closure.exists_isMaxOn
    ⟨x,subset_closure hx⟩ (show ContinuousOn (fun z : ℂ => ‖z‖^2) (closure U) by fun_prop)
  let t := a / (‖w‖^2 + 1)
  have ht : 0 < t := by unfold t; positivity
  have bd (z) (hz : z ∈ closure U) : t * ‖z‖^2 < a := by
    have q : ‖z‖^2 ≤ ‖w‖^2 := hw hz
    calc
      _ < t * (‖w‖^2 + 1) := mul_lt_mul_of_pos_left (by linarith) ht
      _ = a := div_mul_cancel₀ _ (by positivity)
  have cg : ContinuousOn (fun z : ℂ => t * ‖z‖^2) (closure U) := by fun_prop
  obtain ⟨z,hz,m⟩ := (usc_translate c cg).exists_isMaxOn ⟨x,subset_closure hx⟩
    b.isCompact_closure
  have p : 0 < f z := by
    by_contra! le
    have tx : (0 : EReal) ≤ ↑(t * ‖x‖^2) := by positivity
    exact (ha'.trans_le ((le_add_of_nonneg_right tx).trans (m (subset_closure hx)))).not_ge
      ((add_le_of_nonpos_left le).trans (EReal.coe_le_coe (bd z hz).le))
  have zu : z ∈ U := by
    by_contra hn
    exact p.not_ge (e z (by rw [frontier,o.interior_eq]; exact ⟨hz,hn⟩))
  obtain ⟨W,hW,zw,s,l⟩ := localSub z zu p
  exact no_interior_max ht zw hW l p.ne_bot (fun y hy => m (subset_closure (s hy)))

theorem exercise_2_4_12 (o : IsOpen U) (b : Bornology.IsBounded U)
    (c : UpperSemicontinuousOn f (closure U)) (hf : p078_l30 U f)
    (d : ContinuousOn g (closure U)) (hg : HarmonicOnNhd g U)
    (e : ∀ z ∈ frontier U, f z ≤ g z) : ∀ z ∈ U, f z ≤ g z := by
  have a : UpperSemicontinuousOn (fun z => f z - (g z : EReal)) (closure U) := by
    simpa only [Pi.neg_apply,EReal.coe_neg,sub_eq_add_neg] using usc_translate c d.neg
  have eq (z : ℂ) : f z - (g z : EReal) ≤ 0 ↔ f z ≤ g z := by
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    simp
  exact fun z hz => (eq z).mp (local_maximum o b a (fun x hx _ =>
    ⟨U,o,hx,Subset.rfl,(exercise_2_4_10 hg).mp hf⟩)
    (fun y hy => (eq y).mpr (e y hy)) z hz)
abbrev BoundedDomainComparison := @exercise_2_4_12

lemma local_subharmonic (nt : ∀ x ∈ U, f x ≠ ⊤) (c : UpperSemicontinuousOn f U)
    (l : ∀ x ∈ U, f x ≠ ⊥ → ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ p078_l30 W f) :
    p078_l30 U f := by
  refine ⟨nt,c,fun a r hr s g d hg e => ?_⟩
  · have co : UpperSemicontinuousOn (fun z => f z - (g z : EReal)) (closure (ball a r)) := by
      rw [closure_ball _ hr.ne']
      simpa only [Pi.neg_apply,EReal.coe_neg,sub_eq_add_neg] using usc_translate (c.mono s) d.neg
    have eq (z : ℂ) : f z - (g z : EReal) ≤ 0 ↔ f z ≤ g z := by
      rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
      simp
    have loc (x) (hx : x ∈ ball a r) (pos : 0 < f x - (g x : EReal)) :
        ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ ball a r ∧
          p078_l30 W (fun z => f z - (g z : EReal)) := by
      obtain ⟨W,w,t,_,k⟩ := l x (s (ball_subset_closedBall hx))
        (fun he => pos.not_ge ((eq x).mpr (he ▸ bot_le)))
      exact ⟨W ∩ ball a r,w.inter isOpen_ball,⟨t,hx⟩,inter_subset_right,
        (exercise_2_4_10 (hg.mono inter_subset_right)).mp (k.mono inter_subset_left)⟩
    exact fun z hz => (eq z).mp (local_maximum isOpen_ball isBounded_ball co loc
      (fun y hy => (eq y).mpr (e y (by rwa [frontier_ball _ hr.ne'] at hy))) z hz)

theorem p082_l11 (o : IsOpen U) :
    p078_l30 U f ↔ ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ p078_l30 W f := by
  refine ⟨fun h x hx => ⟨U,o,hx,Subset.rfl,h⟩,fun l => ?_⟩
  refine local_subharmonic (fun x hx => ?_) ?_ (fun x hx _ => l x hx)
  · obtain ⟨_,_,t,_,k⟩ := l x hx
    exact k.1 x t
  · intro x hx b hb
    obtain ⟨W,w,t,_,k⟩ := l x hx
    have e := k.2.1 x t b hb
    rw [o.nhdsWithin_eq hx,← w.nhdsWithin_eq t]
    exact e
abbrev SubharmonicLocal := @p082_l11

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
