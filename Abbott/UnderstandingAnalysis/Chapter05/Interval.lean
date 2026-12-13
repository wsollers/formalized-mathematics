import Abbott.UnderstandingAnalysis.Chapter05.MeanValue
import Abbott.UnderstandingAnalysis.Chapter04.Intermediate

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}

theorem exercise_5_2_11_a (h : a < b) (hf : OnInterval f D (Icc a b)) (ha : D a < 0) (hb : 0 < D b) :
    (∃ x ∈ Ioo a b, f x < f a) ∧ ∃ y ∈ Ioo a b, f y < f b := by
  have u := definition_5_2_1.mp (hf a (left_mem_Icc.mpr h.le))
  have v := definition_5_2_1.mp (hf b (right_mem_Icc.mpr h.le))
  have m : 𝓝[>] a ≤ 𝓝[Icc a b \ {a}] a := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact mem_of_superset (Ioo_mem_nhdsGT h) fun x hx => ⟨Ioo_subset_Icc_self hx,hx.1.ne'⟩
  have n : 𝓝[<] b ≤ 𝓝[Icc a b \ {b}] b := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT h) fun x hx => ⟨Ioo_subset_Icc_self hx,hx.2.ne⟩
  obtain ⟨x,hx,px⟩ := (((u.mono_left m).eventually (gt_mem_nhds ha)).and (Ioo_mem_nhdsGT h)).exists
  obtain ⟨y,hy,py⟩ := (((v.mono_left n).eventually (lt_mem_nhds hb)).and (Ioo_mem_nhdsLT h)).exists
  rw [div_lt_iff₀ (sub_pos.mpr px.1)] at hx
  rw [lt_div_iff_of_neg (sub_neg.mpr py.2)] at hy
  exact ⟨⟨x,px,by linarith⟩,y,py,by linarith⟩
abbrev LowerInteriorValues := @exercise_5_2_11_a

theorem exercise_5_2_11_b (h : a < b) (hf : OnInterval f D (Icc a b)) (ha : D a < 0) (hb : 0 < D b) :
    ∃ z ∈ Ioo a b, D z = 0 := by
  obtain ⟨⟨x,hx,p⟩,y,hy,q⟩ := exercise_5_2_11_a h hf ha hb
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.le) (intervalContinuous hf)
  have ha' : f z ≤ f x := hm (Ioo_subset_Icc_self hx)
  have hb' : f z ≤ f y := hm (Ioo_subset_Icc_self hy)
  have t : z ∈ Ioo a b := ⟨hz.1.lt_of_ne (by intro e; subst z; linarith),
    hz.2.lt_of_ne (by intro e; subst z; linarith)⟩
  have hn := Icc_mem_nhds t.1 t.2
  exact ⟨z,t,(hm.isLocalMin hn).hasDerivAt_eq_zero ((hf z hz).hasDerivAt hn)⟩
abbrev InteriorZero := @exercise_5_2_11_b

theorem exercise_5_2_12 (h : OnInterval f D (Icc a b)) (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b) (hn : D c ≠ 0) :
    HasDerivWithinAt (Function.invFunOn f (Icc a b)) (1/D c) (f '' Icc a b) (f c) := by
  let g := Function.invFunOn f (Icc a b)
  have e : LeftInvOn g f (Icc a b) := hi.leftInvOn_invFunOn
  have k := (Chapter04.exercise_4_5_8 (intervalContinuous h) e _ (mem_image_of_mem f hc)).tendsto
  rw [e hc] at k
  have ht : Tendsto g (𝓝[f '' Icc a b \ {f c}] (f c)) (𝓝[Icc a b \ {c}] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨k.mono_left (nhdsWithin_mono _ sdiff_subset),?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨⟨x,hx,rfl⟩,ne⟩ := hy
    rw [e hx]; exact ⟨hx,fun eq => ne (congrArg f (show x=c from eq))⟩
  rw [definition_5_2_1,one_div]
  refine (((definition_5_2_1.mp (h c hc)).comp ht).inv₀ hn).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨⟨x,hx,rfl⟩,_⟩ := hy
  change ((f (g (f x))-f c)/(g (f x)-c))⁻¹ = (g (f x)-g (f c))/(f x-f c)
  rw [e hx,e hc,inv_div]
abbrev InverseRule := @exercise_5_2_12

theorem exercise_5_2_9_a [OrdConnected A] (hf : OnInterval f D A) (ha : a ∈ A) (hb : b ∈ A)
    (h : D a < D b) : ∃ x ∈ A, Irrational (D x) := by
  obtain ⟨r,hr,u,v⟩ := exists_irrational_btwn h
  have m := (inferInstance : OrdConnected A).image_hasDerivWithinAt hf
  obtain ⟨x,hx,e⟩ := ordConnected_iff.mp m _ (mem_image_of_mem D ha) _ (mem_image_of_mem D hb)
    h.le (show r ∈ Icc (D a) (D b) from ⟨u.le,v.le⟩)
  exact ⟨x,hx,e.symm ▸ hr⟩
abbrev IrrationalDerivative := @exercise_5_2_9_a

theorem theorem_P158L019 : ¬ ∃ f : ℝ → ℝ, ∀ x, HasDerivAt f (if x ≤ 0 then -1 else 1) x := by
  rintro ⟨u,h⟩
  obtain ⟨x,_,hx⟩ := theorem_5_2_7 (f := u) (D := fun x => if x ≤ 0 then -1 else 1)
    (L := 0) zero_le_one (fun x _ => (h x).hasDerivWithinAt) (Or.inl (by norm_num))
  dsimp only at hx
  split at hx <;> norm_num at hx
abbrev ImpossibleStepDerivative := @theorem_P158L019

theorem exercise_5_3_3_a (h : OnInterval f D (Icc 0 3)) (h0 : f 0 = 1) (h3 : f 3 = 2) :
    ∃ x ∈ Icc (0:ℝ) 3, f x = x :=
  isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.mpr (by norm_num))
    (left_mem_Icc.mpr (by norm_num)) (intervalContinuous h) continuousOn_id (by simp [h3]; norm_num) (by simp [h0])
abbrev FixedPointBySigns := @exercise_5_3_3_a

theorem exercise_5_3_3_b (h : OnInterval f D (Icc 0 3)) (h0 : f 0 = 1) (h3 : f 3 = 2) :
    ∃ x ∈ Ioo (0:ℝ) 3, D x = 1/3 := by
  obtain ⟨x,hx,e⟩ := theorem_5_3_2 (by norm_num : (0:ℝ)<3) (intervalContinuous h) ((intervalInterior h) Subset.rfl)
  exact ⟨x,hx,by rw [e,h0,h3]; norm_num⟩
abbrev ThirdSlope := @exercise_5_3_3_b

theorem exercise_5_3_3_c (h : OnInterval f D (Icc 0 3)) (h0 : f 0 = 1) (h1 : f 1 = 2) (h3 : f 3 = 2) :
    ∃ x ∈ Ioo (0:ℝ) 3, D x = 1/4 := by
  have l : Icc (0:ℝ) 1 ⊆ Icc 0 3 := Icc_subset_Icc le_rfl (by norm_num)
  have r : Icc (1:ℝ) 3 ⊆ Icc 0 3 := Icc_subset_Icc zero_le_one le_rfl
  obtain ⟨x,hx,ex⟩ := theorem_5_3_2 zero_lt_one ((intervalContinuous h).mono l) ((intervalInterior h) l)
  obtain ⟨y,hy,ey⟩ := theorem_5_3_1 (by norm_num : (1:ℝ)<3) ((intervalContinuous h).mono r) ((intervalInterior h) r) (h1.trans h3.symm)
  have s : Icc x y ⊆ Icc (0:ℝ) 3 := Icc_subset_Icc hx.1.le hy.2.le
  obtain ⟨z,hz,e⟩ := theorem_5_2_7 (D := D) (L := 1/4) (hx.2.trans hy.1).le
    (fun t ht => (h t (s ht)).mono s) (Or.inr (by rw [ex,ey,h0,h1]; norm_num))
  exact ⟨z,⟨hx.1.trans hz.1,hz.2.trans hy.2⟩,e⟩
abbrev QuarterSlope := @exercise_5_3_3_c

end Abbott.UnderstandingAnalysis.Chapter05
