import Trench.IntroductionToRealAnalysis.Chapter03.Changes

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {a b c p q l u : ℝ} {f : ℝ → ℝ}

theorem finite_scales (A : a < c) (B : c < b) (C : ContinuousOn f (Ioo a b))
    (L : 0 < l) (U : 0 < u)
    (T : Tendsto (fun t => f (a+t)/kernel p t) (𝓝[>] 0) (𝓝 l))
    (W : Tendsto (fun t => f (b-t)/kernel q t) (𝓝[>] 0) (𝓝 u)) :
    (∃ K, SplitLimit f (Ioo a b) (𝓝[>] a) (𝓝[<] b) c K) ↔ p < 1 ∧ q < 1 := by
  have S : MapsTo (fun t => a+t) (Ioc 0 (c-a)) (Ioo a b) :=
    fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have R : MapsTo (fun t => b-t) (Ioc 0 (b-c)) (Ioo a b) :=
    fun _ h => ⟨by linarith [h.2],by linarith [h.1]⟩
  have h := local_cont ordConnected_Ioc (C.comp (continuousOn_const.add continuousOn_id) S)
  have i := local_cont ordConnected_Ioc (C.comp (continuousOn_const.sub continuousOn_id) R)
  have J (x : ℝ) (hx : x ∈ Ioc 0 (c-a)) :
      area (fun t => f (a+t)) x (c-a) = area f (a+x) c := by
    have H := theorem_3_3_17 (G := fun t => a+t)
      (fun t _ => ((hasDerivAt_id' t).const_add a).hasDerivWithinAt)
      (example_5_1_11 hx.2 1).1 (a := a+x) (b := c)
      (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (C.mono (fun t ht => ⟨(S hx).1.trans_le ht.1,ht.2.trans_lt B⟩))
    simpa using H.2
  have K (x : ℝ) (hx : x ∈ Ioc 0 (b-c)) :
      area (fun t => f (b-t)) x (b-c) = area f c (b-x) := by
    have H := theorem_3_3_17 (G := fun t => b-t)
      (fun t _ => ((hasDerivAt_id' t).const_sub b).hasDerivWithinAt)
      (example_5_1_11 hx.2 (-1)).1 (a := c) (b := b-x)
      (fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
      (C.mono (fun t ht => ⟨A.trans_le ht.1,ht.2.trans_lt (R hx).2⟩))
    have D := (exercise_5_2_1 (i _ hx _ ⟨sub_pos.mpr B,le_rfl⟩ hx.2)).2
    have z := H.2
    simp only [mul_neg_one,sub_sub_cancel] at z
    simp only [Function.comp_def,Pi.sub_apply,id_eq] at D
    rw [D,(p188_l49 f (b-x) c).1] at z
    exact neg_injective z
  have d : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have TA : Tendsto (fun t => a+t) (𝓝[>] 0) (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using d.const_add a,by
      filter_upwards [self_mem_nhdsWithin] with t ht using lt_add_of_pos_right a ht⟩
  have TB : Tendsto (fun t => b-t) (𝓝[>] 0) (𝓝[<] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using d.const_sub b,by
      filter_upwards [self_mem_nhdsWithin] with t ht using sub_lt_self b ht⟩
  rw [← near_zero (sub_pos.mpr A) h L T,← near_zero (sub_pos.mpr B) i U W]
  constructor
  · rintro ⟨_,_,_,X,Y,t,w,_⟩
    refine ⟨⟨X,sub_pos.mpr A,fun _ hx => h _ hx _ ⟨sub_pos.mpr A,le_rfl⟩ hx.2,
      (t.comp TA).congr' ?_⟩,Y,sub_pos.mpr B,fun _ hx => i _ hx _ ⟨sub_pos.mpr B,le_rfl⟩ hx.2,
      (w.comp TB).congr' ?_⟩
    · filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr A)] with t ht using (J t ht).symm
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr B)] with t ht using (K t ht).symm
  rintro ⟨⟨X,_,_,t⟩,Y,_,_,w⟩
  have PA : Tendsto (fun x => x-a) (𝓝[>] a) (𝓝[>] 0) := by
    have z : Tendsto (fun x => x) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using z.sub_const a,by
      filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (mem_Ioi.mp hx)⟩
  have PB : Tendsto (fun x => b-x) (𝓝[<] b) (𝓝[>] 0) := by
    have z : Tendsto (fun x => x) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using z.const_sub b,by
      filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (mem_Iio.mp hx)⟩
  refine ⟨_,⟨A,B⟩,local_cont ordConnected_Ioo C,X,Y,(t.comp PA).congr' ?_,(w.comp PB).congr' ?_,rfl⟩
  · filter_upwards [PA.eventually (Ioc_mem_nhdsGT (sub_pos.mpr A))] with x hx
    simpa [Function.comp_def] using! J (x-a) hx
  filter_upwards [PB.eventually (Ioc_mem_nhdsGT (sub_pos.mpr B))] with x hx
  simpa [Function.comp_def] using! K (b-x) hx

theorem exercise_3_4_11_b (p q : ℝ) :
    (∃ L, SplitLimit (fun x : ℝ => (1-x)^p*(1+x)^q) (Ioo (-1) 1)
      (𝓝[>] (-1)) (𝓝[<] 1) 0 L) ↔ -1 < p ∧ -1 < q := by
  have T : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have W (r : ℝ) : Tendsto (fun x : ℝ => (2-x)^r) (𝓝[>] 0) (𝓝 (2^r)) := by
    simpa using (T.const_sub 2).rpow_const (p := r) (.inl (by norm_num))
  rw [show (-1 < p ∧ -1 < q) = (-q < 1 ∧ -p < 1) by
    apply propext; constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith]
  refine finite_scales (by norm_num) zero_lt_one ?_ (rpow_pos_of_pos zero_lt_two p)
    (rpow_pos_of_pos zero_lt_two q) ?_ ?_
  · intro x hx
    have i : 0 < 1-x := sub_pos.mpr hx.2
    have j : 0 < 1+x := by linarith [hx.1]
    exact (continuousWithinAt_const.sub continuousWithinAt_id).rpow_const (.inl i.ne') |>.mul ((continuousWithinAt_const.add continuousWithinAt_id).rpow_const (.inl j.ne'))
  · apply (W p).congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have z := rpow_pos_of_pos hx q
    rw [show 1-(-1+x) = 2-x by ring,show 1+(-1+x) = x by ring,kernel,rpow_neg hx.le]
    field_simp
  apply (W q).congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have z := rpow_pos_of_pos hx p
  rw [sub_sub_cancel,show 1+(1-x) = 2-x by ring,kernel,rpow_neg hx.le]
  field_simp
abbrev IndependentBetaDensities := exercise_3_4_11_b -- 177:56-60

theorem exercise_3_4_9_g (p : ℝ) :
    (∃ L, SplitLimit (fun x => x/(sin x)^p) (Ioo 0 π) (𝓝[>] 0) (𝓝[<] π) (π/2) L) ↔
      p < 1 := by
  have Z : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have T := sin_quotient.rpow_const (p := -p) (.inl one_ne_zero)
  rw [one_rpow] at T
  rw [show (p < 1) = (p-1 < 1 ∧ p < 1) by
    apply propext; exact ⟨fun h => ⟨by linarith,h⟩,And.right⟩]
  refine finite_scales (half_pos pi_pos) (half_lt_self pi_pos) ?_ zero_lt_one pi_pos ?_ ?_
  · intro x hx
    have e := sin_pos_of_mem_Ioo hx
    exact continuousWithinAt_id.div (continuous_sin.continuousWithinAt.rpow_const (.inl e.ne')) (rpow_pos_of_pos e p).ne'
  · apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
    have h := sin_pos_of_mem_Ioo hx
    have z := rpow_pos_of_pos hx.1 p
    have w := rpow_pos_of_pos h p
    rw [zero_add,kernel,rpow_sub_one hx.1.ne',rpow_neg (div_pos h hx.1).le,div_rpow h.le hx.1.le]
    have X := hx.1
    field_simp
  have U := (Z.const_sub π).mul T
  rw [sub_zero,mul_one] at U
  apply U.congr'
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
  have h := sin_pos_of_mem_Ioo hx
  rw [sin_pi_sub,kernel,rpow_neg (div_pos h hx.1).le,div_rpow h.le hx.1.le]
  simp [div_eq_mul_inv]; ring
abbrev TwoSineZerosOnlyOneCancelled := exercise_3_4_9_g -- 177:35-39

theorem exercise_3_4_9_d (p : ℝ) :
    (∃ L, SplitLimit (fun x => sin x/(tan x)^p) (Ioo 0 (π/2)) (𝓝[>] 0) (𝓝[<] (π/2))
      (π/4) L) ↔ -1 < p ∧ p < 2 := by
  have P := pi_pos
  have C {t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
      0 < sin t ∧ 0 < cos t :=
    ⟨sin_pos_of_mem_Ioo ⟨ht.1,by linarith [ht.2]⟩,
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1],ht.2⟩⟩
  have h : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_cos.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have K := sin_quotient.rpow_const (p := p) (.inl one_ne_zero)
  have T := h.rpow_const (p := p) (.inl one_ne_zero)
  rw [one_rpow] at K T
  rw [show (-1 < p ∧ p < 2) = (p-1 < 1 ∧ -p < 1) by
    apply propext; constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith]
  refine finite_scales (by linarith) (by linarith) ?_ zero_lt_one zero_lt_one ?_ ?_
  · intro x hx
    obtain ⟨s,c⟩ := C hx
    simp only [tan_eq_sin_div_cos]
    exact continuous_sin.continuousWithinAt.div ((continuous_sin.continuousWithinAt.div continuous_cos.continuousWithinAt c.ne').rpow_const (.inl (div_pos s c).ne')) (rpow_pos_of_pos (div_pos s c) p).ne'
  · have R := (sin_quotient.mul T).div K one_ne_zero
    rw [one_mul,div_one] at R
    apply R.congr'
    filter_upwards [Ioo_mem_nhdsGT (half_pos P)] with x hx
    obtain ⟨s,c⟩ := C hx
    simp only [Pi.div_apply]
    rw [zero_add,tan_eq_sin_div_cos,kernel,rpow_sub_one hx.1.ne',
      div_rpow s.le hx.1.le,div_rpow s.le c.le]
    have X := hx.1
    field_simp
  have R := (h.mul K).div T one_ne_zero
  rw [one_mul,div_one] at R
  apply R.congr'
  filter_upwards [Ioo_mem_nhdsGT (half_pos P)] with x hx
  obtain ⟨s,c⟩ := C hx
  simp only [Pi.div_apply]
  rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,kernel,rpow_neg hx.1.le,
    div_rpow s.le hx.1.le,div_rpow c.le s.le]
  have X := hx.1
  field_simp
abbrev TangentRequiresBothEndpointTests := exercise_3_4_9_d -- 177:20-24

theorem exercise_3_4_11_a (p q : ℝ) :
    (∃ L, SplitLimit (fun x => cos (π*x/2)^q/(1-x^2)^p) (Ioo (-1) 1)
      (𝓝[>] (-1)) (𝓝[<] 1) 0 L) ↔ p-q < 1 := by
  let f := fun x => cos (π*x/2)^q/(1-x^2)^p
  have H : ContinuousOn f (Ioo (-1) 1) := by
    intro x hx
    have X : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have Y : 0 < cos (π*x/2) := cos_pos_of_mem_Ioo (by
      constructor <;> nlinarith [pi_pos,hx.1,hx.2])
    unfold f
    apply ContinuousWithinAt.div
    · apply ContinuousWithinAt.rpow_const <;> first | fun_prop | exact .inl Y.ne'
    · apply ContinuousWithinAt.rpow_const <;> first | fun_prop | exact .inl X.ne'
    exact (rpow_pos_of_pos X p).ne'
  have Z : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have A := half_pos pi_pos
  have R : Tendsto (fun t : ℝ => π/2*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using Z.const_mul (π/2),by
      filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos A ht⟩
  have S := ((sin_quotient.comp R).mul_const (π/2)).rpow_const (p := q)
    (.inl (by rw [one_mul]; exact A.ne'))
  have T := (Z.const_sub 2).rpow_const (p := p) (.inl (by norm_num))
  rw [one_mul] at S
  rw [sub_zero] at T
  have W : Tendsto (fun x => f (1-x)/kernel (p-q) x) (𝓝[>] 0) (𝓝 ((π/2)^q/2^p)) := by
    apply (S.div T (rpow_pos_of_pos zero_lt_two p).ne').congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have X := hx.1
    have Y : 0 < 2-x := by linarith [hx.2]
    have V := sin_pos_of_mem_Ioo (show π/2*x ∈ Ioo 0 π from
      ⟨mul_pos A X,by nlinarith [hx.2,pi_pos]⟩)
    unfold f
    simp only [Pi.div_apply,Function.comp_apply]
    rw [show π*(1-x)/2 = π/2-π/2*x by ring,cos_pi_div_two_sub,
      show 1-(1-x)^2 = x*(2-x) by ring,show sin (π/2*x)/(π/2*x)*(π/2) =
        sin (π/2*x)/x by field_simp,div_rpow V.le X.le,mul_rpow X.le Y.le,kernel,rpow_sub X]
    field_simp
  have K : Tendsto (fun x => f (-1+x)/kernel (p-q) x) (𝓝[>] 0) (𝓝 ((π/2)^q/2^p)) := by
    apply W.congr
    intro x
    unfold f
    rw [show -1+x = -(1-x) by ring,mul_neg,neg_div,cos_neg,neg_sq]
  exact (finite_scales (by norm_num) zero_lt_one H (by positivity) (by positivity) K W).trans
    and_self_iff
abbrev SymmetricCosineCancelsEndpointOrder := exercise_3_4_11_a -- 177:48-55

end Trench.IntroductionToRealAnalysis.Chapter03
