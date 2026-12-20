import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Index
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter03
open scoped Real
open scoped Topology

variable {a b : ℝ} {γ : ℝ → ℂ}

lemma onSlitArc (h : RegularPath γ a b) (n : 0 ∉ γ '' Icc a b)
    (m : MapsTo γ (Ioo a b) Slit) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Icc a b) ∧ EqOn F (log ∘ γ) (Ioo a b) ∧
      Line γ a b (poleAt 0) = F b - F a := by
  have l := Pieces.lt h
  have c := p052_l28 h
  have u : γ a - 0 ≠ 0 := sub_ne_zero.mpr (fun e => n ⟨a,left_mem_Icc.mpr l.le,e⟩)
  obtain ⟨G,H,_⟩ := p093_l32 l.le c n (exp_log u)
  obtain ⟨x,x₁,x₂⟩ := exists_between l
  let r := G x - log (γ x)
  refine ⟨fun t => G t-r,H.1.sub continuousOn_const,?_,by rw [p095_l03 h n H]; ring⟩
  intro t ht
  have E := differenceConstant isPreconnected_Ioo (H.1.mono Ioo_subset_Icc_self)
    ((c.mono Ioo_subset_Icc_self).clog fun _ j => m j)
    (fun s j => by rw [H.2 s (Ioo_subset_Icc_self j),sub_zero,exp_log (slitPlane_ne_zero (m j))])
    ht (show x ∈ Ioo a b from ⟨x₁,x₂⟩)
  exact sub_eq_iff_eq_add.mpr (by simp only [Function.comp_apply,r]; linear_combination E)

def cutLoop (γ : ℝ → ℂ) (a b : ℝ) :=
  RegularPath γ a b ∧ γ a = -1 ∧ γ b = -1 ∧ MapsTo γ (Ioo a b) Slit

theorem exercise_4_1_4 (h : cutLoop γ a b) : Line γ a b (poleAt 0) ∈ ({-τ,0,τ} : Set ℂ) := by
  obtain ⟨d,u,v,m⟩ := h
  have n : 0 ∉ γ '' Icc a b := by
    rintro ⟨t,⟨l,r⟩,e⟩
    rcases l.eq_or_lt with rfl|l
    · simp [u] at e
    rcases r.eq_or_lt with rfl|r
    · simp [v] at e
    exact slitPlane_ne_zero (m ⟨l,r⟩) e
  obtain ⟨F,c,k,q⟩ := onSlitArc d n m
  have l := Pieces.lt d
  have M : MapsTo (fun t => (F t).im) (Ioo a b) (Icc (-π) π) := by
    intro t ht
    dsimp only; rw [k ht]; exact ⟨(neg_pi_lt_log_im _).le,log_im_le_pi _⟩
  have cl := M.closure_of_continuousOn (by rw [closure_Ioo l.ne]; exact continuous_im.comp_continuousOn c)
  rw [closure_Ioo l.ne,isClosed_Icc.closure_eq] at cl
  have E : EqOn (exp ∘ F) γ (Ioo a b) := fun t ht => by
    simp [k ht,exp_log (slitPlane_ne_zero (m ht))]
  have B : EqOn (exp ∘ F) γ (Icc a b) := by
    exact E.of_subset_closure c.cexp (p052_l28 d) Ioo_subset_Icc_self
      (by rw [closure_Ioo l.ne])
  have x := left_mem_Icc.mpr l.le
  have y := right_mem_Icc.mpr l.le
  obtain ⟨i,hi⟩ := exp_eq_one_iff.mp (exp_eq_exp_iff_exp_sub_eq_one.mp
    ((B y).trans (v.trans (u.symm.trans (B x).symm))))
  have j := congrArg Complex.im hi
  simp at j
  obtain ⟨a₁,a₂⟩ := cl x
  obtain ⟨b₁,b₂⟩ := cl y
  have lo : (-1:ℝ) ≤ i := by nlinarith [Real.pi_pos]
  have up : (i:ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
  have lo' : (-1:ℤ) ≤ i := by exact_mod_cast lo
  have up' : i ≤ 1 := by exact_mod_cast up
  rw [q,hi]
  interval_cases i <;> simp [τ]
abbrev ThreeCutLoopValues := @exercise_4_1_4

lemma expSlit {x : ℝ} (l : -π < x) (u : x < π) : exp (x*I) ∈ Slit := by
  have e := log_exp (x := x*I) (by simpa using l) (by simpa using u.le)
  have m := congrArg Complex.im e
  simp at m
  rw [log_im] at m
  exact mem_slitPlane_iff_arg.mpr ⟨by simpa using (show arg (exp (x*I)) ≠ π by
    linarith),exp_ne_zero _⟩

lemma phaseArc (l : a < b) (x v : ℝ) (k : v ≠ 0) :
    RegularPath (fun t => exp (((x+v*t:ℝ):ℂ)*I)) a b := by
  let F := fun t : ℝ => exp (((x+v*t:ℝ):ℂ)*I)
  refine .arc l (fun t => F t * (v*I)) (by fun_prop) (by unfold F; fun_prop) ?_
    (fun _ _ _ => mul_ne_zero (exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.mpr k) I_ne_zero))
  intro t _
  simpa [F,mul_comm] using
    (((((hasDerivAt_id' t).const_mul v).const_add x).ofReal_comp.mul_const I).cexp)

theorem exercise_4_1_4_examples (w : ℂ) (hw : w ∈ ({-τ,0,τ} : Set ℂ)) :
    ∃ γ, cutLoop γ 0 (2*π) ∧ Line γ 0 (2*π) (poleAt 0) = w := by
  have aux (x v : ℝ) (k : v ≠ 0) (m : ∀ t ∈ Ioo 0 (2*π), -π < x+v*t ∧ x+v*t < π)
      (u : exp (x*I) = -1) (e : exp (((x+v*(2*π):ℝ):ℂ)*I) = -1) :
      ∃ γ, cutLoop γ 0 (2*π) ∧ Line γ 0 (2*π) (poleAt 0) = v*τ := by
    let F := fun t : ℝ => ((x+v*t : ℝ):ℂ)*I
    have h := phaseArc Real.two_pi_pos x v k
    refine ⟨fun t => exp (F t),⟨h,by simpa [F] using u,e,
      fun t ht => expSlit (m t ht).1 (m t ht).2⟩,?_⟩
    rw [p095_l03 h (by rintro ⟨t,_,j⟩; exact exp_ne_zero _ j)
      (show follows (fun t => exp (F t)) 0 0 (2*π) F from
        ⟨by unfold F; fun_prop,fun t _ => by simp⟩)]
    unfold F τ; push_cast; ring
  have E : exp ((-π:ℝ)*I) = -1 := by rw [ofReal_neg,neg_mul,exp_neg,exp_pi_mul_I]; simp
  rcases hw with rfl|rfl|hw
  · simpa using aux π (-1) (by norm_num) (fun _ h => by constructor <;> linarith [h.1,h.2])
      exp_pi_mul_I (by rw [show π+ -1*(2*π) = -π by ring]; exact E)
  · let x := fun t : ℝ => if t ≤ π then -π+t else π-t
    have c : Continuous x := Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_id continuous_const (by intro t e; simp [show t = π from e])
    let F := fun t => (x t:ℂ)*I
    let g := fun t => exp (F t)
    have h : RegularPath g 0 (2*π) := by
      apply Pieces.join (b := π)
      · exact (phaseArc Real.pi_pos (-π) 1 one_ne_zero).congr fun t ht => by
          simp [g,F,x,ht.2]
      · exact (phaseArc (by linarith [Real.pi_pos] : π < 2*π) π (-1) (by norm_num)).congr
          fun t ht => by
            rcases ht.1.eq_or_lt with rfl|h'
            · simp [g,F,x]
            · simp [g,F,x,h'.not_ge,sub_eq_add_neg]
    have u : x 0 = -π := by simp [x,Real.pi_pos.le]
    have v : x (2*π) = -π := by unfold x; rw [if_neg (by linarith [Real.pi_pos])]; ring
    refine ⟨g,⟨h,by simp only [g,F,u,E],by simp only [g,F,v,E],?_⟩,?_⟩
    · intro t ht
      apply expSlit <;> unfold x <;> split <;> linarith [ht.1,ht.2,Real.pi_pos]
    · rw [p095_l03 h (by rintro ⟨t,_,j⟩; exact exp_ne_zero _ j)
        (show follows g 0 0 (2*π) F from ⟨by unfold F; fun_prop,fun t _ => by simp [g]⟩)]
      simp [F,u,v]
  · change w = τ at hw
    rw [hw]
    simpa using aux (-π) 1 one_ne_zero (fun _ h => by constructor <;> linarith [h.1,h.2])
      E (by rw [show -π+1*(2*π) = π by ring]; exact exp_pi_mul_I)
abbrev RealizeCutLoopValues := exercise_4_1_4_examples

def downward (γ : ℝ → ℂ) (S : Set ℝ) (t : ℝ) :=
  (γ t).re < 0 ∧ (γ t).im = 0 ∧ ∃ v, HasDerivWithinAt γ v S t ∧ v.im < 0

lemma dropSign {t : ℝ} {S : Set ℝ} (d : downward γ S t) :
    ∀ᶠ x in 𝓝[S \ {t}] t, (γ x).im / (x-t) < 0 := by
  obtain ⟨_,e,v,h,l⟩ := d
  have k : HasDerivWithinAt (fun x => (γ x).im) v.im S t :=
    imCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  simpa only [slope_def_field,e,sub_zero] using
    (hasDerivWithinAt_iff_tendsto_slope.mp k).eventually (eventually_lt_nhds l)

lemma downwardArc (h : RegularPath γ a b) (n : 0 ∉ γ '' Icc a b)
    (m : MapsTo γ (Ioo a b) Slit) {S : Set ℝ} (inside : Icc a b ⊆ S)
    (x : downward γ S a) (y : downward γ S b) :
    Line γ a b (poleAt 0) = (Real.log ‖γ b‖ : ℂ) - Real.log ‖γ a‖ + τ := by
  obtain ⟨F,c,e,r⟩ := onSlitArc h n m
  have l := Pieces.lt h
  have A : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT l) Ioo_subset_Icc_self)
  have B : 𝓝[<] b ≤ 𝓝[Icc a b] b :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT l) Ioo_subset_Icc_self)
  have i : F a = (Real.log ‖γ a‖ : ℂ) - π*I := by
    apply tendsto_nhds_unique ((c a (left_mem_Icc.mpr l.le)).tendsto.mono_left A)
    apply Tendsto.congr' (e.symm.eventuallyEq_of_mem (Ioo_mem_nhdsGT l))
    apply (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero x.1 x.2.1).comp
    refine tendsto_nhdsWithin_iff.mpr ⟨((p052_l28 h) a (left_mem_Icc.mpr l.le)).tendsto.mono_left A,?_⟩
    have D : 𝓝[>] a ≤ 𝓝[S \ {a}] a := nhdsWithin_le_of_mem
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT l)).mono fun _ h => ⟨inside (Ioo_subset_Icc_self h),h.1.ne'⟩)
    filter_upwards [D (dropSign x),self_mem_nhdsWithin] with t ht (u : a < t)
    simpa using (div_lt_iff₀ (sub_pos.mpr u)).mp ht
  have j : F b = (Real.log ‖γ b‖ : ℂ) + π*I := by
    apply tendsto_nhds_unique ((c b (right_mem_Icc.mpr l.le)).tendsto.mono_left B)
    apply Tendsto.congr' (e.symm.eventuallyEq_of_mem (Ioo_mem_nhdsLT l))
    apply (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero y.1 y.2.1).comp
    refine tendsto_nhdsWithin_iff.mpr ⟨((p052_l28 h) b (right_mem_Icc.mpr l.le)).tendsto.mono_left B,?_⟩
    have D : 𝓝[<] b ≤ 𝓝[S \ {b}] b := nhdsWithin_le_of_mem
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT l)).mono fun _ h => ⟨inside (Ioo_subset_Icc_self h),h.2.ne⟩)
    filter_upwards [D (dropSign y),self_mem_nhdsWithin] with t ht (u : t < b)
    simpa using ((div_lt_iff_of_neg (sub_neg.mpr u)).mp ht).le
  rw [r,i,j]; unfold τ; ring

theorem exercise_4_1_9 (h : ClosedPath γ a b) (n : 0 ∉ γ '' Icc a b)
    (k : ℕ) (t : ℕ → ℝ) (s : t 0 = a) (u : t k = b)
    (l : ∀ i < k, t i < t (i+1)) (d : ∀ i ≤ k, downward γ (Icc a b) (t i))
    (m : ∀ i < k, MapsTo γ (Ioo (t i) (t (i+1))) Slit) :
    τ⁻¹ * Line γ a b (poleAt 0) = ((k+1:ℕ):ℂ)-1 := by
  have mono : MonotoneOn t (Iic k) := by
    intro i hi j hj e
    induction j, e using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (l j hj).le
  have M (i) (hi : i ≤ k) : t i ∈ Icc a b := by
    rw [← s,← u]
    exact ⟨mono (Nat.zero_le _) hi (Nat.zero_le _),mono hi (mem_Iic.mpr le_rfl) hi⟩
  have v (i) (hi : i ≤ k) :
      Line γ a (t i) (poleAt 0) = (Real.log ‖γ (t i)‖ : ℂ) - Real.log ‖γ a‖ + i*τ := by
    induction i with
    | zero => simp [s,Line,definition_3_1_3]
    | succ i ih =>
      have z := Nat.le_of_succ_le hi
      have P := Pieces.sub h.1 (M i z).1 (l i hi) (M (i+1) hi).2
      rw [← lineSplit h.1 (poleContinuous n) (left_mem_Icc.mpr (Pieces.lt h.1).le)
        (M i z) (M _ hi),ih z,downwardArc P
          (fun j => n (image_mono (Icc_subset_Icc (M i z).1 (M _ hi).2) j))
          (m i hi) (Icc_subset_Icc (M i z).1 (M _ hi).2) (d i z) (d _ hi)]
      push_cast; ring
  have E := v k le_rfl
  rw [u,← h.2] at E
  rw [E,sub_self,zero_add,mul_comm _ τ,inv_mul_cancel_left₀ tau_ne]
  push_cast; ring
abbrev DownwardCrossingCount := @exercise_4_1_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
