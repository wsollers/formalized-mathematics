import Bartle.RealAnalysis.Chapter07.Changes
import Bartle.RealAnalysis.Chapter05.Floors

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Set Filter Topology MeasureTheory Real
open scoped Classical
variable {a b x c : ℝ} {f F : ℝ → ℝ}

abbrev wave (x : ℝ) := x^2*cos (1/x^2)
abbrev mild (x : ℝ) := 2*x*cos (1/x^2)
abbrev wild (x : ℝ) := (2/x)*sin (1/x^2)

theorem p223_l61 (x) : HasDerivAt wave (mild x+wild x) x := by
  by_cases h : x = 0
  · subst x; simp only [mild,wild,mul_zero,zero_mul,div_zero,zero_add]
    apply flatBound (by simp [wave])
    intro t; rw [wave,show t^2*cos (1/t^2)/t = t*cos (1/t^2) by
      by_cases z : t = 0; simp [z]; field_simp,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  convert (p170_l55 x).mul (((p170_l55 x).inv (pow_ne_zero 2 h)).cos) using 1 <;> first | rfl | (simp [wave,mild,wild,one_div,Pi.inv_def] <;> field_simp <;> ring)
  funext t; simp [wave,one_div]

theorem example_7_3_2_e : Differentiable ℝ wave ∧ deriv wave 0 = 0 ∧
    Continuous mild ∧ R mild 0 1 ∧ ¬ Bnd wild 0 1 ∧ ¬ R wild 0 1 ∧ ¬ R (deriv wave) 0 1 := by
  have C : Continuous mild := by
    rw [continuous_iff_continuousAt]
    intro x; by_cases h : x = 0
    · subst x
      rw [Metric.continuousAt_iff]
      intro ε p
      refine ⟨ε/2,by positivity,fun t i => ?_⟩
      simp [Real.dist_eq,mild,abs_mul] at i ⊢
      nlinarith [mul_le_mul_of_nonneg_left (abs_cos_le_one ((t^2)⁻¹)) (abs_nonneg t)]
    unfold mild; fun_prop (disch := positivity)
  have U : ¬ Bnd wild 0 1 := by
    rintro ⟨M,p,H⟩
    obtain ⟨n,N⟩ := exists_nat_gt ((M+1)^2/(2*π))
    let t := π/2+n*(2*π)
    have k : (M+1)^2 < t := by unfold t; linarith [(div_lt_iff₀ (by positivity)).mp N,pi_pos]
    have z : 0 < t := by positivity
    have q : M+1 < √t := by nlinarith [sq_sqrt z.le,sqrt_nonneg t]
    have B := H (1/√t) ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    have S : sin t = 1 := by simpa [t] using sin_add_nat_mul_two_pi (π/2) n
    rw [wild,show 1/(1/√t)^2 = t by simp [div_pow,sq_sqrt z.le],S,
      show 2/(1/√t) = 2*√t by simp [div_div_eq_mul_div]] at B
    linarith [(abs_le.mp B).2]
  have Rm := theorem_7_2_6 zero_lt_one C.continuousOn
  have n : ¬ R wild 0 1 := fun r => U (theorem_7_1_5 zero_lt_one r)
  refine ⟨fun x => (p223_l61 x).differentiableAt,by simp [(p223_l61 0).deriv,mild,wild],C,Rm,U,n,?_⟩
  intro r
  exact n ⟨_,((value zero_lt_one r).sub (value zero_lt_one Rm)).congr
    (by intro x _; dsimp only; rw [(p223_l61 x).deriv]; ring)⟩

theorem example_7_3_7_a :
    R Real.sign (-1) 1 ∧ (∀ x ∈ Icc (-1:ℝ) 1, J Real.sign (-1) x = |x|-1) ∧
    ¬ DifferentiableWithinAt ℝ (J Real.sign (-1)) (Icc (-1) 1) 0 := by
  have H (x : ℝ) (i : x ∈ Icc (-1:ℝ) 1) : J Real.sign (-1) x = |x|-1 := by
    rcases i.1.eq_or_lt with e|e
    · simp [← e,J]
    simpa using HasR.val e (signIntegral e)
  refine ⟨⟨_,signIntegral (by norm_num)⟩,H,fun D => ?_⟩
  apply not_differentiableAt_abs_zero
  have A := (D.add_const 1).differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num))
  apply A.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with x i
  simp [H x i]

theorem example_7_3_7_b :
    (∀ x ∈ Icc (0:ℝ) 1, J popcorn 0 x = 0) ∧
    Relative (J popcorn 0) (fun _ => 0) (Icc 0 1) ∧
    ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 → ¬HasDerivWithinAt (J popcorn 0) (popcorn q) (Icc 0 1) q := by
  have H (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) : J popcorn 0 x = 0 := by
    have Z := (countable_range (fun q : ℚ => (q:ℝ))).ae_notMem volume
    apply intervalIntegral.integral_zero_ae
    exact Z.mono fun y n _ => figure_5_1_2.2 y n
  have D : Relative (J popcorn 0) (fun _ => 0) (Icc 0 1) :=
    fun x i => (hasDerivWithinAt_const _ _ (0:ℝ)).congr_of_mem H i
  exact ⟨H,D,fun q i U => (figure_5_1_2.1 q).2.1.ne
    (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one _ i) (D _ i) U)⟩

theorem hint_7_3_7 {E : Set ℝ} (n : E.Finite) :
    ∃ q : ℚ, ∃ t, Irrational t ∧ (q:ℝ) < t ∧ Icc (q:ℝ) t ⊆ Icc (0:ℝ) 1 \ E := by
  obtain ⟨x,i,j⟩ := (Ioo_infinite (show (0:ℝ) < 1 by norm_num)).exists_notMem_finite n
  obtain ⟨u,v,w,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (Ioo_mem_nhds i.1 i.2)
    (n.isClosed.isOpen_compl.mem_nhds (show x ∈ Eᶜ from j)))
  obtain ⟨q,l,r⟩ := exists_rat_btwn w.1
  obtain ⟨t,h,p,d⟩ := Chapter02.corollary_2_4_9 x v w.2
  refine ⟨q,t,h,r.trans p,fun y a => ?_⟩
  have b := s ⟨l.trans_le a.1,a.2.trans_lt d⟩
  exact ⟨Ioo_subset_Icc_self b.1,b.2⟩

theorem exercise_7_3_7 {E : Set ℝ} (n : E.Finite) :
    ¬ ∃ F, ∀ x ∈ Icc (0:ℝ) 1, x ∉ E → HasDerivWithinAt F (popcorn x) (Icc 0 1) x := by
  rintro ⟨F,D⟩
  obtain ⟨q,t,h,l,s⟩ := hint_7_3_7 n
  obtain ⟨k,u,v,w⟩ := Chapter02.corollary_2_4_9 0 (popcorn q) (figure_5_1_2.1 q).2.1
  obtain ⟨x,_,e⟩ := theorem_6_2_12 l.le (f := F) (D := popcorn)
    (fun x i => (D x (s i).1 (s i).2).mono (fun _ j => (s j).1))
    (Or.inr ⟨by rwa [figure_5_1_2.2 t h],w⟩)
  by_cases irr : Irrational x
  · rw [figure_5_1_2.2 x irr] at e
    exact v.ne e
  obtain ⟨r,rfl⟩ := not_not.mp irr
  exact u ⟨1/(r.den:ℚ),by push_cast; rw [← (figure_5_1_2.1 r).1,e]⟩

theorem denseValue (i : x ∈ Icc (0:ℝ) 1) (C : ContinuousWithinAt f (Icc 0 1) x)
    (T : ∀ u v : ℝ, u < v → ∃ t ∈ Icc u v, f t = c) : f x = c := by
  by_contra h
  obtain ⟨δ,p,D⟩ := Metric.continuousWithinAt_iff.mp C _ (dist_pos.mpr (Ne.symm h))
  obtain ⟨y,j,k⟩ := T (max 0 (x-δ/2)) (min 1 (x+δ/2))
    (by rw [max_lt_iff]; constructor <;> rw [lt_min_iff] <;> constructor <;> linarith [i.1,i.2])
  rw [mem_Icc,max_le_iff,le_min_iff] at j
  have e := D ⟨j.1.1,j.2.1⟩ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [j.1.2,j.2.2])
  rw [k] at e; exact lt_irrefl _ e

theorem example_7_3_13_a (i : x ∈ Icc (0:ℝ) 3) :
    ContinuousWithinAt jump (Icc 0 3) x ↔ x ≠ 1 := by
  constructor
  · rintro C rfl
    obtain ⟨d,p,D⟩ := Metric.continuousWithinAt_iff.mp C 1 one_pos
    obtain ⟨y,h,k⟩ := exists_between (show 1 < min 3 (1+d) by rw [lt_min_iff]; constructor <;> linarith)
    have e := D (show y ∈ Icc (0:ℝ) 3 by constructor <;> linarith [(lt_min_iff.mp k).1])
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [(lt_min_iff.mp k).2])
    norm_num [Real.dist_eq,jump,h.not_ge] at e
  intro n; apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne n with h|h
  · exact (continuousAt_const (y := (2:ℝ))).congr
      ((gt_mem_nhds h).mono fun _ j => (if_pos j.le).symm)
  exact (continuousAt_const (y := (3:ℝ))).congr
    ((lt_mem_nhds h).mono fun _ j => (if_neg j.not_ge).symm)

theorem p227_l35 (h : Steps f (Icc a b)) :
    {x ∈ Icc a b | ¬ContinuousWithinAt f (Icc a b) x}.Finite := by
  obtain ⟨_,T,n,u,h⟩ := h
  apply ((n.image sInf).union (n.image sSup)).subset
  rintro x ⟨i,j⟩
  obtain ⟨I,k,m⟩ := (show x ∈ ⋃₀ T by rwa [u])
  have sub : I ⊆ Icc a b := by rw [← u]; exact subset_sUnion_of_mem k
  obtain ⟨o,c,D⟩ := h I k
  rcases (csInf_le (bddBelow_Icc.mono sub) m).eq_or_lt with l|l
  · exact Or.inl ⟨I,k,l⟩
  rcases (le_csSup (bddAbove_Icc.mono sub) m).eq_or_lt with r|r
  · exact Or.inr ⟨I,k,r.symm⟩
  obtain ⟨v,p,V⟩ := exists_lt_of_csInf_lt ⟨x,m⟩ l
  obtain ⟨w,q,W⟩ := exists_lt_of_lt_csSup ⟨x,m⟩ r
  exact False.elim (j (ContinuousAt.continuousWithinAt (continuousAt_const.congr
    ((show ∀ᶠ y in 𝓝 x, y ∈ Icc v w from Icc_mem_nhds V W).mono fun _ z => (D _ (o.out p q z)).symm))))

theorem example_7_3_13_b (m : p161_l32 f (Icc a b)) :
    Null {x ∈ Icc a b | ¬ContinuousWithinAt f (Icc a b) x} := p227_l16 (theorem_5_6_4 m)

theorem example_7_3_13_c (i : x ∈ Icc (0:ℝ) 1) :
    ¬ContinuousWithinAt spikes (Icc 0 1) x ↔ ∃ n : ℕ, 0 < n ∧ x = 1/(n:ℝ) := by
  constructor
  · contrapose!
    intro H
    have n : ¬∃ n : ℕ, 0 < n ∧ x = 1/(n:ℝ) := by push Not; exact H
    rw [Metric.continuousWithinAt_iff]
    intro ε p
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    let T := (fun n : ℕ => 1/(n:ℝ)) '' Ioo (0:ℕ) N
    have m : x ∉ T := by rintro ⟨k,j,e⟩; exact n ⟨k,j.1,e.symm⟩
    obtain ⟨d,q,D⟩ := Metric.mem_nhds_iff.mp
      (((finite_Ioo 0 N).image (fun n : ℕ => 1/(n:ℝ))).isClosed.isOpen_compl.mem_nhds m)
    refine ⟨d,q,fun y j k => ?_⟩
    rw [Real.dist_eq,show spikes x = 0 from if_neg n,sub_zero]
    unfold spikes; split
    · rename_i t
      obtain ⟨u,U,rfl⟩ := t
      have B : N ≤ u := le_of_not_gt fun e => D k ⟨u,⟨U,e⟩,rfl⟩
      rw [abs_of_pos (by positivity),div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ p).mp hN,Nat.cast_le (α := ℝ) |>.mpr B]
    simpa
  rintro ⟨n,p,e⟩ C
  have A := denseValue i C (c := 0) (by
    intro u v l; obtain ⟨y,j,h⟩ := irrationalTags u v l
    refine ⟨y,j,if_neg ?_⟩; rintro ⟨n,_,t⟩; exact h ⟨1/n,by push_cast; exact t.symm⟩)
  rw [spikes,if_pos ⟨n,p,e⟩,e] at A; exact (by positivity : 0 < 1/(n:ℝ)).ne' A

theorem example_7_3_13_d :
    (∀ x ∈ Icc (0:ℝ) 1, ¬ContinuousWithinAt dirichlet (Icc 0 1) x) ∧ ¬ Null (Icc 0 1) := by
  refine ⟨fun x i C => ?_,by simp [coverNull,Real.volume_Icc]⟩
  have U := denseValue i C (c := 0) (by
    intro u v l; obtain ⟨y,j,h⟩ := irrationalTags u v l; exact ⟨y,j,if_pos h⟩)
  have V := denseValue i C (c := 1) (by
    intro u v l; obtain ⟨y,j,h⟩ := rationalTags u v l; exact ⟨y,j,if_neg h⟩)
  exact zero_ne_one (U.symm.trans V)

theorem example_7_3_13_e (i : x ∈ Icc (0:ℝ) 1) :
    ContinuousWithinAt popcorn (Icc 0 1) x ↔ Irrational x := by
  refine ⟨fun C => ?_,fun h => (p135_l12 h).continuousWithinAt⟩
  rintro ⟨q,rfl⟩
  apply (figure_5_1_2.1 q).2.1.ne'
  exact denseValue i C (fun u v l => by
    obtain ⟨y,j,h⟩ := irrationalTags u v l
    exact ⟨y,j,figure_5_1_2.2 _ h⟩)

theorem hint_7_3_22 : Real.sign ∘ popcorn = dirichlet := by
  ext x; by_cases h : Irrational x
  · simp [Function.comp_def,dirichlet,splitRat,h,figure_5_1_2.2 x h]
  obtain ⟨q,rfl⟩ := not_not.mp h
  simp only [Function.comp_apply,dirichlet,splitRat,if_neg h]; exact Real.sign_of_pos (figure_5_1_2.1 q).2.1
theorem exercise_7_3_22 : ¬R (Real.sign ∘ popcorn) 0 1 := hint_7_3_22.symm ▸ exercise_7_1_12

abbrev UnboundedWaveDerivative := @example_7_3_2_e
abbrev QuadraticWaveDerivative := @p223_l61
abbrev CornerPrimitive := @example_7_3_7_a
abbrev ZeroPopcornPrimitive := @example_7_3_7_b
abbrev SingleJumpDiscontinuity := @example_7_3_13_a
abbrev FiniteStepDiscontinuities := @p227_l35
abbrev MonotoneNullExceptions := @example_7_3_13_b
abbrev ReciprocalSpikeDiscontinuities := @example_7_3_13_c
abbrev DirichletFullDiscontinuity := @example_7_3_13_d
abbrev PopcornEndpointContinuity := @example_7_3_13_e
abbrev PopcornNoFinitePrimitive := @exercise_7_3_7
abbrev DiscontinuousPostcomposition := @exercise_7_3_22
abbrev ExceptionFreePopcornInterval := @hint_7_3_7
abbrev SignOfPopcornIdentity := @hint_7_3_22

end
end Bartle.RealAnalysis.Chapter07
