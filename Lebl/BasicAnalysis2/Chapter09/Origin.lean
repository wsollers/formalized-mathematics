import Lebl.BasicAnalysis2.Chapter09.Cusps

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Real Chapter08
open scoped Topology

-- On the level x² + d³ y = d⁶, reciprocal time is close to 1/d.
private theorem reciprocalBand {u q s c : ℝ} (p : 0 < u) (b : u < 1/100)
    (h : 0 < q) (k : s^2+c^2 = 1)
    (e : q^6*s^2+q^3*(c-3*u*s)^2 = 1) : |1-q| < 4/3*u := by
  have a : |9*u*s^2-6*s*c| ≤ 31/10 := by
    have w := mul_le_mul_of_nonneg_left (show s^2 ≤ 1 by nlinarith [sq_nonneg c]) p.le
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s-c),sq_nonneg (s+c),mul_nonneg p.le (sq_nonneg s)]
  have v : |1-q^3| ≤ q^3*u*(31/10) := by
    have eq : (1-q^3)*(1+q^3*s^2) = q^3*u*(9*u*s^2-6*s*c) := by
      linear_combination -e + q^3*k
    calc
      _ ≤ |1-q^3| * (1+q^3*s^2) :=
        le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (by positivity))
      _ = q^3*u*|9*u*s^2-6*s*c| := by
        rw [← abs_of_pos (show 0 < 1+q^3*s^2 by positivity),← abs_mul,eq,
          abs_mul (q^3*u),abs_of_pos (show 0 < q^3*u by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
  have r : q < 11/10 := by
    by_contra! l
    have w : (11/10:ℝ)^3 ≤ q^3 := by gcongr
    linarith [(abs_le.mp v).1,mul_lt_mul_of_pos_left b (pow_pos h 3)]
  have m : |1-q| * (3*q) ≤ q^3*u*(31/10) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 3*q ≤ 1+q+q^2 by nlinarith [sq_nonneg (1-q)]) (abs_nonneg _))
    rw [← abs_of_pos (show 0 < 1+q+q^2 by positivity),← abs_mul,
      show (1-q)*(1+q+q^2) = 1-q^3 by ring]
    exact v
  refine lt_of_mul_lt_mul_right (m.trans_lt ?_) (by positivity)
  have w : q^2 < (11/10:ℝ)^2 := by gcongr
  have z := mul_pos h p
  linarith [mul_lt_mul_of_pos_right w z]

private def level (D : ℝ) (z : E 2) := z 0^2+D*z 1

private theorem levelDirection {Q u : ℝ} (h : 0 < Q) (z : cos Q = 0)
    (p : 0 < u) (b : u < 1/100) (e : level (Q⁻¹^3) (cusps u) = (Q⁻¹^3)^2) :
    0 < sin Q*cusps u 0 ∧ cos (4/3)*|cusps u 1| ≤ 5*|cusps u 0| := by
  have k : (u*Q)^6*sin u⁻¹^2 + (u*Q)^3*(cos u⁻¹-3*u*sin u⁻¹)^2 = 1 := by
    change (u^3*sin u⁻¹)^2+Q⁻¹^3*(u*(3*u^2*sin u⁻¹-u*cos u⁻¹)^2) = _ at e
    field_simp at e
    simp only [one_div] at e
    linarith
  have l : |u⁻¹-Q| < 4/3 := by
    refine lt_of_mul_lt_mul_right ?_ p.le
    rw [show |u⁻¹-Q| * u = |(u⁻¹-Q)*u| by rw [abs_mul,abs_of_pos p],
      show (u⁻¹-Q)*u = 1-u*Q by field_simp <;> ring]
    exact reciprocalBand p b (by positivity) (sin_sq_add_cos_sq _) k
  have w : cos (4/3) ≤ sin Q*sin u⁻¹ := by
    have g := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three] : 4/3 ≤ π) l.le
    rwa [cos_abs,cos_sub,z,mul_zero,zero_add,mul_comm] at g
  have d : 0 < cos (4/3) := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  have X : u^3*cos (4/3) ≤ |cusps u 0| := by
    have t := w.trans (le_abs_self _)
    rw [abs_mul] at t
    have g := t.trans (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
    change _ ≤ |u^3*sin u⁻¹|
    rw [abs_mul,abs_of_pos (pow_pos p 3)]
    exact mul_le_mul_of_nonneg_left g (pow_pos p 3).le
  have Y : |cusps u 1| ≤ 4*u^3 := by
    have r : |cos u⁻¹-3*u*sin u⁻¹| ≤ 2 := by
      obtain ⟨c₁,c₂⟩ := abs_le.mp (abs_cos_le_one u⁻¹)
      obtain ⟨s₁,s₂⟩ := abs_le.mp (abs_sin_le_one u⁻¹)
      rw [abs_le]; constructor <;> nlinarith
    have s : (cos u⁻¹-3*u*sin u⁻¹)^2 ≤ 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (cos u⁻¹-3*u*sin u⁻¹)]
    change |u*(3*u^2*sin u⁻¹-u*cos u⁻¹)^2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left s (pow_pos p 3).le]
  constructor
  · change 0 < sin Q*(u^3*sin u⁻¹)
    rw [mul_left_comm]
    exact mul_pos (pow_pos p 3) (d.trans_le w)
  linarith [mul_le_mul_of_nonneg_left Y d.le,abs_nonneg (cusps u 0)]

private theorem smallLevel {x : E 2} (n : x ≠ 0) (y : 0 ≤ x 1) (v : ℝ) :
    ∃ Q > 0, cos Q = 0 ∧ v*sin Q ≤ 0 ∧ (Q⁻¹^3)^2 < level (Q⁻¹^3) x := by
  have t : ∃ ε > 0, ∀ D, 0 < D → D < ε → D^2 < level D x := by
    by_cases e : x 0 = 0
    · have f : x 1 ≠ 0 := fun a => n (by ext i; fin_cases i; exact e; exact a)
      refine ⟨x 1,y.lt_of_ne f.symm,fun D p l => ?_⟩
      unfold level; nlinarith
    refine ⟨min 1 (x 0^2),by positivity,fun D p l => ?_⟩
    obtain ⟨a,b⟩ := lt_min_iff.mp l
    unfold level; nlinarith [mul_nonneg p.le y]
  obtain ⟨ε,p,w⟩ := t
  let θ := if 0 ≤ v then -(π/2) else π/2
  obtain ⟨j,h⟩ := exists_nat_gt ((1+ε⁻¹-θ)/(2*π))
  let Q := θ+j*(2*π)
  have l : 1+ε⁻¹ < Q := by unfold Q; linarith [(div_lt_iff₀ two_pi_pos).mp h]
  have q : 1 < Q := by linarith [inv_pos.mpr p]
  have b : 0 < Q := zero_lt_one.trans q
  refine ⟨Q,b,?_,?_,w _ (by positivity) ?_⟩
  · unfold Q; rw [cos_add_nat_mul_two_pi]; unfold θ; split <;> simp
  · unfold Q; rw [sin_add_nat_mul_two_pi]; unfold θ; split <;> simp <;> linarith
  have i : Q⁻¹ < ε := by
    simpa using (inv_lt_inv₀ b (inv_pos.mpr p)).mpr (by linarith : ε⁻¹ < Q)
  have u := inv_lt_one_of_one_lt₀ q
  exact (pow_le_of_le_one (inv_pos.mpr b).le u.le (by decide : (3:ℕ) ≠ 0)).trans_lt i

private theorem rightStop {a b : ℝ} {γ : ℝ → E 2} {v : E 2} (l : a < b)
    (C : ContinuousOn γ (Icc a b)) (M : MapsTo γ (Icc a b) (Trace cusps 0 1))
    (e : γ a = 0) (D : HasDerivWithinAt γ v (Icc a b) a) : v = 0 := by
  by_contra n
  let G := fun x : E 2 => 0 < v 0*x 0 ∨ 5*|x 0| < cos (4/3)*|x 1|
  have g : G v := by
    by_cases z : v 0 = 0
    · have m : v 1 ≠ 0 := fun h => n (by ext i; fin_cases i; exact z; exact h)
      have d : 0 < cos (4/3) := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
      exact .inr (by rw [z,abs_zero,mul_zero]; exact mul_pos d (abs_pos.mpr m))
    exact .inl (mul_self_pos.mpr z)
  have O : IsOpen {x | G x} :=
    (isOpen_lt continuous_const (continuous_const.mul (coord 0).continuous)).union
      (isOpen_lt (continuous_const.mul (coord 0).continuous.abs)
        (continuous_const.mul (coord 1).continuous.abs))
  have K : IsClosed (Trace cusps (1/100) 1) := (isCompact_Icc.image
    (continuous_iff_continuousAt.mpr fun t => (exercise_9_2_15_a.1 t).continuousAt)).isClosed
  have B : γ a ∉ Trace cusps (1/100) 1 := by
    rw [e]
    rintro ⟨u,hu,f⟩
    have p : 0 < u := by linarith [hu.1]
    have X : u^3*sin u⁻¹ = 0 := congrArg (fun z : E 2 => z 0) f
    have Y : u*(3*u^2*sin u⁻¹-u*cos u⁻¹)^2 = 0 := congrArg (fun z : E 2 => z 1) f
    have s := (mul_eq_zero.mp X).resolve_left (pow_pos p 3).ne'
    have c : cos u⁻¹ = 0 := by simpa [s,p.ne'] using Y
    simpa [s,c] using sin_sq_add_cos_sq u⁻¹
  have A : ∀ᶠ t in 𝓝[Icc a b \ {a}] a, G (γ t) ∧ γ t ∉ Trace cusps (1/100) 1 := by
    filter_upwards [self_mem_nhdsWithin,(hasDerivWithinAt_iff_tendsto_slope.mp D).eventually
      (O.eventually_mem g),((C a (left_mem_Icc.mpr l.le)).tendsto.mono_left
        (nhdsWithin_mono _ sdiff_subset)).eventually (K.isOpen_compl.eventually_mem B)] with t ht h k
    have p : 0 < (t-a)⁻¹ := inv_pos.mpr (sub_pos.mpr (ht.1.1.lt_of_ne (Ne.symm ht.2)))
    refine ⟨?_,k⟩
    change G (slope γ a t) at h
    simp only [slope_def_module,e,sub_zero,G,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos p] at h
    rcases h with h|h
    · rw [mul_left_comm] at h
      exact .inl (pos_of_mul_pos_right h p.le)
    rw [mul_left_comm,mul_left_comm (cos (4/3))] at h
    exact .inr (lt_of_mul_lt_mul_left h p.le)
  obtain ⟨r,p,H⟩ := Metric.mem_nhdsWithin_iff.mp A
  let z := min b (a+r/2)
  have i : a < z := lt_min l (by linarith)
  have j : z ≤ b := min_le_left ..
  have L (t) (ht : t ∈ Ioc a z) : G (γ t) ∧ γ t ∉ Trace cusps (1/100) 1 :=
    H ⟨by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2,show z ≤ a+r/2 from min_le_right ..],⟨ht.1.le,ht.2.trans j⟩,ht.1.ne'⟩
  have N : γ z ≠ 0 := by
    intro f
    have v := (L z ⟨i,le_rfl⟩).1
    simp [G,f] at v
  have Y : 0 ≤ γ z 1 := by
    obtain ⟨u,hu,m⟩ := M (show z ∈ Icc a b from ⟨i.le,j⟩)
    rw [← m]; exact mul_nonneg hu.1 (sq_nonneg _)
  obtain ⟨Q,q,s,m,w⟩ := smallLevel N Y (v 0)
  have J : ContinuousOn (level (Q⁻¹^3) ∘ γ) (Icc a z) :=
    (show Continuous (level (Q⁻¹^3)) by unfold level; fun_prop).comp_continuousOn
      (C.mono (Icc_subset_Icc_right j))
  obtain ⟨t,ht,F⟩ := intermediate_value_Ioo i.le J
    (show (Q⁻¹^3)^2 ∈ Ioo _ _ from ⟨by simp [e,level] <;> positivity,w⟩)
  obtain ⟨P,R⟩ := L t (Ioo_subset_Ioc_self ht)
  obtain ⟨u,hu,U⟩ := M (show t ∈ Icc a b from ⟨ht.1.le,ht.2.le.trans j⟩)
  change level (Q⁻¹^3) (γ t) = _ at F
  rw [← U] at F P R
  have f : 0 < u := hu.1.lt_of_ne (fun h => by simp [← h,exercise_9_2_15_a.2.2,G] at P)
  obtain ⟨X,Y⟩ := levelDirection q s f (lt_of_not_ge fun h => R ⟨u,⟨h,hu.2⟩,rfl⟩) F
  rcases P with P|P
  · exact (mul_pos P X).not_ge (by
      rw [show v 0*cusps u 0*(sin Q*cusps u 0) = (v 0*sin Q)*cusps u 0^2 by ring]
      exact mul_nonpos_of_nonpos_of_nonneg m (sq_nonneg _))
  exact Y.not_gt P

theorem p082_l76 {a b t : ℝ} {γ : ℝ → E 2} {v : E 2} (p : a < b)
    (C : ContinuousOn γ (Icc a b)) (M : MapsTo γ (Icc a b) (Trace cusps 0 1))
    (ht : t ∈ Icc a b) (e : γ t = 0) (D : HasDerivWithinAt γ v (Icc a b) t) : v = 0 := by
  rcases ht.2.eq_or_lt with j|h
  · subst t
    have m : MapsTo (fun x : ℝ => -x) (Icc (-b) (-a)) (Icc a b) :=
      fun _ hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have d := D.scomp_of_eq (-b) ((hasDerivAt_id' (-b)).neg.hasDerivWithinAt) m (by simp)
    simpa using rightStop (neg_lt_neg p) (C.comp (by fun_prop) m) (M.comp m)
      (by simpa using e) d
  have l := Icc_subset_Icc_left (b := b) ht.1
  exact rightStop h (C.mono l) (fun _ hx => M (l hx)) e (D.mono l)
abbrev OriginForcesRest := @p082_l76 -- 82:76-77 Nested parabolic levels force alternating horizontal excursions even for a new traversal. No nonzero relative tangent survives at an origin visit.

end Lebl.BasicAnalysis2.Chapter09
