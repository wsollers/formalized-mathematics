import Zorich.MathematicalAnalysis1.Chapter06.Quadrature

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set MeasureTheory intervalIntegral
variable {a b c d : ℝ} {f u v w g : ℝ → ℝ}

def JetStep (f u : ℝ → ℝ) (a b : ℝ) :=
  ContinuousOn f (Icc a b) ∧ ContinuousOn u (Icc a b) ∧ ∀ x ∈ Ioo a b, HasDerivAt f (u x) x

lemma JetStep.restrict (D : JetStep f u a b) (l : a ≤ c) (r : d ≤ b) : JetStep f u c d :=
  ⟨D.1.mono (Icc_subset_Icc l r),D.2.1.mono (Icc_subset_Icc l r),
    fun t ht => D.2.2 t ⟨l.trans_lt ht.1,ht.2.trans_le r⟩⟩

lemma kernel_mean (h : a < b) (C : ContinuousOn f (Icc a b)) (G : ContinuousOn g (Icc a b))
    (F K k : ℝ → ℝ) (A : ContinuousOn F (Icc a b)) (B : Continuous k)
    (S : (∀ t ∈ Icc a b, 0 ≤ k t) ∨ (∀ t ∈ Icc a b, k t ≤ 0))
    (D : ∀ t ∈ Ioo a b, HasDerivAt F (f t+g t*k t) t) (U : ∀ t, HasDerivAt K (k t) t) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) = F b-F a-g ξ*(K b-K a) := by
  obtain ⟨y,_,e,H⟩ := theorem_6_2_5 (corollary_6_1_1 h G)
    (corollary_6_1_1 h B.continuousOn) S
  obtain ⟨ξ,p,rfl⟩ := H G
  have M := C.intervalIntegrable_of_Icc (μ := volume) h.le
  have N := (G.mul B.continuousOn).intervalIntegrable_of_Icc (μ := volume) h.le
  simp only [Pi.mul_def] at N
  have E := integral_eq_sub_of_hasDerivAt_of_le h.le A D (M.add N)
  rw [integral_add M N,e,integral_eq_sub_of_hasDerivAt (fun t _ => U t)
    (B.intervalIntegrable a b)] at E
  exact ⟨ξ,p,by linarith⟩

lemma two_halves (h : a < b) (C : ContinuousOn f (Icc a b)) (G : ContinuousOn g (Icc a b))
    (L R : ℝ → ℝ) (k : ℝ)
    (P : ∃ x ∈ Icc a ((a+b)/2), (∫ t in a..((a+b)/2), f t) =
      L ((a+b)/2)-L a-g x*k)
    (Q : ∃ y ∈ Icc ((a+b)/2) b, (∫ t in ((a+b)/2)..b, f t) =
      R b-R ((a+b)/2)-g y*k) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) =
      L ((a+b)/2)-L a+R b-R ((a+b)/2)-g ξ*(2*k) := by
  obtain ⟨x,hx,X⟩ := P
  obtain ⟨y,hy,Y⟩ := Q
  have m : a ≤ (a+b)/2 := by linarith
  have n : (a+b)/2 ≤ b := by linarith
  have H : uIcc x y ⊆ Icc a b := uIcc_subset_Icc
    ⟨hx.1,hx.2.trans n⟩ ⟨m.trans hy.1,hy.2⟩
  obtain ⟨ξ,q,w⟩ := intermediate_value_uIcc (G.mono H)
    (show (g x+g y)/2 ∈ uIcc (g x) (g y) by
      rcases le_total (g x) (g y) with e|e
      · rw [uIcc_of_le e]; constructor <;> linarith
      rw [uIcc_of_ge e]; constructor <;> linarith)
  have E := integral_add_adjacent_intervals
    ((C.mono (Icc_subset_Icc_right n)).intervalIntegrable_of_Icc (μ := volume) m)
    ((C.mono (Icc_subset_Icc_left m)).intervalIntegrable_of_Icc (μ := volume) n)
  exact ⟨ξ,H q,by rw [← E,X,Y,w]; ring⟩

lemma midpoint_half (h : a < b) (D : JetStep f u a b) (E : JetStep u v a b) (z : ℝ) :
    let F := fun t => (t-z)*f t-(t-z)^2/2*u t
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) =
      F b-F a-v ξ*(-(b-z)^3/6-(-(a-z)^3/6)) := by
  intro F
  apply kernel_mean h D.1 E.2.1 F (fun t => -(t-z)^3/6) (fun t => -(t-z)^2/2)
    (by unfold F; have := D.1; have := D.2.1; fun_prop) (by fun_prop)
    (.inr fun t _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  · intro t ht
    have X := (hasDerivAt_id' t).sub_const z
    convert (X.mul (D.2.2 t ht)).sub (((X.pow 2).div_const 2).mul (E.2.2 t ht)) using 1 <;> try rfl
    simp only [Pi.pow_apply] <;> ring
  intro t; convert ((((hasDerivAt_id' t).sub_const z).pow 3).neg.div_const 6) using 1 <;> first | rfl | ring

-- 394:8-19 correction MidpointSecondOrder | The symmetric panel cancels the linear term. The positive quadratic kernel has mass (b−a)³/24.
theorem exercise_6_3_9_c_1_corrected (h : a < b) (D : JetStep f u a b) (E : JetStep u v a b) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) = (b-a)*f ((a+b)/2)+v ξ*(b-a)^3/24 := by
  let m := (a+b)/2
  have l : a < m := by unfold m; linarith
  have r : m < b := by unfold m; linarith
  let F := fun t => (t-a)*f t-(t-a)^2/2*u t
  let G := fun t => (t-b)*f t-(t-b)^2/2*u t
  have A := midpoint_half l (D.restrict le_rfl r.le) (E.restrict le_rfl r.le) a
  have B := midpoint_half r (D.restrict l.le le_rfl) (E.restrict l.le le_rfl) b
  have W : -(b-b)^3/6-(-(m-b)^3/6) = -(m-a)^3/6-(-(a-a)^3/6) := by unfold m; ring
  dsimp only at B
  rw [W] at B
  obtain ⟨ξ,p,Q⟩ := two_halves h D.1 E.2.1 F G _ A B
  exact ⟨ξ,p,by rw [Q]; unfold F G m; ring⟩

-- 394:14-19 exercise TrapezoidRemainder | The positive weight (t−a)(b−t)/2 enters the error with a minus sign.
theorem exercise_6_3_9_c_2 (h : a < b) (D : JetStep f u a b) (E : JetStep u v a b) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) = (b-a)/2*(f a+f b)-v ξ*(b-a)^3/12 := by
  let k := fun t => (t-a)*(b-t)/2
  let K := fun t => (b-a)*(t-a)^2/4-(t-a)^3/6
  let F := fun t => (t-(a+b)/2)*f t+k t*u t
  have C := D.1
  have G := D.2.1
  have J (t) : HasDerivAt K (k t) t := by
    have X := (hasDerivAt_id' t).sub_const a
    convert (((X.pow 2).const_mul (b-a)).div_const 4).sub ((X.pow 3).div_const 6) using 1 <;> try rfl
    unfold k; (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.add_apply]); ring
  have A (t) (ht : t ∈ Ioo a b) : HasDerivAt F (f t+v t*k t) t := by
    have X := hasDerivAt_id' t
    convert ((X.sub_const ((a+b)/2)).mul (D.2.2 t ht)).add
      ((((X.sub_const a).mul (X.const_sub b)).div_const 2).mul (E.2.2 t ht)) using 1 <;> try rfl
    unfold k; (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.add_apply]); ring
  obtain ⟨ξ,q,Z⟩ := kernel_mean h C E.2.1 F K k (by unfold F k; fun_prop)
    (by unfold k; fun_prop) (.inl fun t ht =>
      div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)) (by norm_num)) A J
  exact ⟨ξ,q,by rw [Z]; unfold F k K; ring⟩

def simpsonJet (f u v w : ℝ → ℝ) (z l t : ℝ) :=
  (t-z-l)*f t-((t-z)^2/2-l*(t-z))*u t+
    ((t-z)^3/6-l*(t-z)^2/2)*v t+(l*(t-z)^3/6-(t-z)^4/24)*w t

def simpsonMass (z l t : ℝ) := l*(t-z)^4/24-(t-z)^5/120

lemma simpson_half (h : a < b) (D : JetStep f u a b) (E : JetStep u v a b)
    (G : JetStep v w a b) (H : JetStep w g a b) (z l : ℝ)
    (P : ∀ t ∈ Icc a b, 0 ≤ (t-z)*(4*l-(t-z))) :
    let F := simpsonJet f u v w z l
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) =
      F b-F a-g ξ*(simpsonMass z l b-simpsonMass z l a) := by
  intro F
  let k := fun t => l*(t-z)^3/6-(t-z)^4/24
  have U := D.1
  have V := E.1
  have W := G.1
  have Y := H.1
  apply kernel_mean h U H.2.1 F (simpsonMass z l) k
    (by unfold F simpsonJet; fun_prop) (by unfold k; fun_prop)
    (.inl fun t ht => by unfold k; nlinarith [mul_nonneg (sq_nonneg (t-z)) (P t ht)])
  · intro t ht
    have X := (hasDerivAt_id' t).sub_const z
    have A := ((X.sub_const l).mul (D.2.2 t ht)).sub
      ((((X.pow 2).div_const 2).sub (X.const_mul l)).mul (E.2.2 t ht))
    have B := A.add ((((X.pow 3).div_const 6).sub
      (((X.pow 2).const_mul l).div_const 2)).mul (G.2.2 t ht))
    convert B.add (((((X.pow 3).const_mul l).div_const 6).sub
      ((X.pow 4).div_const 24)).mul (H.2.2 t ht)) using 1 <;> try rfl
    unfold k; (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.add_apply]); ring
  intro t
  have X := (hasDerivAt_id' t).sub_const z
  convert (((X.pow 4).const_mul l).div_const 24).sub ((X.pow 5).div_const 120) using 1 <;> try rfl
  unfold k; (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.add_apply]); ring

-- 394:17-19 exercise SimpsonRemainder | Reflect the quartic weight at mid-panel. The two middle jets cancel except for the value term.
theorem exercise_6_3_9_c_3 (h : a < b) (D : JetStep f u a b) (E : JetStep u v a b)
    (G : JetStep v w a b) (H : JetStep w g a b) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) =
      (b-a)/6*(f a+4*f ((a+b)/2)+f b)-g ξ*(b-a)^5/2880 := by
  let m := (a+b)/2
  let l := (b-a)/6
  have p : a < m := by unfold m; linarith
  have q : m < b := by unfold m; linarith
  have A := simpson_half p (D.restrict le_rfl q.le) (E.restrict le_rfl q.le)
    (G.restrict le_rfl q.le) (H.restrict le_rfl q.le) a l
    (fun t ht => mul_nonneg (sub_nonneg.mpr ht.1) (by unfold l; unfold m at ht; linarith [ht.2]))
  have B := simpson_half q (D.restrict p.le le_rfl) (E.restrict p.le le_rfl)
    (G.restrict p.le le_rfl) (H.restrict p.le le_rfl) b (-l)
    (fun t ht => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2)
      (by unfold l; unfold m at ht; linarith [ht.1]))
  have e : simpsonMass b (-l) b-simpsonMass b (-l) m =
      simpsonMass a l m-simpsonMass a l a := by unfold simpsonMass m l; ring
  dsimp only at B
  rw [e] at B
  obtain ⟨ξ,s,Z⟩ := two_halves h D.1 H.2.1 (simpsonJet f u v w a l)
    (simpsonJet f u v w b (-l)) _ A B
  exact ⟨ξ,s,by rw [Z]; unfold simpsonJet simpsonMass m l; ring⟩

abbrev MidpointSecondOrder := @exercise_6_3_9_c_1_corrected
abbrev TrapezoidRemainder := @exercise_6_3_9_c_2
abbrev SimpsonRemainder := @exercise_6_3_9_c_3
end
end Zorich.MathematicalAnalysis1.Chapter06
