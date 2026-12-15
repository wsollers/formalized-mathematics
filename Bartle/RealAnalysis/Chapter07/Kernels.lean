import Bartle.RealAnalysis.Chapter07.Quadrature

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Set MeasureTheory
variable {a b c u v t L K s h : ℝ} {f g w P Q : ℝ → ℝ} {D : Jet} {n : ℕ}

abbrev Smooth (D : Jet) (n : ℕ) (a b : ℝ) :=
  p196_l03 D n (Icc a b) ∧ ContinuousOn (D n) (Icc a b)
abbrev Band (L K : ℝ) (f : ℝ → ℝ) (a b : ℝ) := ∀ x ∈ Icc a b, L ≤ f x ∧ f x ≤ K
abbrev Encloses (L K z m : ℝ) := L*m ≤ z ∧ z ≤ K*m

theorem smoothZero (A : Smooth D (n+1) a b) : ContinuousOn (D 0) (Icc a b) :=
  fun x i => (A.1 0 (by omega) x i).continuousWithinAt

theorem enclose (l : a < b) (H : Band L K g a b) (p : ∀ x ∈ Icc a b, 0 ≤ w x)
    (U : Relative P (fun x => w x*g x) (Icc a b)) (V : Relative Q w (Icc a b)) :
    Encloses L K (P b-P a) (Q b-Q a) := by
  obtain ⟨x,i,e⟩ := segment ordConnected_Icc
    (fun x i => (U x i).sub ((V x i).const_mul L)) (left_mem_Icc.mpr l.le)
    (right_mem_Icc.mpr l.le) l
  obtain ⟨y,j,r⟩ := segment ordConnected_Icc
    (fun y i => ((V y i).const_mul K).sub (U y i)) (left_mem_Icc.mpr l.le)
    (right_mem_Icc.mpr l.le) l
  simp only [Pi.sub_apply] at e r
  constructor
  · have B := mul_nonneg (mul_nonneg (p x i) (sub_nonneg.mpr (H x i).1)) (sub_nonneg.mpr l.le)
    linarith
  have B := mul_nonneg (mul_nonneg (p y j) (sub_nonneg.mpr (H y j).2)) (sub_nonneg.mpr l.le)
  linarith

theorem trapKernel (l : a < b) (A : Smooth D 2 a b) (H : Band L K (D 2) a b) :
    Encloses L K (tr (D 0) a b-J (D 0) a b) ((b-a)^3/12) := by
  let W x := (x-a)*(b-x)/2
  let B x := (a+b-2*x)/2
  let U x := W x*D 1 x-B x*D 0 x-J (D 0) a x
  let V x := (b-a)*(x-a)^2/4-(x-a)^3/6
  have F := theorem_7_3_6 l (smoothZero A)
  have T : Relative U (fun x => W x*D 2 x) (Icc a b) := by
    intro x i
    have t := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc a b)
    have w := ((t.sub_const a).mul (t.const_sub b)).div_const 2
    have u := ((t.const_mul 2).const_sub (a+b)).div_const 2
    convert ((w.mul (A.1 1 (by decide) _ i)).sub (u.mul (A.1 0 (by decide) _ i))).sub
      (F _ i) using 1 <;> try rfl
    unfold W; simp only [Pi.mul_apply]; ring
  have Q : Relative V W (Icc a b) := by
    intro x _
    have t := (hasDerivAt_id' x).sub_const a
    convert ((((t.pow 2).const_mul (b-a)).div_const 4).sub
      ((t.pow 3).div_const 6)).hasDerivWithinAt using 1 <;> try rfl
    unfold W; norm_num; ring
  have R := enclose l H (fun x i => by
    unfold W; exact div_nonneg (mul_nonneg (sub_nonneg.mpr i.1) (sub_nonneg.mpr i.2)) (by norm_num)) T Q
  convert R using 1
  · simp [tr,U,W,B,J]; ring
  unfold V; ring

theorem midHalf (l : a < b) (A : Smooth D 2 a b) (H : Band L K (D 2) a b) (c : ℝ) :
    let U x := (x-c)^2/2*D 1 x-(x-c)*D 0 x
    Encloses L K (U b-U a+J (D 0) a b) (((b-c)^3-(a-c)^3)/6) := by
  intro U
  have F := theorem_7_3_6 l (smoothZero A)
  have T : Relative (fun x => U x+J (D 0) a x) (fun x => (x-c)^2/2*D 2 x) (Icc a b) := by
    intro x i
    have t := ((hasDerivAt_id' x).sub_const c).hasDerivWithinAt (s := Icc a b)
    convert ((((t.pow 2).div_const 2).mul (A.1 1 (by decide) x i)).sub
      (t.mul (A.1 0 (by decide) x i))).add (F x i) using 1 <;> try rfl
    norm_num; ring
  have Q : Relative (fun x => (x-c)^3/6) (fun x => (x-c)^2/2) (Icc a b) := by
    intro x _
    convert ((((hasDerivAt_id' x).sub_const c).pow 3).div_const 6).hasDerivWithinAt using 1 <;> try rfl
    norm_num; ring
  convert enclose l H (fun x _ => by positivity) T Q using 1
  · simp [J]; ring
  ring

abbrev cubicWeight (h z : ℝ) := h*z^3/18-z^4/24
abbrev cubicMass (h z : ℝ) := h*z^4/72-z^5/120
abbrev flux (D : Jet) (h s z x : ℝ) :=
  cubicWeight h z*D 3 x-s*(h*z^2/6-z^3/6)*D 2 x+
  (h*z/3-z^2/2)*D 1 x-s*(h/3-z)*D 0 x

theorem simpsonHalf (l : a < b) (A : Smooth D 4 a b) (H : Band L K (D 4) a b)
    (z : ℝ → ℝ) (Z : Relative z (fun _ => s) (Icc a b)) (S : s^2 = 1)
    (B : ∀ x ∈ Icc a b, z x ∈ Icc 0 h) :
    Encloses L K (flux D h s (z b) b-flux D h s (z a) a-J (D 0) a b)
      (s*(cubicMass h (z b)-cubicMass h (z a))) := by
  have F := theorem_7_3_6 l (smoothZero A)
  have T : Relative (fun x => flux D h s (z x) x-J (D 0) a x)
      (fun x => cubicWeight h (z x)*D 4 x) (Icc a b) := by
    intro x i
    have t := Z x i
    have d0 := ((((t.pow 3).const_mul h).div_const 18).sub ((t.pow 4).div_const 24))
    have d1 := ((((t.pow 2).const_mul h).div_const 6).sub ((t.pow 3).div_const 6)).const_mul s
    have d2 := ((t.const_mul h).div_const 3).sub ((t.pow 2).div_const 2)
    have d3 := (t.const_sub (h/3)).const_mul s
    convert ((((d0.mul (A.1 3 (by decide) x i)).sub (d1.mul (A.1 2 (by decide) x i))).add
      (d2.mul (A.1 1 (by decide) x i))).sub (d3.mul (A.1 0 (by decide) x i))).sub
        (F x i) using 1 <;> try rfl
    unfold cubicWeight; norm_num
    rcases sq_eq_one_iff.mp S with rfl|rfl <;> ring
  have Q : Relative (fun x => s*cubicMass h (z x)) (fun x => cubicWeight h (z x)) (Icc a b) := by
    intro x i
    have t := Z x i
    convert ((((t.pow 4).const_mul h).div_const 72).sub ((t.pow 5).div_const 120)).const_mul s using 1 <;> try rfl
    unfold cubicWeight; norm_num
    rcases sq_eq_one_iff.mp S with rfl|rfl <;> ring
  have P (x) (i : x ∈ Icc a b) : 0 ≤ cubicWeight h (z x) := by
    obtain ⟨p,q⟩ := B x i
    rw [show cubicWeight h (z x) = z x^3*(4*h-3*z x)/72 by unfold cubicWeight; ring]
    have : 0 ≤ 4*h-3*z x := by linarith
    positivity
  convert enclose l H P T Q using 1
  · simp [J]; ring
  ring

theorem subSmooth (A : Smooth D n a b) (i : Icc u v ⊆ Icc a b) : Smooth D n u v :=
  ⟨fun k p x j => (A.1 k p x (i j)).mono i,A.2.mono i⟩

theorem midKernel (l : a < b) (A : Smooth D 2 a b) (H : Band L K (D 2) a b) :
    Encloses L K (J (D 0) a b-mpanel (D 0) a b) ((b-a)^3/24) := by
  let c := (a+b)/2
  have p : a < c := by unfold c; linarith
  have q : c < b := by unfold c; linarith
  have u := Icc_subset_Icc (le_refl a) q.le
  have v := Icc_subset_Icc p.le (le_refl b)
  have X := midHalf p (subSmooth A u) (fun _ i => H _ (u i)) a
  have Y := midHalf q (subSmooth A v) (fun _ i => H _ (v i)) b
  rw [((theorem_7_2_8 p q).mp (theorem_7_2_6 l (smoothZero A))).2.2]
  dsimp [Encloses,mpanel,c] at *
  exact ⟨by linarith [X.1,Y.1],by linarith [X.2,Y.2]⟩

theorem simpsonKernel (l : a < b) (A : Smooth D 4 a b) (H : Band L K (D 4) a b) :
    Encloses L K (spanel (D 0) a b-J (D 0) a b) ((b-a)^5/2880) := by
  let c := (a+b)/2
  have p : a < c := by unfold c; linarith
  have q : c < b := by unfold c; linarith
  have u := Icc_subset_Icc (le_refl a) q.le
  have v := Icc_subset_Icc p.le (le_refl b)
  have X := simpsonHalf p (subSmooth A u) (fun _ i => H _ (u i)) (fun x => x-a)
    (h := (b-a)/2) (s := 1) (fun x _ => ((hasDerivAt_id' x).sub_const a).hasDerivWithinAt)
    (by norm_num) (by intro x i; unfold c at i; constructor <;> linarith [i.1,i.2])
  have Y := simpsonHalf q (subSmooth A v) (fun _ i => H _ (v i)) (fun x => b-x)
    (h := (b-a)/2) (s := -1) (fun x _ => ((hasDerivAt_id' x).const_sub b).hasDerivWithinAt)
    (by norm_num) (by intro x i; unfold c at i; constructor <;> linarith [i.1,i.2])
  rw [((theorem_7_2_8 p q).mp (theorem_7_2_6 l (smoothZero A))).2.2]
  dsimp [Encloses,spanel,c,flux,cubicWeight,cubicMass] at *
  exact ⟨by linarith [X.1,Y.1],by linarith [X.2,Y.2]⟩

theorem collectErrors (l : a < b) (p : 0 < n) (r : R f a b)
    {T : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} (H : ∀ u v, a ≤ u → u < v → v ≤ b →
      Encloses L K (s*(T u v-J f u v)) (μ (v-u))) :
    Encloses L K (s*(combine T a b n-J f a b)) (n*μ (pitch a b n)) := by
  have B (i) (h : i ∈ Finset.range n) :
      Encloses L K (s*(T (node a b n i) (node a b n (i+1))-
        J f (node a b n i) (node a b n (i+1)))) (μ (pitch a b n)) := by
    obtain ⟨x,y,z⟩ := grid l p (Finset.mem_range.mp h)
    have W := H _ _ x y z
    rw [nodeWidth] at W
    exact W
  rw [← gridIntegral l p r,combine,combine,← Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · simpa [mul_left_comm,mul_assoc] using Finset.sum_le_sum (fun i h => (B i h).1)
  simpa [mul_left_comm,mul_assoc] using Finset.sum_le_sum (fun i h => (B i h).2)

theorem realize (l : a < b) (C : ContinuousOn f (Icc a b)) (p : 0 < h)
    (H : ∀ L K, Band L K f a b → Encloses L K s h) : ∃ c ∈ Icc a b, s = h*f c := by
  have T := isCompact_Icc.image_of_continuousOn C
  have A := H (sInf (f '' Icc a b)) (sSup (f '' Icc a b)) fun x i =>
    ⟨csInf_le T.bddBelow (mem_image_of_mem f i),le_csSup T.bddAbove (mem_image_of_mem f i)⟩
  obtain ⟨c,i,e⟩ := corollary_5_3_8 l.le C (k := s/h)
    ⟨(le_div_iff₀ p).mpr A.1,(div_le_iff₀ p).mpr A.2⟩
  exact ⟨c,i,by rw [mul_comm]; exact (div_eq_iff p.ne').mp e.symm⟩

theorem theorem_7_4_3 (l : a < b) (p : 0 < n) (A : Smooth D 2 a b) :
    ∃ c ∈ Icc a b, trap (D 0) a b n-J (D 0) a b = (b-a)*pitch a b n^2/12*D 2 c := by
  apply realize l A.2 (by unfold pitch; have := sub_pos.mpr l; positivity)
  intro L K H
  have R := collectErrors l p (theorem_7_2_6 l (smoothZero A)) (T := tr (D 0)) (s := 1)
    (μ := fun h => h^3/12) (L := L) (K := K) (fun u v x y z => by
      rw [one_mul]; exact trapKernel y (subSmooth A (Icc_subset_Icc x z))
        (fun _ i => H _ (Icc_subset_Icc x z i)))
  rw [one_mul,← trapCells _ _ _ p,show (n:ℝ)*(pitch a b n^3/12) = (b-a)*pitch a b n^2/12 by
    unfold pitch; field_simp <;> ring] at R
  exact R

theorem theorem_7_4_6 (l : a < b) (p : 0 < n) (A : Smooth D 2 a b) :
    ∃ c ∈ Icc a b, J (D 0) a b-midpointRule (D 0) a b n = (b-a)*pitch a b n^2/24*D 2 c := by
  apply realize l A.2 (by unfold pitch; have := sub_pos.mpr l; positivity)
  intro L K H
  have R := collectErrors l p (theorem_7_2_6 l (smoothZero A)) (T := mpanel (D 0)) (s := -1)
    (μ := fun h => h^3/24) (L := L) (K := K) (fun u v x y z => by
      rw [neg_one_mul,neg_sub]; exact midKernel y (subSmooth A (Icc_subset_Icc x z))
        (fun _ i => H _ (Icc_subset_Icc x z i)))
  rw [neg_one_mul,neg_sub,← midCells,show (n:ℝ)*(pitch a b n^3/24) = (b-a)*pitch a b n^2/24 by
    unfold pitch; field_simp <;> ring] at R
  exact R

theorem theorem_7_4_8 (l : a < b) (p : 0 < n) (e : Even n) (A : Smooth D 4 a b) :
    ∃ c ∈ Icc a b, simpson (D 0) a b n-J (D 0) a b = (b-a)*pitch a b n^4/180*D 4 c := by
  obtain ⟨m,rfl⟩ := e
  have q : 0 < (m+m)/2 := by omega
  apply realize l A.2 (by unfold pitch; have := sub_pos.mpr l; positivity)
  intro L K H
  have R := collectErrors l q (theorem_7_2_6 l (smoothZero A)) (T := spanel (D 0)) (s := 1)
    (μ := fun h => h^5/2880) (L := L) (K := K) (fun u v x y z => by
      rw [one_mul]; exact simpsonKernel y (subSmooth A (Icc_subset_Icc x z))
        (fun _ i => H _ (Icc_subset_Icc x z i)))
  rw [one_mul,show (↑((m+m)/2:ℕ):ℝ)*(pitch a b ((m+m)/2)^5/2880) =
      (b-a)*pitch a b (m+m)^4/180 by
    rw [show (m+m)/2 = m by omega]; unfold pitch; push_cast
    have : 0 < m := by omega
    field_simp <;> ring] at R
  exact R

abbrev TrapezoidCurvatureWitness := @theorem_7_4_3
abbrev MidpointCurvatureWitness := @theorem_7_4_6
abbrev SimpsonDerivativeWitness := @theorem_7_4_8

end
end Bartle.RealAnalysis.Chapter07
