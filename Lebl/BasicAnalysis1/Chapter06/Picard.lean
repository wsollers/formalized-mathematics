import Lebl.BasicAnalysis1.Chapter06.Equations

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter04 Chapter05
open scoped Topology

abbrev win (c h : ℝ) := Icc (c-h) (c+h)
theorem p247_l69 (a b : ℝ) : interior (Icc a b) = Ioo a b := interior_Icc
abbrev ClosedIntervalInterior := p247_l69
def p247_l59 (r M L : ℝ) := min r (r/(M+L*r))
abbrev GuaranteedRadius := p247_l59
def p248_l110 (r M L : ℝ) := L*r/(M+L*r)
abbrev ContractionRatio := p248_l110

structure PicardBox (F : Law) (J : Set ℝ) (c y r M L : ℝ) : Prop where
  radius : 0 < r
  bound : 0 < M
  lip : 0 ≤ L
  incl : win y r ⊆ J
  cont : ContinuousOn F (win c r ×ˢ J)
  size : ∀ p ∈ win c r ×ˢ J, |F p| ≤ M
  slope : Vertical F (win c r) J L

variable {F : Law} {J : Set ℝ} {c y r M L a b d e h x : ℝ} {f g : ℝ → ℝ}

theorem winIff : x ∈ win c h ↔ |x-c| ≤ h := by
  rw [win,mem_Icc,abs_le]; constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith
theorem winCenter (c : ℝ) (p : 0 ≤ h) : c ∈ win c h := by simpa [winIff] using p
theorem winSub (c : ℝ) (p : h ≤ r) : win c h ⊆ win c r :=
  fun _ hx => winIff.mpr ((winIff.mp hx).trans p)

theorem p247_l58 (i : c ∈ Ioo a b) (j : y ∈ Ioo d e) :
    ∃ r : ℝ, 0 < r ∧ win c r ⊆ Icc a b ∧ win y r ⊆ Icc d e := by
  let r := min (min (c-a) (b-c)) (min (y-d) (e-y))
  have u : 0 < r := lt_min (lt_min (sub_pos.mpr i.1) (sub_pos.mpr i.2))
    (lt_min (sub_pos.mpr j.1) (sub_pos.mpr j.2))
  obtain ⟨⟨p,q⟩,s,t⟩ := (show (r ≤ c-a ∧ r ≤ b-c) ∧ r ≤ y-d ∧ r ≤ e-y by
    simpa only [le_min_iff] using (le_refl r : r ≤ min (min (c-a) (b-c)) (min (y-d) (e-y))))
  exact ⟨r,u,Icc_subset_Icc (by linarith) (by linarith),Icc_subset_Icc (by linarith) (by linarith)⟩
abbrev CommonInteriorRadius := @p247_l58

theorem p247_l66 (i : 0 < r) (j : 0 < M) (k : 0 ≤ L) :
    0 < GuaranteedRadius r M L ∧ GuaranteedRadius r M L ≤ r ∧
    M*GuaranteedRadius r M L ≤ r ∧ L*GuaranteedRadius r M L ≤ ContractionRatio r M L ∧
    0 ≤ ContractionRatio r M L ∧ ContractionRatio r M L < 1 := by
  have p := add_pos_of_pos_of_nonneg j (mul_nonneg k i.le)
  have w : GuaranteedRadius r M L ≤ r/(M+L*r) := min_le_right ..
  refine ⟨lt_min i (div_pos i p),min_le_left ..,?_,?_,div_nonneg (by positivity) p.le,
    (div_lt_iff₀ p).mpr (by linarith)⟩
  · apply (mul_le_mul_of_nonneg_left w j.le).trans
    rw [← mul_div_assoc,div_le_iff₀ p]
    nlinarith [mul_nonneg k (sq_nonneg r)]
  · simpa [ContractionRatio,p248_l110,mul_div_assoc] using mul_le_mul_of_nonneg_left w k
abbrev PicardRadiusEstimates := @p247_l66

section Construction
local notation "W" => win c (GuaranteedRadius r M L)
local notation "P" => Picard F c y
local notation "q" => ContractionRatio r M L
variable (B : PicardBox F J c y r M L)
include B

theorem PicardBox.center : c ∈ W := winCenter _ (p247_l66 B.radius B.bound B.lip).1.le
theorem PicardBox.sub : W ⊆ win c r := winSub _ (p247_l66 B.radius B.bound B.lip).2.1
theorem PicardBox.restrict : ContinuousOn F (W ×ˢ J) :=
  B.cont.mono fun _ i => ⟨B.sub i.1,i.2⟩
theorem PicardBox.qRange : 0 ≤ q ∧ q < 1 := (p247_l66 B.radius B.bound B.lip).2.2.2.2

theorem p248_l11 (k : ContinuousOn f W) (m : MapsTo f W J) :
    ContinuousOn (advance F c y f) W ∧ ∀ x ∈ W,
      |advance F c y f x-y| ≤ M*|x-c| ∧ |advance F c y f x-y| ≤ r := by
  have t := stepD B.center B.restrict k m (y := y)
  refine ⟨HasDerivWithinAt.continuousOn t,fun x hx => ?_⟩
  have i := derivativeControl ordConnected_Icc t B.bound.le
    (fun z hz => B.size (z,f z) ⟨B.sub hz,m hz⟩) x hx c B.center
  rw [stepAnchor] at i
  exact ⟨i,i.trans ((mul_le_mul_of_nonneg_left (winIff.mp hx) B.bound.le).trans
    (p247_l66 B.radius B.bound B.lip).2.2.1)⟩
abbrev InvariantRectangleStep := @p248_l11

theorem p248_l31 (n : ℕ) : ContinuousOn (P n) W ∧ MapsTo (P n) W (win y r) := by
  induction n with
  | zero => exact ⟨continuousOn_const,fun _ _ => winCenter y B.radius.le⟩
  | succ n ih =>
    have k := p248_l11 B ih.1 (fun _ i => B.incl (ih.2 i))
    exact ⟨k.1,fun _ i => winIff.mpr (k.2 _ i).2⟩
abbrev PicardIteratesStayInside := @p248_l31

theorem PicardBox.maps (n : ℕ) : MapsTo (P n) W J := fun _ i => B.incl ((p248_l31 B n).2 i)
theorem PicardBox.bounded (n : ℕ) : Bound W (P n) :=
  boundRI (lemma_5_2_7 (B.center.1.trans B.center.2) (p248_l31 B n).1)

theorem p248_l37 (i : MapsTo f W J) (j : MapsTo g W J) (u : Bound W f) (v : Bound W g)
    (hx : x ∈ W) : |along F f x-along F g x| ≤ L*|f x-g x| ∧
      |along F f x-along F g x| ≤ L*supN W (fun t => f t-g t) := by
  have w := B.slope _ (B.sub hx) _ (i hx) _ (j hx)
  exact ⟨w,w.trans (mul_le_mul_of_nonneg_left (leNorm (u.sub v) hx) B.lip)⟩
abbrev LipschitzAlongTwoGraphs := @p248_l37

theorem p248_l62 (k : ContinuousOn f W) (l : ContinuousOn g W)
    (i : MapsTo f W J) (j : MapsTo g W J) (hx : x ∈ W) :
    |advance F c y f x-advance F c y g x| ≤ L*supN W (fun t => f t-g t)*|x-c| ∧
    |advance F c y f x-advance F c y g x| ≤ q*supN W (fun t => f t-g t) := by
  have u := boundRI (lemma_5_2_7 (B.center.1.trans B.center.2) k)
  have v := boundRI (lemma_5_2_7 (B.center.1.trans B.center.2) l)
  have p := normNonneg (u.sub v)
  have t := derivativeControl ordConnected_Icc
    (f := fun x => advance F c y f x-advance F c y g x)
    (g := fun x => along F f x-along F g x)
    (fun x hx => (stepD B.center B.restrict k i x hx).sub (stepD B.center B.restrict l j x hx))
    (mul_nonneg B.lip p) (fun _ h => (p248_l37 B i j u v h).2) x hx c B.center
  rw [stepAnchor,stepAnchor,sub_self,sub_zero] at t
  refine ⟨t,t.trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (winIff.mp hx) B.lip).trans
    (p247_l66 B.radius B.bound B.lip).2.2.2.1) p
abbrev PicardOperatorContracts := @p248_l62

theorem p248_l113 (m n : ℕ) :
    supN W (fun x => P (m+1) x-P (n+1) x) ≤ q*supN W (fun x => P m x-P n x) :=
  normLe (mul_nonneg B.qRange.1 (normNonneg ((B.bounded m).sub (B.bounded n))))
    fun _ hx => (p248_l62 B (p248_l31 B m).1 (p248_l31 B n).1 (B.maps m) (B.maps n) hx).2
abbrev SuccessorNormEstimate := @p248_l113

theorem p248_l116 (m n : ℕ) :
    supN W (fun x => P (m+n) x-P n x) ≤ q^n*supN W (fun x => P m x-P 0 x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (p248_l113 B (m+n) n).trans (mul_le_mul_of_nonneg_left ih B.qRange.1)
abbrev IteratedNormEstimate := @p248_l116

theorem p248_l131 (m n : ℕ) (i : n ≤ m) : supN W (fun x => P m x-P n x) ≤ q^n*r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le i
  rw [add_comm n k]
  exact (p248_l116 B k n).trans (mul_le_mul_of_nonneg_left
    (normLe B.radius.le fun _ hx => winIff.mp ((p248_l31 B k).2 hx)) (pow_nonneg B.qRange.1 n))
abbrev GeometricIterateTail := @p248_l131

theorem p248_l132 : definition_6_1_12 P W := by
  have t : Lim (fun n : ℕ => q^n*r) 0 := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |q| < 1 by rw [abs_of_nonneg B.qRange.1]; exact B.qRange.2)).mul_const r
  intro ε p
  obtain ⟨N,w⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds p))
  refine ⟨N,fun m hm n hn => ?_⟩
  rcases le_total n m with i|i
  · exact (p248_l131 B m n i).trans_lt (w n hn)
  · refine lt_of_le_of_lt (normLe (mul_nonneg (pow_nonneg B.qRange.1 m) B.radius.le) ?_) (w m hm)
    intro x hx
    rw [abs_sub_comm]
    exact (leNorm ((B.bounded n).sub (B.bounded m)) hx).trans (p248_l131 B n m i)
abbrev PicardCauchy := @p248_l132

theorem p248_l136 : ∃ f, UC P f W ∧ ContinuousOn f W ∧ MapsTo f W (win y r) := by
  obtain ⟨f,t⟩ := (proposition_6_1_13 B.bounded).mp (p248_l132 B)
  exact ⟨f,t,theorem_6_2_2 (fun n => (p248_l31 B n).1) t,fun x hx =>
    isClosed_Icc.mem_of_tendsto (t.tendsto_at hx)
      (Eventually.of_forall fun n => (p248_l31 B n).2 hx)⟩
abbrev ClosedRangePicardLimit := @p248_l136

theorem p249_l08 (t : UC P f W) (m : MapsTo f W J) :
    UC (fun n => along F (P n)) (along F f) W := by
  obtain ⟨b,z⟩ := (proposition_6_1_10 B.bounded).mp t
  have l : Lim (fun n => L*supN W (fun x => P n x-f x)) 0 := by simpa using z.const_mul L
  exact uniformMajorant l (fun n _ hx => (p248_l37 B (B.maps n) m (B.bounded n) b hx).2)
abbrev ConvergenceAlongPicardIterates := @p249_l08

theorem p249_l25 (t : UC P f W) (m : MapsTo f W J) (i : ContinuousOn f W) :
    EqOn f (advance F c y f) W := by
  intro x hx
  have z := p249_l08 B t m
  have w := p240_l15 ordConnected_Icc z
    (fun n => exercise_6_3_1 B.restrict (p248_l31 B n).1 (B.maps n)) B.center hx
  exact tendsto_nhds_unique ((shiftUniform t).tendsto_at hx) (w.const_add y)
abbrev IntegralFixedPoint := @p249_l25

theorem p249_l62 (u : Solves F W J c y f) (v : Solves F W J c y g) : EqOn f g W := by
  have k := HasDerivWithinAt.continuousOn u.2.2
  have l := HasDerivWithinAt.continuousOn v.2.2
  have b := (boundRI (lemma_5_2_7 (B.center.1.trans B.center.2) k)).sub
    (boundRI (lemma_5_2_7 (B.center.1.trans B.center.2) l))
  have w : supN W (fun t => f t-g t) ≤ q*supN W (fun t => f t-g t) := by
    refine normLe (mul_nonneg B.qRange.1 (normNonneg b)) fun x hx => ?_
    have t := (p248_l62 B k l u.1 v.1 hx).2
    rw [← p247_l36 ordConnected_Icc B.center B.restrict u hx,
        ← p247_l36 ordConnected_Icc B.center B.restrict v hx] at t
    exact t
  have z : supN W (fun t => f t-g t) ≤ 0 := by
    by_contra! p
    exact (not_lt.mpr w) (mul_lt_of_lt_one_left p B.qRange.2)
  exact fun _ hx => sub_eq_zero.mp (abs_nonpos_iff.mp ((leNorm b hx).trans z))
abbrev PicardUniqueness := @p249_l62

theorem p249_l131 : ∃ f, UC P f W ∧ Solves F W J c y f ∧
    ∀ g, Solves F W J c y g → EqOn f g W := by
  obtain ⟨f,t,i,j⟩ := p248_l136 B
  have m : MapsTo f W J := fun _ hx => B.incl (j hx)
  have s := p249_l59 B.center B.restrict i m (p249_l25 B t m i)
  exact ⟨f,t,s,fun _ => p249_l62 B s⟩
abbrev PicardApproximation := @p249_l131

end Construction

theorem theorem_6_3_2 (i : c ∈ Ioo a b) (j : y ∈ Ioo d e)
    (k : ContinuousOn F (Icc a b ×ˢ Icc d e)) (w : ∃ L, Vertical F (Icc a b) (Icc d e) L) :
    ∃ h : ℝ, 0 < h ∧ win c h ⊆ Icc a b ∧ UniqueIVP F (win c h) (Icc d e) c y := by
  obtain ⟨r,p,u,v⟩ := p247_l58 i j
  obtain ⟨M,l,m⟩ := exercise_6_3_2 k
  obtain ⟨L,t⟩ := w
  have B : PicardBox F (Icc d e) c y r M |L| :=
    ⟨p,l,abs_nonneg _,v,k.mono (fun _ h => ⟨u h.1,h.2⟩),fun _ h => m _ ⟨u h.1,h.2⟩,
      fun _ hx _ hz _ hs => (t _ (u hx) _ hz _ hs).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))⟩
  obtain ⟨f,_,s,z⟩ := p249_l131 B
  exact ⟨_,(p247_l66 p l (abs_nonneg L)).1,B.sub.trans u,f,s,z⟩
abbrev PicardExistenceAndUniqueness := @theorem_6_3_2

theorem exercise_6_3_3 (i : c ∈ Ioo a b) (j : y ∈ Ioo d e)
    (k : ContinuousOn F (Icc a b ×ˢ Icc d e)) (w : ∃ L, Vertical F (Icc a b) (Icc d e) L) :
    ∃ h : ℝ, 0 < h ∧ win c h ⊆ Icc a b ∧ ∃ f, UC (Picard F c y) f (win c h) ∧
      Solves F (win c h) (Icc d e) c y f ∧
      ∀ g, Solves F (win c h) (Icc d e) c y g → EqOn f g (win c h) := by
  obtain ⟨r,p,u,v⟩ := p247_l58 i j
  obtain ⟨M,l,m⟩ := exercise_6_3_2 k
  obtain ⟨L,t⟩ := w
  have B : PicardBox F (Icc d e) c y r M |L| :=
    ⟨p,l,abs_nonneg _,v,k.mono (fun _ h => ⟨u h.1,h.2⟩),fun _ h => m _ ⟨u h.1,h.2⟩,
      fun _ hx _ hz _ hs => (t _ (u hx) _ hz _ hs).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))⟩
  exact ⟨_,(p247_l66 p l (abs_nonneg L)).1,B.sub.trans u,p249_l131 B⟩
abbrev PicardAtAnyCenter := @exercise_6_3_3

end Lebl.BasicAnalysis1.Chapter06
