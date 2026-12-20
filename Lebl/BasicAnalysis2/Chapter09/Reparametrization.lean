import Lebl.BasicAnalysis2.Chapter09.Integrals

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Chapter08 Lebl.BasicAnalysis1.Chapter05
variable {n : ℕ} {a b c d : ℝ} {γ : ℝ → E n} {h : ℝ → ℝ}

def Matched (γ : ℝ → E n) (h : ℝ → ℝ) (a b x y : ℝ) :=
  Regular h x y ∧ ∃ u v, a ≤ u ∧ v ≤ b ∧ Regular γ u v ∧ MapsTo h (Icc x y) (Icc u v) ∧
    ((h x = u ∧ h y = v) ∨ (h x = v ∧ h y = u))

theorem p073_l51 (k : Pieces γ a b) (j : Change h c d a b) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, c ≤ x → x < y → y ≤ d →
      (∀ t ∈ Ioo x y, t ∉ s) → Matched γ h a b x y := by
  obtain ⟨_,u,fu,gu⟩ := k
  obtain ⟨_,v,fv,gv⟩ := j.1
  refine ⟨v ∪ (Function.invFunOn h (Icc c d) '' u),fv.union (fu.image _),
    fun x y l e r m => ⟨gv _ _ l e r fun t ht i => m _ ht (.inl i),?_⟩⟩
  have s := Icc_subset_Icc l r
  have X := s (left_mem_Icc.mpr e.le)
  have Y := s (right_mem_Icc.mpr e.le)
  have C := (exercise_9_2_1 j.1).mono s
  have w (t) (ht : t ∈ Ioo x y) : h t ∉ u := by
    intro ht'
    exact m _ ht (.inr ⟨h t,ht',j.2.injOn.leftInvOn_invFunOn (s (Ioo_subset_Icc_self ht))⟩)
  rcases p073_l41 j with i|i
  · have E := i X Y e
    have L := (j.2.mapsTo X).1
    have R := (j.2.mapsTo Y).2
    refine ⟨h x,h y,L,R,gu _ _ L E R ?_,fun t ht =>
      ⟨i.monotoneOn X (s ht) ht.1,i.monotoneOn (s ht) Y ht.2⟩, .inl ⟨rfl,rfl⟩⟩
    rw [← C.image_Ioo_of_strictMonoOn e.le (i.mono s)]
    rintro _ ⟨t,ht,rfl⟩; exact w t ht
  · have E := i X Y e
    have L := (j.2.mapsTo Y).1
    have R := (j.2.mapsTo X).2
    refine ⟨h y,h x,L,R,gu _ _ L E R ?_,?_, .inr ⟨rfl,rfl⟩⟩
    · rw [← C.image_Ioo_of_strictAntiOn e.le (i.mono s)]
      rintro _ ⟨t,ht,rfl⟩; exact w t ht
    · exact fun t ht => ⟨i.antitoneOn (s ht) Y ht.2,i.antitoneOn X (s ht) ht.1⟩
abbrev CommonParameterCuts := @p073_l51 -- 73:47-74:7 Pull back the original cuts and add the scalar cuts; each resulting cell maps onto one regular piece in either order.

theorem velocityComp {u : ℝ → ℝ} {v : ℝ → E n} (k : Velocity γ v a b)
    (j : Velocity h u c d) (m : MapsTo h (Icc c d) (Icc a b)) :
    Velocity (γ ∘ h) (fun t => u t • v (h t)) c d :=
  ⟨fun t ht => (k.1 _ (m ht)).scomp t (j.1 t ht) m,
    j.2.smul (k.2.comp (fun _ ht => (j.1 _ ht).continuousWithinAt) m)⟩

theorem proposition_9_2_6 (k : Pieces γ a b) (j : Change h c d a b) :
    Pieces (γ ∘ h) c d := by
  obtain ⟨s,i,w⟩ := p073_l51 k j
  refine ⟨j.1.1,s,i,fun x y l e r m => ?_⟩
  obtain ⟨⟨_,u,du,nu⟩,p,q,_,_,⟨_,v,dv,nv⟩,M,_⟩ := w x y l e r m
  exact ⟨e,_,velocityComp dv du M,fun t ht => smul_ne_zero (nu _ ht) (nv _ (M ht))⟩
abbrev PiecewiseComposition := @proposition_9_2_6 -- 73:45-74:15 Composition has a nonzero one-sided chain-rule velocity on every cell of the refinement.

theorem exercise_9_2_2 (k : Pieces γ a b) (j : Change h c d a b) (r : ¬Preserves h c d) :
    h c = b ∧ h d = a ∧ Pieces (γ ∘ h) c d :=
  ⟨((endpoints j k.1).2 r).2.1,((endpoints j k.1).2 r).2.2,proposition_9_2_6 k j⟩
abbrev DecreasingComposition := @exercise_9_2_2 -- 80:84-85 Decreasing clocks exchange the endpoints without spoiling piecewise regularity.

private theorem transfer {L : E n → E n → ℝ} {q : ℝ} (k : Pieces γ a b)
    (j : Change h c d a b) (w : OnTrace L (Trace γ a b))
    (factor : ∀ x y, c ≤ x → x < y → y ≤ d → ∀ u : ℝ → ℝ, Velocity h u x y →
      (∀ t ∈ Icc x y, u t ≠ 0) → ∀ t ∈ Icc x y, ∀ p v,
        L p (u t • v) = q*(L p v*u t)) :
    integral L (γ ∘ h) c d = q * integral L γ (h c) (h d) := by
  obtain ⟨s,i,W⟩ := p073_l51 k j
  have I := p074_l73 k w (mapsTo_image _ _)
  have J := p074_l73 (proposition_9_2_6 k j) w
    (fun t ht => ⟨h t,j.2.mapsTo ht,rfl⟩)
  refine cutInduction (P := fun x y => integral L (γ ∘ h) x y = q*integral L γ (h x) (h y))
    j.1.1 i ?_ ?_
  · intro x y z l e f r U V
    have X := show x ∈ Icc c d from ⟨l,e.le.trans (f.le.trans r)⟩
    have Y := show y ∈ Icc c d from ⟨l.trans e.le,f.le.trans r⟩
    have Z := show z ∈ Icc c d from ⟨l.trans (e.le.trans f.le),r⟩
    unfold integral at *
    rw [exercise_5_2_8 J X Y Z,exercise_5_2_8 I (j.2.mapsTo X) (j.2.mapsTo Y) (j.2.mapsTo Z),
      U,V,mul_add]
  intro x y l e r m
  obtain ⟨⟨_,u,du,nu⟩,A,B,l',r',⟨p,v,dv,nv⟩,M,E⟩ := W x y l e r m
  let f := fun t => L (γ t) (v t)
  have C : ContinuousOn f (Icc A B) :=
    w γ v A B (fun t ht => ⟨t,Icc_subset_Icc l' r' ht,rfl⟩) dv
  have old : integral L γ (h x) (h y) = area f (h x) (h y) := by
    have g := (p077_l53 (L := L) p.le dv C).2
    unfold integral
    rcases E with ⟨X,Y⟩|⟨X,Y⟩
    · rw [X,Y]; exact g
    rw [X,Y,(p188_l49 _ B A).1,(p188_l49 f B A).1,g]
  have D := velocityComp dv du M
  have N := w _ _ _ _ (fun t ht => ⟨h t,Icc_subset_Icc l' r' (M ht),rfl⟩) D
  have sub := theorem_5_3_5 (G := h) (g := u) e.le du C M
  have t := sub.1.scale q
  rw [old,integral,(p077_l53 e.le D N).2,← sub.2,← t.2]
  exact (p188_l43 t.1 (fun t ht => (factor x y l e r u du nu t ht _ _).symm)).2

theorem exercise_9_2_4_b {ω : Form n} (k : Pieces γ a b) (j : Change h c d a b)
    (w : OneFormOn ω (Trace γ a b)) :
    Work ω (γ ∘ h) c d = Work ω γ (h c) (h d) := by
  simpa only [one_mul] using! transfer (q := 1) k j (workOn w) (by
    intro x y _ _ _ u _ _ t _ p v
    simp only [pairing,one_mul,Finset.sum_mul,PiLp.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl; intros; ring)
abbrev PiecewiseSubstitution := @exercise_9_2_4_b -- 81:8-8 Ordinary substitution telescopes over the common cuts with oriented endpoints.

theorem exercise_9_2_4_a {ω : Form n} (k : Pieces γ a b) (j : Change h c d a b)
    (r : ¬Preserves h c d) (w : OneFormOn ω (Trace γ a b)) :
    Work ω (γ ∘ h) c d = -Work ω γ a b := by
  obtain ⟨_,l,u⟩ := (endpoints j k.1).2 r
  rw [exercise_9_2_4_b k j w,l,u]
  exact (p188_l49 _ b a).1
abbrev WorkReversal := @exercise_9_2_4_a -- 81:5-7 Reversing the limits supplies exactly one minus sign.

theorem proposition_9_2_12 {ω : Form n} (k : Pieces γ a b) (j : Change h c d a b)
    (w : OneFormOn ω (Trace γ a b)) :
    (Preserves h c d → Work ω (γ ∘ h) c d = Work ω γ a b) ∧
    (¬Preserves h c d → Work ω (γ ∘ h) c d = -Work ω γ a b) := by
  refine ⟨fun i => ?_,fun i => exercise_9_2_4_a k j i w⟩
  obtain ⟨l,r⟩ := (endpoints j k.1).1 i
  rw [exercise_9_2_4_b k j w,l,r]
abbrev WorkOrientationLaw := @proposition_9_2_12 -- 76:11-87 Work is unchanged under increasing clocks and negated under decreasing clocks.

theorem exercise_9_2_5_a {f : E n → ℝ} (k : Pieces γ a b) (j : Change h c d a b)
    (r : ¬Preserves h c d) (w : ContinuousOn f (Trace γ a b)) :
    Along f (γ ∘ h) c d = Along f γ a b := by
  obtain ⟨i,X,Y⟩ := (endpoints j k.1).2 r
  have t := transfer (q := -1) k j (alongOn w) (by
    intro x y l e s u du nu t ht p v
    have z := (p073_l42 e du nu t ht).2 (i.mono (Icc_subset_Icc l s))
    rw [density,density,norm_smul,Real.norm_eq_abs,abs_of_neg z]; ring)
  unfold integral at t
  rw [X,Y,(p188_l49 _ b a).1,neg_one_mul,neg_neg] at t
  exact t
abbrev SpeedReversal := @exercise_9_2_5_a -- 81:9-11 The absolute speed cancels the sign from reversed limits.

theorem exercise_9_2_5_b {f : E n → ℝ} (k : Pieces γ a b) (j : Change h c d a b)
    (i : Preserves h c d) (w : ContinuousOn f (Trace γ a b)) :
    Along f (γ ∘ h) c d = Along f γ a b := by
  obtain ⟨X,Y⟩ := (endpoints j k.1).1 i
  have t := transfer (q := 1) k j (alongOn w) (by
    intro x y l e s u du nu t ht p v
    have z := (p073_l42 e du nu t ht).1 (i.mono (Icc_subset_Icc l s))
    rw [density,density,norm_smul,Real.norm_eq_abs,abs_of_pos z]; ring)
  rw [X,Y,one_mul] at t
  exact t
abbrev SpeedByCommonPieces := @exercise_9_2_5_b -- 81:12-12 With positive scalar velocities on the refined pieces, speed transforms by ordinary substitution.

theorem proposition_9_2_15 {f : E n → ℝ} (k : Pieces γ a b) (j : Change h c d a b)
    (w : ContinuousOn f (Trace γ a b)) : Along f (γ ∘ h) c d = Along f γ a b := by
  by_cases i : Preserves h c d
  · exact exercise_9_2_5_b k j i w
  exact exercise_9_2_5_a k j i w
abbrev ScalarOrientationLaw := @proposition_9_2_15 -- 78:43-79:58 Every piecewise regular change gives the same integral against arc length.

end Lebl.BasicAnalysis2.Chapter09
