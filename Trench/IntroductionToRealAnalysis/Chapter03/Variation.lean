import Trench.IntroductionToRealAnalysis.Chapter03.Stieltjes

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter
open scoped Topology
variable {a b c d ε K v u : ℝ} {f g : ℝ → ℝ}

private theorem cut_at_knot (p : Part a b) (h : rsTag p f g v) (k : c ∈ p.knots) :
    ∃ l : Part a c, ∃ r : Part c b, ∃ x y, rsTag l f g x ∧ rsTag r f g y ∧
      v = x+y ∧ variation g p = variation g l + variation g r ∧
      ∀ t, p.avoids t → l.avoids t ∧ r.avoids t := by
  induction p generalizing v with
  | point x =>
    obtain rfl := le_antisymm k.1.1 k.1.2
    exact ⟨.point _,.point _,v,0,h,rfl,(add_zero _).symm,(add_zero _).symm,fun _ _ => ⟨trivial,trivial⟩⟩
  | @cell x y e =>
    rcases k.1.1.eq_or_lt with rfl|i
    · exact ⟨.point _,.cell e,0,v,rfl,h,(zero_add _).symm,(zero_add _).symm,fun _ t => ⟨trivial,t⟩⟩
    rcases k.1.2.eq_or_lt with rfl|j
    · exact ⟨.cell e,.point _,v,0,h,rfl,(add_zero _).symm,(add_zero _).symm,fun _ t => ⟨t,trivial⟩⟩
    exact False.elim (k.2 ⟨i,j⟩)
  | @join x y z p q i j =>
    obtain ⟨s,t,hs,ht,rfl⟩ := h
    rw [Part.join_knots] at k
    rcases k with k|k
    · obtain ⟨l,r,m,n,hm,hn,rfl,w,H⟩ := i hs k
      refine ⟨l,r.join q,_,_,hm,⟨_,_,hn,ht,rfl⟩,add_assoc _ _ _,?_,fun t h =>
        ⟨(H t h.1).1,(H t h.1).2,h.2⟩⟩
      change variation g p + variation g q = variation g l + (variation g r + variation g q)
      rw [w,add_assoc]
    · obtain ⟨l,r,m,n,hm,hn,rfl,w,H⟩ := j ht k
      refine ⟨p.join l,r,_,_,⟨_,_,hs,hm,rfl⟩,hn,(add_assoc _ _ _).symm,?_,fun t h =>
        ⟨⟨h.1,(H t h.2).1⟩,(H t h.2).2⟩⟩
      change variation g p + variation g q = (variation g p + variation g l) + variation g r
      rw [w,add_assoc]

theorem frozen_error (p : Part a b) (h : rsTag p f g v)
    (i : ∀ t ∈ Icc a b, |f t-c| ≤ K) : |v-c*(g b-g a)| ≤ K*variation g p := by
  induction p generalizing v with
  | point => simp [show v = 0 from h,variation,cellTotal]
  | cell e =>
    obtain ⟨t,ht,rfl⟩ := h
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (i t ht) (abs_nonneg _)
  | @join x y z p q l r =>
    obtain ⟨s,t,hs,ht,rfl⟩ := h
    rw [show s+t-c*(g z-g x) = (s-c*(g y-g x))+(t-c*(g z-g y)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add
      (l hs fun t k => i t ⟨k.1,k.2.trans q.le⟩)
      (r ht fun t k => i t ⟨p.le.trans k.1,k.2⟩)).trans_eq (mul_add _ _ _).symm)

private theorem refine_error (p q : Part a b) (hp : p.fine d) (k : Refines p q)
    (l : rsTag p f g v) (r : rsTag q f g u)
    (i : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < d → dist (f x) (f y) < ε)
    (t : 0 < ε) : |u-v| ≤ ε*variation g q := by
  induction p generalizing u v with
  | point x =>
    rw [show v = 0 from l,show (0:ℝ) = f x*(g x-g x) by ring]
    exact frozen_error q r (by simp [t.le])
  | @cell x y e =>
    obtain ⟨s,hs,rfl⟩ := l
    apply frozen_error q r
    intro z hz
    change y-x < d at hp
    simpa [Real.dist_eq] using (i z hz s hs (by
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hz.1,hz.2,hs.1,hs.2])).le
  | @join x y z p w L R =>
    obtain ⟨s,m,hs,hm,rfl⟩ := l
    have h : y ∈ q.knots := k (by rw [Part.join_knots]; exact Or.inl ⟨right_mem_Icc.mpr p.le,p.outside _ (.inr le_rfl)⟩)
    obtain ⟨l,rightPart,u,v,hu,hv,rfl,V,H⟩ := cut_at_knot q r h
    have l' : Refines p l := fun y hy => ⟨hy.1,(H _ (k (by rw [Part.join_knots]; exact Or.inl hy)).2).1⟩
    have r' : Refines w rightPart := fun y hy => ⟨hy.1,(H _ (k (by rw [Part.join_knots]; exact Or.inr hy)).2).2⟩
    rw [add_sub_add_comm,V,mul_add]
    exact (abs_add_le _ _).trans (add_le_add
      (L l hp.1 l' hs hu fun t ht s' hk => i t ⟨ht.1,ht.2.trans w.le⟩ s' ⟨hk.1,hk.2.trans w.le⟩)
      (R rightPart hp.2 r' hm hv fun t ht s' hk => i t ⟨p.le.trans ht.1,ht.2⟩ s' ⟨p.le.trans hk.1,hk.2⟩))

def Stable (f g : ℝ → ℝ) (a b d ε : ℝ) :=
  ∀ p q : Part a b, p.fine d → Refines p q → ∀ r s, rsTag p f g r → rsTag q f g s → |r-s| < ε/2

theorem exercise_3_2_9_a (h : ContinuousOn f (Icc a b)) (w : FiniteVariation g a b)
    (t : 0 < ε) : ∃ d : ℝ, 0 < d ∧ Stable f g a b d ε := by
  obtain ⟨M,B⟩ := w
  obtain ⟨η,k,u⟩ := smallProduct M (half_pos t)
  obtain ⟨δ,l,i⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h) η k
  refine ⟨δ,l,fun p q hp j r s hr hs => ?_⟩
  rw [abs_sub_comm]
  exact (refine_error p q hp j hr hs i k).trans_lt
    ((mul_le_mul_of_nonneg_left (B q) k.le).trans_lt (by rwa [mul_comm]))
abbrev RefinementErrorFromUniformContinuity := @exercise_3_2_9_a -- 145:29-35

def samples (f g : ℝ → ℝ) (a b d : ℝ) := {v | ∃ p : Part a b, p.fine d ∧ rsTag p f g v}

theorem exercise_3_2_9_b (h : Stable f g a b d ε)
    (x : v ∈ samples f g a b d) (y : u ∈ samples f g a b d) : |v-u| < ε := by
  obtain ⟨p,hp,l⟩ := x; obtain ⟨q,hq,r⟩ := y
  obtain ⟨w,H⟩ := p.addKnots q.knots q.finite (fun _ k => k.1)
  obtain ⟨s,hs⟩ := rs_exists w f g
  have i := h p w hp (fun _ j => by rw [H]; exact Or.inl j) _ _ l hs
  have j := h q w hq (fun _ k => by rw [H]; exact Or.inr k) _ _ r hs
  rw [abs_lt] at *
  constructor <;> linarith [i.1,i.2,j.1,j.2]
abbrev CommonRefinementCauchyEstimate := @exercise_3_2_9_b -- 145:36-39

def supSample (f g : ℝ → ℝ) (a b d : ℝ) := sSup (samples f g a b d)
def rsValue (f g : ℝ → ℝ) (a b : ℝ) := sInf (supSample f g a b '' Ioi 0)

private theorem samples_ne (e : a ≤ b) (t : 0 < d) : (samples f g a b d).Nonempty := by
  obtain ⟨p,hp⟩ := smallGrid e t
  obtain ⟨v,hv⟩ := rs_exists p f g
  exact ⟨v,p,hp,hv⟩

private theorem samples_mono (t : c ≤ d) : samples f g a b c ⊆ samples f g a b d := by
  rintro _ ⟨p,k,h⟩
  exact ⟨p,p.imp k fun _ _ _ _ _ u => lt_of_lt_of_le u t,h⟩

theorem exercise_3_2_9_c (e : a ≤ b) (h : ContinuousOn f (Icc a b)) (w : FiniteVariation g a b) :
    (∀ d : ℝ, 0 < d → IsLUB (samples f g a b d) (supSample f g a b d)) ∧
    Tendsto (supSample f g a b) (𝓝[>] 0) (𝓝 (rsValue f g a b)) := by
  obtain ⟨M,B⟩ := w
  obtain ⟨m,n,H⟩ := compactBounds e h
  let K := |m|+|n|
  have k : 0 ≤ K := by unfold K; positivity
  have t (d : ℝ) : ∀ x ∈ samples f g a b d, |x| ≤ K*M := by
    rintro _ ⟨p,_,hx⟩
    have l := frozen_error (K := K) (c := 0) p hx (fun y hy => by
      rw [sub_zero,abs_le]; unfold K
      obtain ⟨i,j⟩ := H y hy
      constructor <;> linarith [neg_le_abs m,le_abs_self n,abs_nonneg n,abs_nonneg m])
    simpa using l.trans (mul_le_mul_of_nonneg_left (B p) k)
  have U (d : ℝ) (i : 0 < d) : IsLUB (samples f g a b d) (supSample f g a b d) :=
    isLUB_csSup (samples_ne e i) ⟨_,fun x hx => (abs_le.mp (t d x hx)).2⟩
  have L : IsGLB (supSample f g a b '' Ioi 0) (rsValue f g a b) := by
    refine isGLB_csInf ((nonempty_Ioi).image _) ?_
    refine ⟨-(K*M),?_⟩
    rintro _ ⟨d,hd,rfl⟩
    obtain ⟨x,hx⟩ := samples_ne (f := f) (g := g) e hd
    exact (abs_le.mp (t d x hx)).1.trans ((U d hd).1 hx)
  refine ⟨U,tendsto_order.mpr ⟨fun b' l => ?_,fun b' l => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact l.trans_le (L.1 ⟨d,hd,rfl⟩)
  · obtain ⟨_,⟨d,hd,rfl⟩,_,i⟩ := L.exists_between l
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with c hc j
    exact ((U c hc).2 fun _ u => (U d hd).1 (samples_mono (le_of_lt j) u)).trans_lt i
abbrev FiniteSampleSupremaHaveRightLimit := @exercise_3_2_9_c -- 145:40-43

theorem exercise_3_2_9_d (e : a ≤ b) (h : ContinuousOn f (Icc a b)) (w : FiniteVariation g a b) :
    HasStieltjes f g a b (rsValue f g a b) := by
  obtain ⟨U,T⟩ := exercise_3_2_9_c e h w
  intro ε t
  obtain ⟨d,i,H⟩ := exercise_3_2_9_a h w (half_pos t)
  have w : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < d ∧ dist (supSample f g a b δ) (rsValue f g a b) < ε/2 :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds i),
        Metric.tendsto_nhds.mp T _ (half_pos t)] with δ hδ l r using ⟨hδ,l,r⟩
  obtain ⟨δ,hδ,l,r⟩ := w.exists
  refine ⟨δ,hδ,fun p hp v hv => ?_⟩
  have y : v ∈ samples f g a b δ := ⟨p,hp,hv⟩
  have k := samples_mono (f := f) (g := g) (a := a) (b := b) (show δ ≤ d from le_of_lt l)
  have u := (U δ hδ).2 (show v+ε/2 ∈ upperBounds (samples f g a b δ) from
    fun x hx => by linarith [(abs_lt.mp (exercise_3_2_9_b H (k hx) (k y))).2])
  rw [Real.dist_eq,abs_lt] at r
  rw [abs_lt]; constructor <;> linarith [r.1,r.2,(U δ hδ).1 y]
abbrev ContinuousAgainstBoundedVariation := @exercise_3_2_9_d -- 145:44-46

theorem exercise_3_2_10 (e : a ≤ b) (w : FiniteVariation f a b) (h : ContinuousOn g (Icc a b)) :
    ∃ v, HasStieltjes f g a b v := ⟨_,exercise_3_2_8 (exercise_3_2_9_d e h w)⟩
abbrev VariationAgainstContinuousByParts := @exercise_3_2_10 -- 145:47-51

end Trench.IntroductionToRealAnalysis.Chapter03
