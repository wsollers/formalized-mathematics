import Trench.IntroductionToRealAnalysis.Chapter03.Fundamental
import Trench.IntroductionToRealAnalysis.Chapter03.Stieltjes
import Trench.IntroductionToRealAnalysis.Chapter02.EndpointTaylor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn segmentIncrement)
variable {a b c d K M v δ : ℝ} {f g G : ℝ → ℝ}

private theorem close_sums (p : Part a b) (h : ∀ x ∈ Icc a b, |f x| ≤ M)
    (i : DerivativesOn G g (Icc a b)) (j : Bd g a b) :
    let A := fun x => p.tag (fun t => f t*g t) x
    let B := rsTag p f G
    let E := M*(p.U g-p.L g)
    (∀ x, A x → ∃ y, B y ∧ |x-y| ≤ E) ∧ (∀ y, B y → ∃ x, A x ∧ |x-y| ≤ E) := by
  induction p with
  | point =>
    constructor <;> intro x hx <;> exact ⟨0,rfl,by simp [show x = 0 from hx, Part.U,Part.L,Part.sum]⟩
  | @cell a b e =>
    obtain ⟨z,_,hz,w⟩ := segmentIncrement ordConnected_Icc i (left_mem_Icc.mpr e.le)
      (right_mem_Icc.mpr e.le) e
    have r (t) (ht : t ∈ Icc a b) :
        |f t*g t*(b-a)-f t*(G b-G a)| ≤ M*(hi g a b*(b-a)-lo g a b*(b-a)) := by
      rw [w,show f t*g t*(b-a)-f t*(g z*(b-a)) = f t*(g t-g z)*(b-a) by ring,
        abs_mul,abs_mul,abs_of_pos (sub_pos.mpr e),← sub_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr e.le)
      apply mul_le_mul (h _ ht) _ (abs_nonneg _) ((abs_nonneg _).trans (h _ ht))
      obtain ⟨u,v⟩ := j.localBounds z hz
      obtain ⟨l,r⟩ := j.localBounds t ht
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    constructor <;> rintro _ ⟨t,ht,rfl⟩ <;> exact ⟨_,⟨t,ht,rfl⟩,r t ht⟩
  | join p q l r =>
    have L := l (fun x hx => h x (Icc_subset_Icc le_rfl q.le hx))
      (fun x hx => (i x (Icc_subset_Icc le_rfl q.le hx)).mono (Icc_subset_Icc le_rfl q.le))
      (j.sub le_rfl q.le)
    have R := r (fun x hx => h x (Icc_subset_Icc p.le le_rfl hx))
      (fun x hx => (i x (Icc_subset_Icc p.le le_rfl hx)).mono (Icc_subset_Icc p.le le_rfl))
      (j.sub p.le le_rfl)
    constructor
    · rintro _ ⟨x,y,hx,hy,rfl⟩
      obtain ⟨u,k,s⟩ := L.1 x hx; obtain ⟨w,m,t⟩ := R.1 y hy
      refine ⟨u+w,⟨_,_,k,m,rfl⟩,?_⟩
      rw [add_sub_add_comm,Part.joinU,Part.joinL]; exact (abs_add_le _ _).trans (by linarith)
    rintro _ ⟨x,y,hx,hy,rfl⟩
    obtain ⟨u,k,s⟩ := L.2 x hx; obtain ⟨w,m,t⟩ := R.2 y hy
    refine ⟨u+w,⟨_,_,k,m,rfl⟩,?_⟩
    rw [add_sub_add_comm,Part.joinU,Part.joinL]; exact (abs_add_le _ _).trans (by linarith)

theorem rs_derivative (h : Bd f a b) (i : DerivativesOn G g (Icc a b)) (j : RI g a b) :
    TaggedLimit (fun t => f t*g t) a b v ↔ HasStieltjes f G a b v := by
  obtain ⟨M,m,H⟩ := absoluteBound h
  constructor <;> intro k ε t
  · obtain ⟨d,u,D⟩ := k _ (half_pos t)
    obtain ⟨c,l,C⟩ := exercise_3_2_4 j.1 (remark_5_1_15 j) (div_pos (half_pos t) m)
    refine ⟨min d c,lt_min u l,fun p hp y hy => ?_⟩
    obtain ⟨x,hx,z⟩ := (close_sums p H i j.2.1).2 y hy
    obtain ⟨w,r⟩ := lt_min_iff.mp ((width_lt p (lt_min u l)).mpr hp)
    have B := (lt_div_iff₀ m).mp (C p ((width_lt p l).mp r))
    linarith [D p ((width_lt p u).mp w) x hx,abs_sub_le y x v,abs_sub_comm x y]
  obtain ⟨d,u,D⟩ := k _ (half_pos t)
  obtain ⟨c,l,C⟩ := exercise_3_2_4 j.1 (remark_5_1_15 j) (div_pos (half_pos t) m)
  refine ⟨min d c,lt_min u l,fun p hp x hx => ?_⟩
  obtain ⟨y,hy,z⟩ := (close_sums p H i j.2.1).1 x hx
  obtain ⟨w,r⟩ := lt_min_iff.mp ((width_lt p (lt_min u l)).mpr hp)
  have B := (lt_div_iff₀ m).mp (C p ((width_lt p l).mp r))
  linarith [D p ((width_lt p u).mp w) y hy,abs_sub_le x y v]

theorem exercise_3_3_22 (h : ContinuousOn f (Icc a b)) (i : DerivativesOn G g (Icc a b))
    (j : RI g a b) : HasStieltjes f G a b (area (fun x => f x*g x) a b) := by
  have k := lemma_5_2_7 j.1 h
  exact (rs_derivative k.2.1 i j).mp (remark_5_1_15 (k.mul j))
abbrev ContinuousAgainstDifferentiable := @exercise_3_3_22 -- 161:57-62

-- Expand at the tag rather than a cell endpoint. The endpoint form of
-- Taylor's theorem also covers tags equal to either end of the full interval.
private theorem linear_remainder {u : ℝ → ℝ} (i : DerivativesOn G g (Icc a b))
    (d : DerivativesOn g u (Icc a b)) (k : ∀ x ∈ Icc a b, |u x| ≤ K)
    {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    |G x - (G t + g t*(x-t))| ≤ K/2*(x-t)^2 := by
  by_cases ne : t = x
  · simp [ne]
  let D : ℕ → ℝ → ℝ := fun j => if j = 0 then G else if j = 1 then g else u
  have S := uIcc_subset_Icc ht hx
  have H (j : ℕ) (hj : j ≤ 1) : DerivativesOn (D j) (D (j+1)) (Icc a b) := by
    interval_cases j
    · exact i
    exact d
  obtain ⟨z,hz,r⟩ := Chapter02.theorem_2_5_5 (n := 1) (F := D) ne
    (fun y hy => ((i _ (S hy)).mono S).continuousWithinAt)
    (fun j hj => ((H j hj _ ht).mono S).continuousWithinAt)
    (fun j hj y hy => ((H j hj _ (S (uIoo_subset_uIcc_self hy))).mono S).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2))
  norm_num [Chapter02.partialJet,Chapter02.p107_l35,Finset.sum_range_succ,D,Nat.factorial] at r
  rw [r,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (x-t)),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (k _ (S (uIoo_subset_uIcc_self hz))) (by norm_num)) (sq_nonneg _)

private theorem taylor_samples {u : ℝ → ℝ} (i : DerivativesOn G g (Icc a b))
    (d : DerivativesOn g u (Icc a b)) (k : ∀ x ∈ Icc a b, |u x| ≤ K)
    (m : ∀ x ∈ Icc a b, |f x| ≤ M) (p : Part a b) (hp : p.fine δ) (r : rsTag p f G v) :
    ∃ w, p.tag (fun x => f x*g x) w ∧ |v-w| ≤ M*K*(b-a)*δ := by
  induction p generalizing v with
  | point => exact ⟨0,rfl,by simp [show v = 0 from r]⟩
  | @cell a b e =>
    obtain ⟨t,ht,rfl⟩ := r
    refine ⟨_,⟨t,ht,rfl⟩,?_⟩
    have l := linear_remainder i d k ht (left_mem_Icc.mpr e.le)
    have h := linear_remainder i d k ht (right_mem_Icc.mpr e.le)
    have K₀ := (abs_nonneg _).trans (k _ ht)
    change b-a < δ at hp
    have q : (b-t)^2 + (a-t)^2 ≤ (b-a)*δ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hp.le (sub_nonneg.mpr e.le)]
    have w : |G b-G a-g t*(b-a)| ≤ K*(b-a)*δ := by
      rw [show G b-G a-g t*(b-a) =
        (G b-(G t+g t*(b-t)))-(G a-(G t+g t*(a-t))) by ring]
      apply (abs_sub _ _).trans
      linarith [mul_le_mul_of_nonneg_left q K₀,abs_nonneg (G a-(G t+g t*(a-t))),
        abs_nonneg (G b-(G t+g t*(b-t)))]
    rw [mul_assoc (f t),← mul_sub,abs_mul,mul_assoc M K, mul_assoc M]
    exact mul_le_mul (m _ ht) w (abs_nonneg _) ((abs_nonneg _).trans (m _ ht))
  | @join a c b p q l h =>
    obtain ⟨x,y,hx,hy,rfl⟩ := r
    have S := Icc_subset_Icc (le_refl a) q.le
    have T := Icc_subset_Icc p.le (le_refl b)
    obtain ⟨u,hu,A⟩ := l (fun z hz => (i _ (S hz)).mono S) (fun z hz => (d _ (S hz)).mono S)
      (fun z hz => k _ (S hz)) (fun z hz => m _ (S hz)) hp.1 hx
    obtain ⟨w,hw,B⟩ := h (fun z hz => (i _ (T hz)).mono T) (fun z hz => (d _ (T hz)).mono T)
      (fun z hz => k _ (T hz)) (fun z hz => m _ (T hz)) hp.2 hy
    refine ⟨_,⟨_,_,hu,hw,rfl⟩,?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add A B).trans_eq (by ring))

theorem exercise_3_3_23 (h : Bd f a b) (i : DerivativesOn G g (Icc a b))
    {u : ℝ → ℝ} (d : DerivativesOn g u (Icc a b)) (k : Bd u a b)
    (j : RI (fun x => f x*g x) a b) :
    HasStieltjes f G a b (area (fun x => f x*g x) a b) := by
  intro ε t
  obtain ⟨M,_,m⟩ := absoluteBound h
  obtain ⟨K,_,n⟩ := absoluteBound k
  obtain ⟨δ,hδ,w⟩ := smallProduct (M*K*(b-a)) (half_pos t)
  obtain ⟨η,hη,H⟩ := remark_5_1_15 j _ (half_pos t)
  refine ⟨min δ η,lt_min hδ hη,fun p hp v hv => ?_⟩
  obtain ⟨l,r⟩ := lt_min_iff.mp ((width_lt p (lt_min hδ hη)).mpr hp)
  obtain ⟨x,hx,q⟩ := taylor_samples i d n m p ((width_lt p hδ).mp l) hv
  apply (abs_sub_le v x _).trans_lt
  linarith [H p ((width_lt p hη).mp r) x hx]
abbrev BoundedMultiplierAndSecondDerivative := @exercise_3_3_23 -- 161:63-68

private theorem transport_grid (p : Part c d) (m : MonotoneOn G (Icc c d))
    (k : ContinuousOn G (Icc c d)) (w : p.all (fun x y => G y-G x < δ)) :
    ∃ q : Part (G c) (G d), q.fine δ ∧ ∀ v, q.tag f v ↔ rsTag p (f ∘ G) G v := by
  induction p with
  | point => exact ⟨.point _,trivial,fun _ => Iff.rfl⟩
  | @cell x y e =>
    have l := left_mem_Icc.mpr e.le
    have r := right_mem_Icc.mpr e.le
    rcases (m l r e.le).eq_or_lt with h|h
    · refine ⟨single h.le,?_,?_⟩
      · generalize G x = u, G y = v at *
        subst v; simp [single,Part.fine,Part.all]
      intro t
      have z : (single h.le).tag f t ↔ t = 0 := by
        generalize G x = u, G y = v at h ⊢
        subst v; simp [single,Part.tag]
      rw [z]
      exact ⟨fun s => ⟨x,l,by simp [h,s]⟩,by rintro ⟨_,_,rfl⟩; simp [h]⟩
    refine ⟨.cell h,w,fun t => ⟨?_,?_⟩⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨u,hu,rfl⟩ := isPreconnected_Icc.intermediate_value l r k hz
      exact ⟨_,hu,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨G z,⟨m l hz hz.1,m hz r hz.2⟩,rfl⟩
  | @join a b c p q L R =>
    have l : Icc a b ⊆ Icc a c := Icc_subset_Icc le_rfl q.le
    have r : Icc b c ⊆ Icc a c := Icc_subset_Icc p.le le_rfl
    obtain ⟨s,i,u⟩ := L (m.mono l) (k.mono l) w.1
    obtain ⟨t,j,v⟩ := R (m.mono r) (k.mono r) w.2
    exact ⟨s.join t,⟨i,j⟩,by simp only [Part.tag,rsTag,u,v,implies_true]⟩

theorem p157_l43 (m : MonotoneOn G (Icc c d)) (i : DerivativesOn G g (Icc c d))
    (j : RI g c d) (h : Bd f (G c) (G d)) :
    lower f (G c) (G d) = lower (fun t => f (G t)*g t) c d ∧
    upper f (G c) (G d) = upper (fun t => f (G t)*g t) c d := by
  have l := left_mem_Icc.mpr j.1
  have r := right_mem_Icc.mpr j.1
  have e := m l r j.1
  have k : ContinuousOn G (Icc c d) := fun x hx => (i x hx).continuousWithinAt
  obtain ⟨M,u,H⟩ := absoluteBound h
  obtain ⟨K,z,B⟩ := absoluteBound j.2.1
  have A (x) (hx : x ∈ Icc c d) : |(f ∘ G) x| ≤ M := H _ ⟨m l hx hx.1,m hx r hx.2⟩
  let F := fun t => f (G t)*g t
  have T : Bd F c d := ⟨-(M*K),M*K,fun x hx => abs_le.mp (by
    unfold F; rw [abs_mul]; exact mul_le_mul (A _ hx) (B _ hx) (abs_nonneg _) u.le)⟩
  suffices ∀ ε : ℝ, 0 < ε → |lower f (G c) (G d)-lower F c d| < ε ∧
      |upper f (G c) (G d)-upper F c d| < ε by
    constructor <;> by_contra w
    · exact (lt_irrefl _ (this _ (abs_pos.mpr (sub_ne_zero.mpr w))).1)
    exact (lt_irrefl _ (this _ (abs_pos.mpr (sub_ne_zero.mpr w))).2)
  intro ε t
  obtain ⟨δ,v,V⟩ := lemma_3_2_4 e h (show 0 < ε/3 by positivity)
  obtain ⟨η,o,O⟩ := lemma_3_2_4 j.1 T (show 0 < ε/3 by positivity)
  obtain ⟨ρ,s,S⟩ := exercise_3_2_4 j.1 (remark_5_1_15 j)
    (show 0 < ε/3/M by positivity)
  have P := lt_min (lt_min o s) (div_pos v z)
  obtain ⟨p,hp⟩ := smallGrid j.1 P
  obtain ⟨u₁,u₂⟩ := lt_min_iff.mp ((width_lt p P).mpr hp)
  obtain ⟨w₁,w₂⟩ := lt_min_iff.mp u₁
  obtain ⟨q,hq,Q⟩ := transport_grid (f := f) (δ := δ) p m k (p.imp ((width_lt p (div_pos v z)).mp u₂)
    (fun x y X Y Z W => by
      have a := derivative_bound i B (show y ∈ Icc c d from ⟨X.trans Y.le,Z⟩) ⟨X,Y.le.trans Z⟩
      rw [abs_of_pos (sub_pos.mpr Y)] at a
      linarith [(lt_div_iff₀ z).mp W,le_abs_self (G y-G x)]))
  have D := close_sums p A i j.2.1
  have E := (lt_div_iff₀ u).mp (S p ((width_lt p s).mp w₂))
  have L := theorem_3_1_4_b h q; have U := theorem_3_1_4_a h q
  have L' := theorem_3_1_4_b T p; have U' := theorem_3_1_4_a T p
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩⟩ := V q hq
  obtain ⟨⟨b₁,b₂⟩,⟨b₃,b₄⟩⟩ := O p ((width_lt p o).mp w₁)
  have X : q.L f-ε/3 ≤ p.L F := L'.2 (by
    intro x hx; obtain ⟨y,hy,dy⟩ := D.1 x hx
    linarith [L.1 ((Q y).mpr hy),(abs_le.mp dy).1])
  have Y : p.L F-ε/3 ≤ q.L f := L.2 (by
    intro x hx; obtain ⟨y,hy,dy⟩ := D.2 x ((Q x).mp hx)
    linarith [L'.1 hy,(abs_le.mp dy).2])
  have W : p.U F ≤ q.U f+ε/3 := U'.2 (by
    intro x hx; obtain ⟨y,hy,dy⟩ := D.1 x hx
    linarith [U.1 ((Q y).mpr hy),(abs_le.mp dy).2])
  have Z : q.U f ≤ p.U F+ε/3 := U.2 (by
    intro x hx; obtain ⟨y,hy,dy⟩ := D.2 x ((Q x).mp hx)
    linarith [U'.1 hy,(abs_le.mp dy).1])
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith
abbrev BothEnvelopesUnderIncreasingTransport := @p157_l43 -- 157:43-159:32

private theorem shift_value {u w : ℝ → ℝ} {k : ℝ} (h : Has w a b k) :
    Has (fun x => u x+w x) a b (v+k) ↔ Has u a b v := by
  constructor
  · intro z
    have r := z.1.sub h.1
    rw [z.2,h.2] at r
    simpa only [add_sub_cancel_right] using r
  intro z
  have r := theorem_3_3_1 z.1 h.1
  rwa [z.2,h.2] at r

private theorem signed_reduction (e : a ≤ b) (h : Bd f a b)
    (nonneg : ∀ u : ℝ → ℝ, Bd u a b → (∀ x ∈ Icc a b, 0 ≤ u x) →
      ∀ y, Has u a b y ↔ Has (fun t => u (G t)*g t) c d y) :
    Has f a b v ↔ Has (fun t => f (G t)*g t) c d v := by
  obtain ⟨K,k,w⟩ := absoluteBound h
  have C := example_5_1_11 e K
  have T := (nonneg _ C.1.2.1 (fun _ _ => k.le) _).mp C
  have R := nonneg _ (h.add C.1.2.1)
    (fun x hx => by linarith [(abs_le.mp (w x hx)).1]) (v+K*(b-a))
  simp only [add_mul] at R
  exact (shift_value C).symm.trans (R.trans (shift_value T))

private theorem nonnegative_transport (m : MonotoneOn G (Icc c d))
    (i : DerivativesOn G g (Icc c d)) (j : RI g c d) (h : Bd f (G c) (G d))
    (w : ∀ x ∈ Icc (G c) (G d), 0 ≤ f x) :
    Has f (G c) (G d) v ↔ Has (fun t => f (G t)*g t) c d v := by
  have e := m (left_mem_Icc.mpr j.1) (right_mem_Icc.mpr j.1) j.1
  obtain ⟨l,r⟩ := p157_l43 m i j h
  obtain ⟨M,u,H⟩ := absoluteBound h
  obtain ⟨K,z,B⟩ := absoluteBound j.2.1
  have T : Bd (fun t => f (G t)*g t) c d := by
    refine ⟨-(M*K),M*K,fun x hx => abs_le.mp ?_⟩
    have hx' : G x ∈ Icc (G c) (G d) :=
      ⟨m (left_mem_Icc.mpr j.1) hx hx.1,m hx (right_mem_Icc.mpr j.1) hx.2⟩
    rw [abs_mul,abs_of_nonneg (w _ hx')]
    exact mul_le_mul (le_trans (le_abs_self _) (H _ hx')) (B _ hx) (abs_nonneg _) u.le
  simp only [Has,RI,RiemannIntegrable,definition_5_1_9,e,j.1,h,T,true_and,
    area_of_le e,area_of_le j.1,l,r]

theorem exercise_3_3_20 (m : MonotoneOn G (Icc c d)) (i : DerivativesOn G g (Icc c d))
    (j : RI g c d) (h : Bd f (G c) (G d)) :
    Has f (G c) (G d) v ↔ Has (fun t => f (G t)*g t) c d v :=
  signed_reduction (m (left_mem_Icc.mpr j.1) (right_mem_Icc.mpr j.1) j.1) h
    (fun _ b w _ => nonnegative_transport m i j b w)
abbrev SignedIntegrandTransport := @exercise_3_3_20 -- 161:49-51

theorem exercise_3_3_21 (m : AntitoneOn G (Icc c d)) (i : DerivativesOn G g (Icc c d))
    (j : RI g c d) (h : Bd f (G d) (G c)) :
    Has f (G d) (G c) v ↔ Has (fun t => f (G t)*(-g t)) c d v := by
  let U := fun x : ℝ => G (-x)
  have A : MapsTo (fun t => -t) (Icc (-d) (-c)) (Icc c d) :=
    fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have M : MonotoneOn U (Icc (-d) (-c)) := fun _ hx _ hy w => m (A hy) (A hx) (neg_le_neg w)
  have D : DerivativesOn U (fun x => -g (-x)) (Icc (-d) (-c)) := by
    intro x hx
    simpa [U,Function.comp] using! (i _ (A hx)).comp x (hasDerivAt_id' x).neg.hasDerivWithinAt A
  have R := (exercise_5_1_13 (neg_le_neg j.1) _).mpr
    (exercise_3_1_6.mp (remark_5_1_15 (exercise_5_2_1 j).1))
  have w := exercise_3_3_20 (v := v) M D R.1 (f := f) (by simpa [U] using h)
  rw [exercise_5_1_13 (neg_le_neg j.1)] at w
  rw [exercise_5_1_13 j.1,exercise_3_1_6]
  simpa [U] using w
abbrev DecreasingByDomainReflection := @exercise_3_3_21 -- 161:52-56

theorem theorem_3_3_18 (e : c < d) (i : DerivativesOn G g (Icc c d)) (j : RI g c d)
    (m : MonotoneOn G (Icc c d) ∨ AntitoneOn G (Icc c d))
    (h : Bd f (min (G c) (G d)) (max (G c) (G d))) :
    (RI f (min (G c) (G d)) (max (G c) (G d)) ↔ RI (fun t => f (G t)*g t) c d) ∧
    ∀ v, Has f (min (G c) (G d)) (max (G c) (G d)) v ↔
      Has (fun t => f (G t)*|g t|) c d v := by
  have L := left_mem_Icc.mpr j.1
  have R := right_mem_Icc.mpr j.1
  have E {u w : ℝ → ℝ} (z : EqOn u w (Icc c d)) (v : ℝ) : Has u c d v ↔ Has w c d v :=
    ⟨fun t => ⟨(p188_l43 t.1 z).1,(p188_l43 t.1 z).2.trans t.2⟩,
      fun t => ⟨(p188_l43 t.1 z.symm).1,(p188_l43 t.1 z.symm).2.trans t.2⟩⟩
  rcases m with m|m
  · rw [min_eq_left (m L R j.1),max_eq_right (m L R j.1)] at h ⊢
    have T := fun v => exercise_3_3_20 (v := v) m i j h
    refine ⟨⟨fun k => ((T _).mp ⟨k,rfl⟩).1,fun k => ((T _).mpr ⟨k,rfl⟩).1⟩,
      fun v => (T v).trans (E (fun t ht => ?_) v)⟩
    have z := m.derivWithin_nonneg (x := t)
    rw [(i t ht).derivWithin (uniqueDiffOn_Icc e t ht)] at z
    rw [abs_of_nonneg z]
  rw [min_eq_right (m L R j.1),max_eq_left (m L R j.1)] at h ⊢
  have T := fun v => exercise_3_3_21 (v := v) m i j h
  refine ⟨?_,fun v => (T v).trans (E (fun t ht => ?_) v)⟩
  · constructor
    · intro k; simpa using (exercise_5_2_1 ((T _).mp ⟨k,rfl⟩).1).1
    intro k
    have r : RI (fun t => f (G t)*(-g t)) c d := by simpa using (exercise_5_2_1 k).1
    exact ((T _).mpr ⟨r,rfl⟩).1
  have n : MonotoneOn (fun x => -G x) (Icc c d) := fun _ hx _ hy r => neg_le_neg (m hx hy r)
  have z := n.derivWithin_nonneg (x := t)
  change 0 ≤ derivWithin (-G) (Icc c d) t at z
  rw [(i t ht).neg.derivWithin (uniqueDiffOn_Icc e t ht)] at z
  rw [abs_of_nonpos (neg_nonneg.mp z)]
abbrev MonotoneSubstitutionBothDirections := @theorem_3_3_18 -- 157:22-159:75

end Trench.IntroductionToRealAnalysis.Chapter03
