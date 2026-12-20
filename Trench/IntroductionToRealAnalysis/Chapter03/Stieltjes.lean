import Trench.IntroductionToRealAnalysis.Chapter03.Criteria

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter
open scoped Topology
variable {a b c d ε v u r s K : ℝ} {f g : ℝ → ℝ}

def rsTag : {a b : ℝ} → Part a b → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Prop
  | _, _, .point _, _, _, v => v = 0
  | x, y, .cell _, f, g, v => ∃ t ∈ Icc x y, v = f t * (g y-g x)
  | _, _, .join p q, f, g, v => ∃ r s, rsTag p f g r ∧ rsTag q f g s ∧ v = r+s

def definition_3_1_5 (f g : ℝ → ℝ) (a b v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
    ∀ r, rsTag p f g r → |r-v| < ε
abbrev HasStieltjes := definition_3_1_5 -- 134:14-45

theorem rs_exists (p : Part a b) (f g : ℝ → ℝ) : ∃ v, rsTag p f g v := by
  induction p with
  | point => exact ⟨0,rfl⟩
  | cell e => exact ⟨_,_,left_mem_Icc.mpr e.le,rfl⟩
  | join p q i j =>
    obtain ⟨_,l⟩ := i; obtain ⟨_,r⟩ := j
    exact ⟨_,_,_,l,r,rfl⟩

theorem exercise_3_1_13 (c : ℝ) :
    HasStieltjes f (fun t => t+c) a b v ↔ TaggedLimit f a b v := by
  have w (p : Part a b) (x : ℝ) : rsTag p f (fun t => t+c) x ↔ p.tag f x := by
    induction p generalizing x with
    | point => rfl
    | cell => simp [rsTag,Part.tag]
    | join _ _ l r => simp only [rsTag,Part.tag,l,r]
  simp only [HasStieltjes,definition_3_1_5,TaggedLimit,w]
abbrev TranslatingIntegratorPreservesEverySum := @exercise_3_1_13 -- 136:35-46

theorem answer_3_1_16_a (f : ℝ → ℝ) (a b : ℝ) : HasStieltjes f (fun _ => 1) a b 0 := by
  intro ε t
  refine ⟨1,one_pos,fun p hp r hr => ?_⟩
  clear hp
  suffices r = 0 by simpa [this] using t
  clear t
  induction p generalizing r with
  | point => exact hr
  | cell => obtain ⟨_,_,rfl⟩ := hr; ring
  | join _ _ i j =>
    obtain ⟨_,_,l,k,rfl⟩ := hr
    rw [i _ l,j _ k,add_zero]
abbrev ConstantIntegratorAnnihilatesArbitraryIntegrands := answer_3_1_16_a -- 563:76-77

theorem exercise_3_1_16_a : ∃ f g, ¬ Bd f 0 1 ∧ HasStieltjes f g 0 1 0 := by
  refine ⟨fun x => 1/x,_,?_,answer_3_1_16_a _ _ _⟩
  rintro ⟨m,M,h⟩
  let t := |M|+1
  have j : 1 ≤ t := by unfold t; simp
  have w := (h (1/t) ⟨by positivity,one_div_le_one_div_of_le one_pos j |>.trans (by norm_num)⟩).2
  simp only [one_div,inv_inv] at w
  unfold t at w; linarith [le_abs_self M]
abbrev UnboundedReciprocalAgainstConstant := exercise_3_1_16_a -- 136:65-69

private theorem rs_bdd (p : Part a b) (i : StrictMonoOn g (Icc a b))
    (h : ∀ v, rsTag p f g v → r ≤ v ∧ v ≤ s) : Bd f a b := by
  induction p generalizing r s with
  | point x => exact (point f x).1.2.1
  | @cell x y e =>
    have k := sub_pos.mpr (i (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le) e)
    refine ⟨r/(g y-g x),s/(g y-g x),fun z hz => ?_⟩
    obtain ⟨l,u⟩ := h _ ⟨z,hz,rfl⟩
    exact ⟨(div_le_iff₀ k).mpr l,(le_div_iff₀ k).mpr u⟩
  | join p q l u =>
    obtain ⟨x,hx⟩ := rs_exists p f g
    obtain ⟨y,hy⟩ := rs_exists q f g
    refine Bd.join (l (r := r-y) (s := s-y) (i.mono (Icc_subset_Icc le_rfl q.le)) ?_)
      (u (r := r-x) (s := s-x) (i.mono (Icc_subset_Icc p.le le_rfl)) ?_)
    · intro v hv; obtain ⟨k,j⟩ := h _ ⟨_,_,hv,hy,rfl⟩; constructor <;> linarith
    · intro v hv; obtain ⟨k,j⟩ := h _ ⟨_,_,hx,hv,rfl⟩; constructor <;> linarith

theorem exercise_3_1_16_b (e : a ≤ b) (i : StrictMonoOn g (Icc a b))
    (h : HasStieltjes f g a b v) : Bd f a b := by
  obtain ⟨δ,k,H⟩ := h 1 one_pos
  obtain ⟨p,t⟩ := smallGrid e k
  apply rs_bdd (r := v-1) (s := v+1) p i
  intro x hx; obtain ⟨l,r⟩ := abs_lt.mp (H p t x hx); constructor <;> linarith
abbrev StrictIntegratorForcesBoundedIntegrand := @exercise_3_1_16_b -- 136:70-71

def exercise_3_1_17 (f g : ℝ → ℝ) (a b : ℝ) (_ : Bd f a b) (_ : MonotoneOn g (Icc a b)) :=
  (sSup (range fun p : Part a b => cellTotal p fun x y => lo f x y*(g y-g x)),
   sInf (range fun p : Part a b => cellTotal p fun x y => hi f x y*(g y-g x)))
abbrev StieltjesDarbouxEnvelopes := exercise_3_1_17 -- 137:3-5

def variation (g : ℝ → ℝ) (p : Part a b) := cellTotal p fun x y => |g y-g x|
def p144_l70 (g : ℝ → ℝ) (a b : ℝ) := ∃ K : ℝ, ∀ p : Part a b, variation g p ≤ K
abbrev FiniteVariation := p144_l70 -- 144:70-76
def p144_l76 (g : ℝ → ℝ) (a b : ℝ) := sSup (range fun p : Part a b => variation g p)
abbrev TotalVariation := p144_l76 -- 144:76-77

theorem p144_l77 (e : a ≤ b) (h : FiniteVariation f a b) :
    IsLeast {K : ℝ | ∀ p : Part a b, variation f p ≤ K} (TotalVariation f a b) := by
  obtain ⟨K,H⟩ := h
  have i : BddAbove (range fun p : Part a b => variation f p) :=
    ⟨K,by rintro _ ⟨p,rfl⟩; exact H p⟩
  exact ⟨fun p => le_csSup i ⟨p,rfl⟩,fun _ k =>
    csSup_le ⟨_,single e,rfl⟩ (by rintro _ ⟨p,rfl⟩; exact k p)⟩
abbrev TotalVariationIsLeastBound := @p144_l77 -- 144:76-77

theorem var_single (g : ℝ → ℝ) (e : a ≤ b) : variation g (single e) = |g b-g a| := by
  unfold single
  split
  · subst b; simp [variation,cellTotal]
  · rfl

theorem exercise_3_2_7_a (h : FiniteVariation f a b) : Bd f a b := by
  obtain ⟨K,k⟩ := h
  refine ⟨f a-K,f a+K,fun x hx => ?_⟩
  have l := k ((single hx.1).join (single hx.2))
  change variation f (single hx.1) + variation f (single hx.2) ≤ K at l
  rw [var_single,var_single] at l
  obtain ⟨u,v⟩ := abs_le.mp (show |f x-f a| ≤ K by linarith [abs_nonneg (f b-f x)])
  constructor <;> linarith
abbrev VariationBoundsAllValues := @exercise_3_2_7_a -- 145:3-4

private theorem pair_variation (p : Part a b) (hp : p.fine d) (hr : p.tag f r)
    (hs : p.tag f s) : ∃ q : Part a b, |r-s| ≤ variation f q*d := by
  induction p generalizing r s with
  | point x => exact ⟨.point x,by simp [variation,cellTotal,show r = 0 from hr,show s = 0 from hs]⟩
  | @cell x y e =>
    obtain ⟨z,hz,rfl⟩ := hr; obtain ⟨w,hw,rfl⟩ := hs
    have m : ∃ q : Part x y, |f z-f w| ≤ variation f q := by
      rcases le_total w z with l|l
      · refine ⟨(single hw.1).join ((single l).join (single hz.2)),?_⟩
        change _ ≤ variation f (single hw.1)+(variation f (single l)+variation f (single hz.2))
        rw [var_single,var_single,var_single]; linarith [abs_nonneg (f w-f x),abs_nonneg (f y-f z)]
      · refine ⟨(single hz.1).join ((single l).join (single hw.2)),?_⟩
        change _ ≤ variation f (single hz.1)+(variation f (single l)+variation f (single hw.2))
        rw [var_single,var_single,var_single,abs_sub_comm (f z)]
        linarith [abs_nonneg (f z-f x),abs_nonneg (f y-f w)]
    obtain ⟨q,t⟩ := m
    rw [← sub_mul,abs_mul,abs_of_pos (sub_pos.mpr e)]
    exact ⟨q,mul_le_mul t (show y-x < d from hp).le (sub_nonneg.mpr e.le) ((abs_nonneg _).trans t)⟩
  | join p q i j =>
    obtain ⟨_,_,l,k,rfl⟩ := hr; obtain ⟨_,_,m,n,rfl⟩ := hs
    obtain ⟨u,x⟩ := i hp.1 l m; obtain ⟨v,y⟩ := j hp.2 k n
    refine ⟨u.join v,?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add x y).trans_eq (add_mul _ _ _).symm)

theorem exercise_3_2_7_b (e : a ≤ b) (h : FiniteVariation f a b) : RI f a b := by
  have B := exercise_3_2_7_a h
  obtain ⟨K,k⟩ := h
  apply integrableOfSmallGaps B
  intro ε t
  obtain ⟨d,i,j⟩ := smallProduct K t
  obtain ⟨p,hp⟩ := smallGrid e i
  refine ⟨p,lt_of_le_of_lt (sub_le_iff_le_add.mpr ?_) j⟩
  apply (theorem_3_1_4_a B p).2
  intro r hr
  apply sub_le_iff_le_add'.mp
  apply (theorem_3_1_4_b B p).2
  intro s hs
  obtain ⟨q,w⟩ := pair_variation p hp hr hs
  linarith [le_abs_self (r-s),mul_le_mul_of_nonneg_right (k q) i.le]
abbrev VariationControlsDarbouxGap := @exercise_3_2_7_b -- 145:5-7

private theorem on_one (e : a ≤ b) (h : b-a < d) (t : c ∈ Icc a b) :
    (single e).fine d ∧ rsTag (single e) f g (f c*(g b-g a)) := by
  unfold single
  split
  · subst b; exact ⟨trivial,by simp [rsTag]⟩
  · exact ⟨h,c,t,rfl⟩

theorem p145_l09 (p : Part a b) (hp : p.fine d) (h : rsTag p g f v) :
    ∃ q : Part a b, q.fine d ∧ ∃ u, rsTag q f g u ∧ v+u = f b*g b-f a*g a := by
  induction p generalizing v with
  | point x => exact ⟨.point x,trivial,0,rfl,by rw [show v = 0 from h]; ring⟩
  | @cell x y e =>
    obtain ⟨t,ht,rfl⟩ := h
    change y-x < d at hp
    obtain ⟨i,l⟩ := on_one (f := f) (g := g) ht.1 (by linarith [ht.2]) (left_mem_Icc.mpr ht.1)
    obtain ⟨j,r⟩ := on_one (f := f) (g := g) ht.2 (by linarith [ht.1]) (right_mem_Icc.mpr ht.2)
    exact ⟨(single ht.1).join (single ht.2),⟨i,j⟩,_,⟨_,_,l,r,rfl⟩,by ring⟩
  | join p q i j =>
    obtain ⟨_,_,l,r,rfl⟩ := h
    obtain ⟨u,hu,_,m,x⟩ := i hp.1 l
    obtain ⟨w,hw,_,n,y⟩ := j hp.2 r
    exact ⟨u.join w,⟨hu,hw⟩,_,⟨_,_,m,n,rfl⟩,by linarith⟩
abbrev SplitAtEachTagAndTelescope := @p145_l09 -- 145:9-17

theorem p145_l10 (f g : ℝ → ℝ) (x c : ℕ → ℝ) (n : ℕ)
    (l : c 0 = x 0) (r : c (n+1) = x n) :
    (∑ i ∈ Finset.range n, g (c (i+1))*(f (x (i+1))-f (x i))) +
      (∑ i ∈ Finset.range (n+1), f (x i)*(g (c (i+1))-g (c i))) =
      g (x n)*f (x n)-g (x 0)*f (x 0) := by
  rw [Finset.sum_range_succ,← add_assoc,← Finset.sum_add_distrib]
  have e (i : ℕ) : g (c (i+1))*(f (x (i+1))-f (x i))+f (x i)*(g (c (i+1))-g (c i)) =
      f (x (i+1))*g (c (i+1))-f (x i)*g (c i) := by ring
  simp only [e]
  rw [Finset.sum_range_sub (fun i => f (x i)*g (c i)),l,r]; ring
abbrev DualTagsFiniteIdentity := p145_l10 -- 145:9-17

theorem exercise_3_2_8 (h : HasStieltjes f g a b v) :
    HasStieltjes g f a b (f b*g b-f a*g a-v) := by
  intro ε t
  obtain ⟨d,k,H⟩ := h ε t
  refine ⟨d,k,fun p hp r hr => ?_⟩
  obtain ⟨q,hq,s,hs,w⟩ := p145_l09 p hp hr
  obtain ⟨l,u⟩ := abs_lt.mp (H q hq s hs)
  rw [abs_lt]; constructor <;> linarith
abbrev StieltjesIntegrationByParts := @exercise_3_2_8 -- 145:8-28

end Trench.IntroductionToRealAnalysis.Chapter03
