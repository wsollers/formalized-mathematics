import Lebl.BasicAnalysis1.Chapter05.PowerTest
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Filter Set Real
open scoped Topology
variable {a b c ε L : ℝ} {f g : ℝ → ℝ}

theorem p225_l42 : ¬ ∃ L, AtLeft (fun x => 1/x) 0 1 L := by
  have t := exercise_5_5_1.2.2 1 le_rfl
  unfold kernel at t
  simpa using t
abbrev ReciprocalPoleHasNoImproperValue := p225_l42

def cut (f : ℝ → ℝ) (a c b ε : ℝ) := area f a (c-ε)+area f (c+ε) b
def Truncated (f : ℝ → ℝ) (a c b : ℝ) :=
  c ∈ Ioo a b ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), RI f a (c-ε) ∧ RI f (c+ε) b
def p225_l47 (f : ℝ → ℝ) (a c b L : ℝ) :=
  Truncated f a c b ∧ Tendsto (cut f a c b) (𝓝[>] 0) (𝓝 L)
abbrev PrincipalValue := p225_l47

theorem p225_l46 (i : Truncated f a c b) (p : 0 < ε) (l : a ≤ c-ε) (r : c+ε ≤ b) :
    RI f a (c-ε) ∧ RI f (c+ε) b := by
  obtain ⟨δ,⟨u,v⟩,w⟩ := (i.2.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p))).exists
  have j : δ < ε := w
  exact ⟨corollary_5_2_3 u le_rfl l (by linarith),corollary_5_2_3 v (by linarith) r le_rfl⟩
abbrev EveryAdmissibleDeletion := @p225_l46

theorem exercise_5_5_13_c (h : RI f a b) (k : c ∈ Ioo a b) :
    PrincipalValue f a c b (area f a b) := by
  have l : Tendsto (fun ε => c-ε) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_sub c
  have r : Tendsto (fun ε => c+ε) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_add c
  have i := l.eventually (Icc_mem_nhds k.1 k.2)
  have j := r.eventually (Icc_mem_nhds k.1 k.2)
  refine ⟨⟨k,?_⟩,?_⟩
  · filter_upwards [i,j] with ε u v
    exact ⟨corollary_5_2_3 h le_rfl u.1 u.2,corollary_5_2_3 h v.1 v.2 le_rfl⟩
  have t := ((theorem_5_3_3 h).1 c (Ioo_subset_Icc_self k)).continuousAt (Icc_mem_nhds k.1 k.2)
  have v := (t.tendsto.comp l).add ((t.tendsto.comp r).const_sub (area f a b))
  rw [add_sub_cancel] at v
  apply v.congr'
  filter_upwards [j] with ε m
  simp [cut,Function.comp,h.diff m (right_mem_Icc.mpr h.1)]
abbrev PrincipalValueOfProperIntegral := @exercise_5_5_13_c

theorem exercise_5_5_13_d (w : ∀ x ∈ Icc (-1:ℝ) 1, f (-x) = -f x)
    (k : ∀ ε ∈ Ioc (0:ℝ) 1, RI f (-1) (-ε) ∧ RI f ε 1) :
    PrincipalValue f (-1) 0 1 0 := by
  refine ⟨⟨by norm_num,?_⟩,tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε i using by simpa using k _ i
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε i
  obtain ⟨l,r⟩ := k _ i
  have t := exercise_5_2_1 r
  have s := p188_l43 t.1 (g := fun x => f (-x))
    (fun x hx => (w x ⟨by linarith [i.1,hx.1],hx.2⟩).symm)
  have v := reflection l s.1
  simp only [cut,zero_sub,zero_add]
  linarith [t.2,s.2]
abbrev SymmetricOddPrincipalValue := @exercise_5_5_13_d

theorem reciprocalCuts (h : ε ∈ Ioc (0:ℝ) 1) :
    RI (fun x => 1/x) (-1) (-ε) ∧ RI (fun x => 1/x) ε 1 := by
  constructor
  · exact lemma_5_2_7 (neg_le_neg h.2)
      (continuousOn_const.div continuousOn_id fun _ hx => (hx.2.trans_lt (neg_neg_of_pos h.1)).ne)
  exact lemma_5_2_7 h.2 (continuousOn_const.div continuousOn_id fun _ hx => (h.1.trans_le hx.1).ne')

theorem exercise_5_5_13_a : PrincipalValue (fun x => 1/x) (-1) 0 1 0 :=
  exercise_5_5_13_d (fun _ _ => by simp) fun _ => reciprocalCuts
abbrev ReciprocalPrincipalValue := exercise_5_5_13_a

theorem exercise_5_5_13_b :
    Tendsto (fun ε => area (fun x => 1/x) (-1) (-ε)+area (fun x => 1/x) (2*ε) 1)
      (𝓝[>] 0) (𝓝 (-log 2)) ∧ -log 2 ≠ 0 := by
  refine ⟨tendsto_const_nhds.congr' ?_,neg_ne_zero.mpr (log_pos (by norm_num : (1:ℝ) < 2)).ne'⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε i
  have j := (reciprocalCuts i).1
  have h := primitive (neg_le_neg i.2) (F := log) (f := fun x => 1/x)
    (continuousOn_const.div continuousOn_id fun _ hx => (hx.2.trans_lt (neg_neg_of_pos i.1)).ne)
    (fun _ hx => by simpa using hasDerivAt_log (hx.2.trans_lt (neg_neg_of_pos i.1)).ne)
  rw [h,p207_l44 (by linarith [i.1] : 0 < 2*ε) zero_lt_one,log_mul (by norm_num) i.1.ne',
    log_neg_eq_log,log_neg_eq_log]; ring
abbrev AsymmetricDeletionChangesAnswer := exercise_5_5_13_b

theorem cutSum (h : PrincipalValue f a c b L)
    (k : PrincipalValue g a c b ε) :
    PrincipalValue (fun x => f x+g x) a c b (L+ε) := by
  refine ⟨⟨h.1.1,?_⟩,(h.2.add k.2).congr' ?_⟩
  · filter_upwards [h.1.2,k.1.2] with _ u v
    exact ⟨(exercise_5_2_2 u.1 v.1).1,(exercise_5_2_2 u.2 v.2).1⟩
  filter_upwards [h.1.2,k.1.2] with _ u v
  unfold cut
  rw [(exercise_5_2_2 u.1 v.1).2,(exercise_5_2_2 u.2 v.2).2]; ring

theorem exercise_5_5_13_e (h : ContinuousOn f (Icc (-1) 1)) (d : DifferentiableAt ℝ f 0) :
    PrincipalValue (fun x => f x/x) (-1) 0 1 (area (dslope f 0) (-1) 1) := by
  let g := dslope f 0
  let u := fun x => f 0/x
  have t : ContinuousOn g (Icc (-1) 1) := by
    intro x hx
    by_cases e : x = 0
    · subst x; exact (continuousAt_dslope_same.mpr d).continuousWithinAt
    exact (continuousWithinAt_dslope_of_ne e).mpr (h x hx)
  have k := exercise_5_5_13_c (lemma_5_2_7 (by norm_num) t) (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1)
  have w : PrincipalValue u (-1) 0 1 0 := by
    refine exercise_5_5_13_d (fun _ _ => by simp [u,div_neg]) fun x hx => ?_
    obtain ⟨l,r⟩ := reciprocalCuts hx
    simpa [u,div_eq_mul_inv] using And.intro (l.scale (f 0)).1 (r.scale (f 0)).1
  have m := cutSum k w
  rw [add_zero] at m
  have eq (x : ℝ) (n : x ≠ 0) : g x + u x = f x/x := by
    unfold g u; rw [dslope_of_ne _ n,slope_def_field]; field_simp; ring
  have aux : ∀ᶠ s in 𝓝[>] (0:ℝ),
      Has (fun x => f x/x) (-1) (0-s) (area (fun x => g x+u x) (-1) (0-s)) ∧
      Has (fun x => f x/x) (0+s) 1 (area (fun x => g x+u x) (0+s) 1) := by
    filter_upwards [self_mem_nhdsWithin,m.1.2] with s i v
    have p : 0 < s := i
    exact ⟨p188_l43 v.1 fun x hx => eq x (by linarith [hx.2]),
      p188_l43 v.2 fun x hx => eq x (by linarith [hx.1])⟩
  exact ⟨⟨m.1.1,aux.mono fun _ i => ⟨i.1.1,i.2.1⟩⟩,
    m.2.congr' (aux.mono fun _ i => (congrArg₂ (·+·) i.1.2 i.2.2).symm)⟩
abbrev SubtractConstantAtPole := @exercise_5_5_13_e

theorem example_5_5_7 :
    HasTail (fun x => 2/(x^2-1)) 2 (log 3) ∧
    Tendsto (area (fun x => 1/(x-1)) 2) atTop atTop ∧
    Tendsto (area (fun x => 1/(x+1)) 2) atTop atTop := by
  have shift (c : ℝ) (p : -2 < c) (b : ℝ) (e : 2 ≤ b) :
      Has (fun x => 1/(x+c)) 2 b (log (b+c)-log (2+c)) := by
    have t : ContinuousOn (fun x => 1/(x+c)) (Icc 2 b) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const) fun _ hx => by linarith [hx.1]
    exact ⟨lemma_5_2_7 e t,primitive e t (F := fun x => log (x+c))
      fun x hx => ((hasDerivAt_id' x).add_const c).log (by linarith [hx.1])⟩
  have div (c : ℝ) (p : -2 < c) : Tendsto (area (fun x => 1/(x+c)) 2) atTop atTop := by
    have i := tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
    apply (tendsto_atTop_add_const_right atTop (-log (2+c)) i).congr'
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    exact (shift c p x hx).2.symm
  have formula (b : ℝ) (e : 2 ≤ b) :
      Has (fun x => 2/(x^2-1)) 2 b (log (1-2/(b+1))+log 3) := by
    have l := shift (-1) (by norm_num) b e
    have r := shift 1 (by norm_num) b e
    have j := l.1.sub r.1
    have t := p188_l43 j.1 (g := fun x => 2/(x^2-1)) fun x hx => by
      have p : 1 < x := by linarith [hx.1]
      dsimp only
      rw [show x^2-1 = (x+-1)*(x+1) by ring]
      field_simp [show x+-1 ≠ 0 by linarith,show x+1 ≠ 0 by linarith]; ring
    refine ⟨t.1,?_⟩
    rw [t.2,j.2,l.2,r.2,show 1-2/(b+1) = (b+-1)/(b+1) by field_simp [show b+1 ≠ 0 by linarith]; ring,
      log_div (by linarith) (by linarith),show (2:ℝ)+-1 = 1 by norm_num,
      show (2:ℝ)+1 = 3 by norm_num,log_one]; ring
  refine ⟨⟨fun b e => (formula b e).1,?_⟩,by simpa [sub_eq_add_neg] using div (-1) (by norm_num),
    div 1 (by norm_num)⟩
  have z := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id).inv_tendsto_atTop
  have t := ((z.const_mul 2).const_sub 1).log (by norm_num)
  have v := t.add_const (log 3)
  norm_num at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa [div_eq_mul_inv] using (formula x hx).2.symm
abbrev DivergentPartialFractions := example_5_5_7

theorem example_5_5_11 :
    let f := fun x : ℝ => x/|x|
    LocalOn f univ ∧ (∀ x < 0, ∀ y > 0, area f x y = x+y) ∧
    (∀ x < 0, Tendsto (area f x) atTop atTop) ∧ ¬ (∃ L, Whole f L) ∧
    Tendsto (fun y => area f (-y) y) atTop (𝓝 0) := by
  intro f
  have i {x y : ℝ} (l : x ≤ y) (k : y ≤ 0) : Has f x y (x-y) := by
    have t := flat (f := f) l (-1) fun z hz => by
      have n := hz.2.trans_le k
      simp [f,abs_of_neg n,n.ne]
    convert t using 1; ring
  have j {x y : ℝ} (l : x ≤ y) (k : 0 ≤ x) : Has f x y (y-x) := by
    simpa using flat (f := f) l 1 fun z hz => by
      have p := k.trans_lt hz.1
      simp [f,abs_of_pos p,p.ne']
  have m {x y : ℝ} (l : x ≤ 0) (k : 0 ≤ y) : Has f x y (x+y) := by
    simpa using (i l le_rfl).join (j k le_rfl)
  have v (x : ℝ) (l : x < 0) : Tendsto (area f x) atTop atTop :=
    (tendsto_atTop_add_const_left atTop x tendsto_id).congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun _ h => (m l.le h).2.symm)
  refine ⟨?_,fun x l y k => (m l.le k.le).2,v,?_,tendsto_const_nhds.congr' ?_⟩
  · intro x _ y _ e
    rcases le_total y 0 with k|k
    · exact (i e k).1
    rcases le_total 0 x with l|l
    · exact (j e l).1
    exact (m l k).1
  · rintro ⟨_,_,g,k,_⟩
    exact not_tendsto_nhds_of_tendsto_atTop (v (-1) (by norm_num)) _ (k _ trivial)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [(m (neg_nonpos.mpr hx) hx).2]
abbrev BalancedCutoffsCanMislead := example_5_5_11

end Lebl.BasicAnalysis1.Chapter05
