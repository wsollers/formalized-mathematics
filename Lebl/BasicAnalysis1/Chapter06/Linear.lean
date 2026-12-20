import Lebl.BasicAnalysis1.Chapter06.Picard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Real Chapter04 Chapter05
open scoped Topology
variable {I : Set ℝ} {c y x h a b : ℝ} {p q f : ℝ → ℝ}

theorem primitiveOn (s : I.OrdConnected) (i : c ∈ I) (u : ContinuousOn p I) :
    DerivativesOn (area p c) p I := by
  intro x hx
  have left : ∃ a ∈ I, a ≤ c ∧ a ≤ x ∧ Ici a ∈ 𝓝[I] x := by
    by_cases h : ∃ t ∈ I, t < x
    · obtain ⟨t,ht,k⟩ := h
      exact ⟨min t c,by rcases min_choice t c with j|j <;> rw [j] <;> assumption,
        min_le_right ..,(min_le_left ..).trans k.le,
        mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ((min_le_left ..).trans_lt k))⟩
    push Not at h
    exact ⟨x,hx,h c i,le_rfl,mem_of_superset self_mem_nhdsWithin (fun t => h t)⟩
  have right : ∃ b ∈ I, c ≤ b ∧ x ≤ b ∧ Iic b ∈ 𝓝[I] x := by
    by_cases h : ∃ t ∈ I, x < t
    · obtain ⟨t,ht,k⟩ := h
      exact ⟨max t c,by rcases max_choice t c with j|j <;> rw [j] <;> assumption,
        le_max_right ..,k.le.trans (le_max_left ..),
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (k.trans_le (le_max_left ..)))⟩
    push Not at h
    exact ⟨x,hx,h c i,le_rfl,mem_of_superset self_mem_nhdsWithin (fun t => h t)⟩
  obtain ⟨a,ha,l,v,m⟩ := left
  obtain ⟨b,hb,r,w,n⟩ := right
  exact (exercise_5_3_4 (u.mono (s.out ha hb)) ⟨l,r⟩ x ⟨v,w⟩).mono_of_mem_nhdsWithin
    (inter_mem m n)

theorem p246_l28_corrected (s : I.OrdConnected) (i : c ∈ I) (u : ContinuousOn p I) (y : ℝ) :
    Solves (fun t => p t.1) I univ c y (fun x => y+area p c x) ∧
    ∀ f, Solves (fun t => p t.1) I univ c y f → ∀ x ∈ I, f x = y+area p c x := by
  refine ⟨⟨fun _ _ => trivial,by simp [(point p c).2],fun x hx =>
    (primitiveOn s i u x hx).const_add y⟩,fun f k x hx => ?_⟩
  simpa [k.2.1] using p240_l03 s (g := p) k.2.2 u i hx
abbrev TimeOnlyEquation := @p246_l28_corrected

def linLaw (p q : ℝ → ℝ) : Law := fun t => q t.1-p t.1*t.2
def p252_l46 (p q : ℝ → ℝ) (c y x : ℝ) :=
  exp (-area p c x)*(area (fun t => exp (area p c t)*q t) c x+y)
abbrev IntegratingFactorFormula := p252_l46

theorem exercise_6_3_6 (s : I.OrdConnected) (i : c ∈ I) (u : ContinuousOn p I)
    (v : ContinuousOn q I) (y : ℝ) :
    Solves (linLaw p q) I univ c y (IntegratingFactorFormula p q c y) ∧
    ∀ f, Solves (linLaw p q) I univ c y f → EqOn f (IntegratingFactorFormula p q c y) I := by
  let W := fun t => exp (area p c t)*q t
  have d := primitiveOn s i u
  have j : ContinuousOn W I := (Real.continuous_exp.comp_continuousOn (HasDerivWithinAt.continuousOn d)).mul v
  have k := primitiveOn s i j
  refine ⟨⟨fun _ _ => trivial,?_,fun x hx => ?_⟩,fun f z x hx => ?_⟩
  · change exp (-area p c c)*(area W c c+y) = y
    simp [(point p c).2,(point W c).2]
  · convert! (d x hx).neg.exp.mul ((k x hx).add_const y) using 1
    unfold along linLaw IntegratingFactorFormula p252_l46
    dsimp [W]
    rw [exp_neg]
    field_simp [(exp_pos (area p c x)).ne']
    <;> ring
  · have l : DerivativesOn (fun t => exp (area p c t)*f t) W I := by
      intro t ht
      convert! (d t ht).exp.mul (z.2.2 t ht) using 1
      simp only [W,along,linLaw]
      ring
    have r := p240_l03 s l j i hx
    simp only [(point p c).2,exp_zero,one_mul,z.2.1] at r
    change f x = exp (-area p c x)*(area W c x+y)
    rw [add_comm,← r,exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']
abbrev GlobalLinearEquation := @exercise_6_3_6

theorem p246_l26 : Solves (fun t => t.1*(1-t.2)) univ univ 1 (3/10)
    (fun x => 1-(7/10)*exp ((1-x^2)/2)) := by
  refine ⟨fun _ _ => trivial,by norm_num,fun x _ => ?_⟩
  apply HasDerivAt.hasDerivWithinAt
  convert ((((((hasDerivAt_id' x).fun_pow 2).const_sub 1).div_const 2).exp).const_mul
    (7/10)).const_sub 1 using 1
  simp [along]; ring
abbrev SlopeFieldCurve := p246_l26

theorem expUnique (s : I.OrdConnected) (i : c ∈ I) (y : ℝ) :
    Solves Prod.snd I univ c y (fun x => y*exp (x-c)) ∧
    ∀ f, Solves Prod.snd I univ c y f → EqOn f (fun x => y*exp (x-c)) I := by
  have l : Solves Prod.snd I univ c y (fun x => y*exp (x-c)) := by
    refine ⟨fun _ _ => trivial,by simp,fun x _ => ?_⟩
    simpa [along] using (((hasDerivAt_id' x).sub_const c).exp.const_mul y).hasDerivWithinAt
      (s := I)
  have k : linLaw (fun _ => -1) (fun _ => 0) = Prod.snd := by ext; simp [linLaw]
  have v := exercise_6_3_6 s i (p := fun _ => -1) (q := fun _ => 0)
    continuousOn_const continuousOn_const y
  rw [k] at v
  exact ⟨l,fun f z => (v.2 f z).trans (v.2 _ l).symm⟩

theorem example_6_3_3 (a b d e : ℝ) (i : (0:ℝ) ∈ Ioo a b) (j : (1:ℝ) ∈ Ioo d e) :
    Vertical Prod.snd (Icc a b) (Icc d e) 1 ∧
    (∃ h : ℝ, 0 < h ∧ win 0 h ⊆ Icc a b ∧ UniqueIVP Prod.snd (win 0 h) (Icc d e) 0 1) ∧
    Solves Prod.snd univ univ 0 1 exp ∧ ∀ f, Solves Prod.snd univ univ 0 1 f → f = exp := by
  have w : Vertical Prod.snd (Icc a b) (Icc d e) 1 := fun _ _ _ _ _ _ => by simp
  refine ⟨w,theorem_6_3_2 i j continuous_snd.continuousOn ⟨1,w⟩,
    ⟨fun _ _ => trivial,exp_zero,fun x _ => (hasDerivAt_exp x).hasDerivWithinAt⟩,fun f k => ?_⟩
  ext x
  simpa using (expUnique ordConnected_univ (mem_univ (0:ℝ)) 1).2 f k (mem_univ x)
abbrev LocalAndGlobalExponential := example_6_3_3

theorem exercise_6_3_7 (c y : ℝ) (i : 0 < h) (j : h < 1/2) :
    ∃ r M, PicardBox Prod.snd (win y r) c y r M 1 ∧ h ≤ GuaranteedRadius r M 1 ∧
      UniqueIVP Prod.snd (win c h) (win y r) c y := by
  have k : 0 < 1-2*h := by linarith
  let r := h + h*|y|/(1-2*h)
  have l : h ≤ r := le_add_of_nonneg_right (by positivity)
  have p := i.trans_le l
  have B : PicardBox Prod.snd (win y r) c y r (|y|+r) 1 := by
    refine ⟨p,by positivity,zero_le_one,Subset.rfl,continuous_snd.continuousOn,fun z hz => ?_,
      fun _ _ _ _ _ _ => by simp⟩
    have u := abs_add_le y (z.2-y)
    rw [show y+(z.2-y) = z.2 by ring] at u
    exact u.trans (by linarith [winIff.mp hz.2])
  have w : h ≤ GuaranteedRadius r (|y|+r) 1 := by
    refine le_min l ((le_div_iff₀ (by positivity)).mpr ?_)
    have v : (r-h)*(1-2*h) = h*|y| := by
      unfold r; rw [add_sub_cancel_left,div_mul_cancel₀ _ k.ne']
    nlinarith [mul_pos i k]
  obtain ⟨f,_,s,_⟩ := p249_l131 B
  have z : Solves Prod.snd (win c h) (win y r) c y f :=
    ⟨fun _ hx => s.1 (winSub c w hx),s.2.1,fun _ hx => (s.2.2 _ (winSub c w hx)).mono (winSub c w)⟩
  have t := (expUnique ordConnected_Icc (winCenter c i.le) y).2
  exact ⟨r,_,B,w,f,z,fun g v => (t f ⟨fun _ _ => trivial,z.2⟩).trans
    (t g ⟨fun _ _ => trivial,v.2⟩).symm⟩
abbrev ArbitraryCenterHalfRadius := @exercise_6_3_7

theorem p250_l20 (i : 0 < a) (j : 1+a ≤ b) :
    GuaranteedRadius a b 1 < 1/2 :=
  (min_le_right ..).trans_lt ((div_lt_iff₀ (by linarith : 0 < b+1*a)).mpr (by linarith))
abbrev ExponentialProofRadiusCeiling := @p250_l20

theorem p250_l23 (i : 0 < h) (u : Solves Prod.snd (win 0 h) univ 0 1 f)
    {g : ℝ → ℝ} (v : Solves Prod.snd (win h h) univ h (f h) g) :
    EqOn f g (Icc 0 h) := by
  have a : Icc 0 h ⊆ win 0 h := Icc_subset_Icc (by linarith) (by linarith)
  have b : Icc 0 h ⊆ win h h := Icc_subset_Icc (by linarith) (by linarith)
  have t := (expUnique ordConnected_Icc (right_mem_Icc.mpr i.le) (f h)).2
  exact (t f ⟨fun _ _ => trivial,rfl,fun _ j => (u.2.2 _ (a j)).mono a⟩).trans
    (t g ⟨fun _ _ => trivial,v.2.1,fun _ j => (v.2.2 _ (b j)).mono b⟩).symm
abbrev OverlapOfExponentialSolutions := @p250_l23

-- Reflection supplies an integrating factor without assuming a global exponential.
theorem reflectedProduct {g : ℝ → ℝ} (i : |x| < h) (u : f 0 = 1) (v : g 0 = 1)
    (df : ∀ t, |t| < h → HasDerivAt f (f t) t) (dg : ∀ t, |t| < h → HasDerivAt g (g t) t) :
    f x * g (-x) = 1 := by
  have d : DerivativesOn (fun t => f t*g (-t)) (fun _ => 0) (Ioo (-h) h) := by
    intro t ht
    have p := abs_lt.mpr ht
    have k := dg (-t) (by rwa [abs_neg])
    apply HasDerivAt.hasDerivWithinAt
    convert! (df t p).mul (k.comp t (hasDerivAt_id' t).neg) using 1
    simp [Function.comp_def]
    <;> ring
  have l := (abs_nonneg _).trans_lt i
  simpa [u,v] using proposition_4_2_6 ordConnected_Ioo d (abs_lt.mp i)
    (show (0:ℝ) ∈ Ioo (-h) h from ⟨neg_neg_of_pos l,l⟩)

theorem agreeNormalized {g : ℝ → ℝ} (i : |x| < a) (j : |x| < b)
    (u : f 0 = 1) (v : g 0 = 1) (df : ∀ t, |t| < a → HasDerivAt f (f t) t)
    (dg : ∀ t, |t| < b → HasDerivAt g (g t) t) : f x = g x := by
  have l := reflectedProduct (lt_min i j) u v
    (fun _ ht => df _ (lt_min_iff.mp ht).1) (fun _ ht => dg _ (lt_min_iff.mp ht).2)
  have r := reflectedProduct j v v dg dg
  exact mul_right_cancel₀ (right_ne_zero_of_mul (r.trans_ne one_ne_zero)) (l.trans r.symm)

theorem p250_l25 : ∃! g : ℝ → ℝ, g 0 = 1 ∧ ∀ x, HasDerivAt g (g x) x := by
  obtain ⟨h,p,_,f,s,_⟩ := theorem_6_3_2
    (show (0:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Ioo 0 2 by constructor <;> norm_num)
    (F := Prod.snd) continuous_snd.continuousOn ⟨1,fun _ _ _ _ _ _ => by simp⟩
  let r := fun n => h * Chapter02.idx n
  let u := fun (n : ℕ) (t : ℝ) => (f (t / Chapter02.idx n))^(n+1)
  have z (n) : u n 0 = 1 := by simp [u,s.2.1]
  have d (n t) (ht : |t| < r n) : HasDerivAt (u n) (u n t) t := by
    have l := Chapter02.idxPos n
    have i : |t / Chapter02.idx n| < h := by
      rw [abs_div,abs_of_pos l]; exact (div_lt_iff₀ l).mpr ht
    have m := abs_lt.mp i
    have j := (s.2.2 _ (winIff.mpr (by simpa only [sub_zero] using i.le))).hasDerivAt
      (Icc_mem_nhds (by simpa using m.1) (by simpa using m.2))
    convert! (j.comp t ((hasDerivAt_id' t).div_const (Chapter02.idx n))).fun_pow (n+1) using 1
    simp only [u,along,Function.comp_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    change _ = Chapter02.idx n * _ * (_ * (1 / Chapter02.idx n))
    field_simp
    <;> ring
  have cover (x : ℝ) : ∃ n, |x| < r n := by
    obtain ⟨n,i⟩ := (Chapter02.idxTop.eventually (eventually_gt_atTop (|x|/h))).exists
    exact ⟨n,by rw [show r n = Chapter02.idx n*h from mul_comm ..]; exact (div_lt_iff₀ p).mp i⟩
  choose N hN using cover
  let g := fun x => u (N x) x
  have dg (t) : HasDerivAt g (g t) t := by
    refine (d (N t) t (hN t)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (hN t))] with x hx
    exact agreeNormalized (f := u (N x)) (g := u (N t)) (hN x) hx (z _) (z _) (d _) (d _)
  refine ⟨g,⟨z _,dg⟩,fun v hv => funext fun x => ?_⟩
  exact agreeNormalized (f := v) (g := u (N x)) (hN x) (hN x) hv.1 (z _) (fun t _ => hv.2 t) (d (N x))
abbrev ContinuePicardExponential := p250_l25

end Lebl.BasicAnalysis1.Chapter06
