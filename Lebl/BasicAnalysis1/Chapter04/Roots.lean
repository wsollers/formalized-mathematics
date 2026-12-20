import Lebl.BasicAnalysis1.Chapter04.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology
variable {n : ℕ} {x ε M : ℝ}

def root (n : ℕ) (x : ℝ) := x ^ ((n : ℝ)⁻¹)
def p177_l79 (m : ℤ) (n : ℕ) (x : ℝ) := (root n x)^m
abbrev PowerViaChosenRoot := p177_l79

theorem p178_l03 (hn : 0 < n) (hx : 0 ≤ x) :
    0 ≤ root n x ∧ root n x ^ n = x ∧ ∀ y : ℝ, 0 ≤ y → y^n = x → y = root n x := by
  refine ⟨rpow_nonneg hx _, rpow_inv_natCast_pow hx hn.ne',fun y hy e => ?_⟩
  rw [← e,root,pow_rpow_inv_natCast hy hn.ne']
abbrev NonnegativeRootIncludingZero := @p178_l03

theorem p178_l10 (hn : 0 < n) (he : ε ∈ Ioo (0:ℝ) 1) (hm : 1 < M)
    (hx : x ∈ Ioo ε M) :
    ε^n ≤ ε ∧ M ≤ M^n ∧ x ∈ (fun y => y^n) '' Icc ε M := by
  have a := pow_le_of_le_one he.1.le he.2.le hn.ne'
  have b := le_self_pow₀ hm.le hn.ne'
  exact ⟨a,b,intermediate_value_Icc (hx.1.trans hx.2).le
    (continuousOn_id.pow n) ⟨a.trans hx.1.le,hx.2.le.trans b⟩⟩
abbrev RootBracketingByPowers := @p178_l10

theorem derivativePower (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y^n) (n*x^(n-1)) x := by
  simpa using (hasDerivAt_id' x).fun_pow n

theorem p178_l04 (hn : 0 < n) :
    StrictMonoOn (fun y : ℝ => y^n) (Ioi 0) ∧
      (fun y : ℝ => y^n) '' (Ioi 0) = Ioi 0 ∧
      ∀ y ∈ Ioi (0:ℝ), 0 < (n:ℝ)*y^(n-1) := by
  have d : DerivativesOn (fun y => y^n) (fun y => n*y^(n-1)) (Ioi 0) :=
    fun y _ => (derivativePower n y).hasDerivWithinAt
  have p : ∀ y ∈ Ioi (0:ℝ), 0 < (n:ℝ)*y^(n-1) :=
    fun y h => mul_pos (by positivity) (pow_pos h _)
  refine ⟨exercise_4_2_6 ordConnected_Ioi d p,Subset.antisymm ?_ ?_,p⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact pow_pos (mem_Ioi.mp hy) _
  · intro x hx
    change 0 < x at hx
    let ε := min x 1 / 2
    let M := max x 1 + 1
    have l : ε ∈ Ioo (0:ℝ) 1 := ⟨by unfold ε; positivity,by unfold ε; linarith [min_le_right x 1]⟩
    have r : 1 < M := by unfold M; linarith [le_max_right x 1]
    have m : x ∈ Ioo ε M := ⟨by unfold ε; linarith [min_le_left x 1],
      by unfold M; linarith [le_max_left x 1]⟩
    obtain ⟨y,hy,e⟩ := (p178_l10 hn l r m).2.2
    exact ⟨y,l.1.trans_le hy.1,e⟩
abbrev PositivePowerOrderAndRange := @p178_l04

theorem corollary_4_4_3 (hn : 0 < n) :
    (∀ x : ℝ, 0 ≤ x → ∃! y : ℝ, 0 ≤ y ∧ y^n = x) ∧ MapsTo (root n) (Ioi 0) (Ioi 0) ∧
    DerivativesOn (root n) (fun x => 1/((n:ℝ)*root n x^(n-1))) (Ioi 0) ∧
    ContinuousOn (fun x => 1/((n:ℝ)*root n x^(n-1))) (Ioi 0) ∧
    ∀ x ∈ Ioi (0:ℝ), 1/((n:ℝ)*root n x^(n-1)) = (1/n)*PowerViaChosenRoot (1-(n:ℤ)) n x := by
  obtain ⟨s,e,p⟩ := p178_l04 hn
  have l : LeftInvOn (root n) (fun y => y^n) (Ioi 0) :=
    fun _ h => pow_rpow_inv_natCast (le_of_lt h) hn.ne'
  have d := p176_l25 (.inr (.inl ⟨0,.inr rfl⟩)) (.inl s) l
    (F := fun y => n*y^(n-1)) (fun y _ => (derivativePower n y).hasDerivWithinAt)
    (by fun_prop) (fun y hy => (p y hy).ne')
  rw [e] at d
  refine ⟨fun x hx => ?_,fun x hx => rpow_pos_of_pos hx _,d.1,d.2,fun x _ => ?_⟩
  · obtain ⟨a,b,c⟩ := p178_l03 hn hx
    exact ⟨root n x,⟨a,b⟩,fun y m => c y m.1 m.2⟩
  · unfold PowerViaChosenRoot p177_l79
    rw [show 1-(n:ℤ) = -((n-1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,one_div,one_div,
      mul_inv_rev,mul_comm]
abbrev ContinuousPositiveRootDerivative := @corollary_4_4_3

theorem exercise_4_4_3 (hn : 0 < n) (e : Even n) :
    (∀ x : ℝ, 0 < x → ∃! y : ℝ, y < 0 ∧ y^n = x) ∧
    ∀ x : ℝ, 0 < x → -root n x < 0 ∧ (-root n x)^n = x ∧
      HasDerivAt (fun x => -root n x) (-(1/((n:ℝ)*root n x^(n-1)))) x := by
  obtain ⟨_,m,d,_,_⟩ := corollary_4_4_3 hn
  have br (x : ℝ) (hx : 0 < x) : -root n x < 0 ∧ (-root n x)^n = x :=
    ⟨neg_neg_of_pos (m hx),by rw [e.neg_pow,(p178_l03 hn hx.le).2.1]⟩
  refine ⟨fun x hx => ⟨-root n x,br x hx,fun y h => ?_⟩,fun x hx =>
    ⟨(br x hx).1,(br x hx).2,((d x hx).hasDerivAt (Ioi_mem_nhds hx)).neg⟩⟩
  have a := (p178_l03 hn hx.le).2.2 (-y) (neg_nonneg.mpr h.1.le) (by rw [e.neg_pow,h.2])
  linarith
abbrev NegativeEvenRootAndDerivative := @exercise_4_4_3

def signedRoot (n : ℕ) (x : ℝ) := if x < 0 then -root n (-x) else root n x

theorem oddInverse (h : Odd n) :
    BijOn (fun y : ℝ => y^n) univ univ ∧ InvOn (signedRoot n) (fun y => y^n) univ univ := by
  have hn0 : n ≠ 0 := by obtain ⟨k,rfl⟩ := h; omega
  have r (x : ℝ) : (signedRoot n x)^n = x := by
    unfold signedRoot
    split
    next l => rw [h.neg_pow,(p178_l03 (Nat.pos_of_ne_zero hn0)
      (neg_nonneg.mpr l.le)).2.1,neg_neg]
    next l => exact (p178_l03 (Nat.pos_of_ne_zero hn0) (le_of_not_gt l)).2.1
  exact ⟨⟨fun _ _ => trivial,h.strictMono_pow.injective.injOn,
      fun x _ => ⟨_,mem_univ _,r x⟩⟩,fun y _ => h.strictMono_pow.injective (r (y^n)),fun x _ => r x⟩

theorem exercise_4_4_4 (h : Odd n) (hn : 3 ≤ n) :
    (∀ x : ℝ, ∃! y : ℝ, y^n = x) ∧
    (∀ x ≠ 0, HasDerivAt (signedRoot n) (1/((n:ℝ)*signedRoot n x^(n-1))) x) ∧
    ¬ DifferentiableAt ℝ (signedRoot n) 0 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨b,v⟩ := oddInverse h
  have i : Chapter01.BookInterval univ := .inr (.inr (.inr rfl))
  refine ⟨fun x => ⟨signedRoot n x,v.2 (mem_univ x),fun y e =>
    h.strictMono_pow.injective (e.trans (v.2 (mem_univ x)).symm)⟩,fun x hx => ?_,?_⟩
  · have e : signedRoot n x ^ n = x := v.2 (mem_univ x)
    have k : signedRoot n x ≠ 0 := fun q => hx (by rw [← e,q,zero_pow hn0])
    have w := lemma_4_4_1 i (.inl (h.strictMono_pow.strictMonoOn _)) v.1 (mem_univ (signedRoot n x))
      (derivativePower n _).hasDerivWithinAt
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) (pow_ne_zero _ k))
    rw [b.image_eq,e,hasDerivWithinAt_univ] at w
    exact w
  · have e : signedRoot n 0 = 0 := by
      simpa [zero_pow hn0] using v.1 (mem_univ (0:ℝ))
    have w := exercise_4_4_8_b i (b.symm v.symm) v.symm (mem_univ 0)
      (by rw [e]; simpa [zero_pow (by omega : n-1 ≠ 0)] using
        (derivativePower n 0).hasDerivWithinAt (s := univ))
    exact fun k => w k.differentiableWithinAt
abbrev OddRootSlopeOffOrigin := @exercise_4_4_4

theorem example_4_4_4 :
    (∀ x : ℝ, x ≠ 0 → deriv (fun y => y^2) x ≠ 0) ∧
    RegularInverse (fun x => x^2) (fun x => 2*x) (root 2) (Ioi 0) (Ioi 0) ∧
    ∀ I : Set ℝ, I.OrdConnected → Ioi 0 ⊆ I → I ≠ Ioi 0 →
      ¬ ∃ g F, RegularInverse (fun x => x^2) F g I ((fun x => x^2) '' I) := by
  obtain ⟨s,e,_⟩ := p178_l04 (show 0 < 2 by decide)
  have b := s.injOn.bijOn_image
  rw [e] at b
  obtain ⟨_,m,d,c,_⟩ := corollary_4_4_3 (show 0 < 2 by decide)
  refine ⟨fun x hx => by rw [(example_4_1_2 x).2.deriv]; positivity,
    ⟨b,⟨fun x h => pow_rpow_inv_natCast (le_of_lt h) (by decide),
      fun x h => rpow_inv_natCast_pow (le_of_lt h) (by decide)⟩,m,by simpa using d,by simpa using c⟩,
    fun I o sub ne => ?_⟩
  have z : (0:ℝ) ∈ I := by
    by_contra nz
    apply ne
    exact Subset.antisymm (fun y hy => lt_of_not_ge fun l =>
      nz (o.out hy (sub (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)) ⟨l,zero_le_one⟩)) sub
  have i := intervalOrd.mpr ⟨⟨0,z,1,sub (mem_Ioi.mpr zero_lt_one),zero_ne_one⟩,o⟩
  rintro ⟨g,F,t,v,_,d,_⟩
  have j := (p152_l73 i (Or.inl (show StrictMonoOn (fun x : ℝ => x^2) I by
    intro x hx y hy l
    have nn : 0 ≤ x := by
      by_contra! k
      have eq : x = -x := t.injOn hx (sub (neg_pos.mpr k)) (by ring)
      linarith
    nlinarith [sq_pos_of_pos (sub_pos.mpr l)]) )).mpr (by fun_prop)
  have a := exercise_4_4_8_b j (t.symm v.symm) v.symm (t.mapsTo z)
    (by rw [v.1 z]; simpa using (example_4_1_2 0).2.hasDerivWithinAt (s := I))
  exact a (d _ (t.mapsTo z)).differentiableWithinAt
abbrev MaximalPositiveSquareBranch := example_4_4_4

theorem example_4_4_5 :
    Function.Bijective (fun x : ℝ => x^3) ∧ (∀ x : ℝ, HasDerivAt (fun y => y^3) (3*x^2) x) ∧
    Continuous (fun x : ℝ => 3*x^2) ∧ ¬ DifferentiableAt ℝ (signedRoot 3) 0 ∧
    Tendsto (slope (signedRoot 3) 0) (𝓝[≠] 0) atTop := by
  have h : Odd 3 := by decide
  obtain ⟨b,v⟩ := oddInverse h
  have u := proposition_3_6_6 (.inr (.inr (.inr rfl))) (.inl (h.strictMono_pow.strictMonoOn _)) v.1
  rw [b.image_eq,continuousOn_univ] at u
  have z : signedRoot 3 0 = 0 := by simpa using v.1 (mem_univ (0:ℝ))
  refine ⟨⟨h.strictMono_pow.injective,fun y => ⟨_,v.2 (mem_univ y)⟩⟩,
    fun x => by simpa using derivativePower 3 x,by fun_prop,(exercise_4_4_4 h le_rfl).2.2,?_⟩
  have l : Tendsto (fun y => (signedRoot 3 y)^2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [z] using ((u.tendsto 0).pow 2).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with y m
    exact sq_pos_of_ne_zero (a := signedRoot 3 y) (fun e => m (show y = 0 by
      calc y = signedRoot 3 y ^ 3 := (v.2 (mem_univ y)).symm
           _ = 0 := by simp [e]))
  refine (tendsto_inv_nhdsGT_zero.comp l).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y m
  have e : signedRoot 3 y ^ 3 = y := v.2 (mem_univ y)
  have k : signedRoot 3 y ≠ 0 := fun s => m (show y = 0 by simpa [s] using e.symm)
  rw [slope_def_field,z,sub_zero,sub_zero]
  change ((signedRoot 3 y)^2)⁻¹ = signedRoot 3 y / y
  rw [eq_div_iff (show y ≠ 0 from m)]
  calc ((signedRoot 3 y)^2)⁻¹*y = ((signedRoot 3 y)^2)⁻¹*signedRoot 3 y^3 := congrArg _ e.symm
       _ = signedRoot 3 y := by field_simp
abbrev CubeRootVerticalTangent := example_4_4_5

end Lebl.BasicAnalysis1.Chapter04
