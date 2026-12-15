import Bridger.RealAnalysisConstructive.Chapter04.Steps
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Real.Irrational

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter Chapter02
open scoped Topology

def appendix_4_i_3 (x : ℝ) := ∀ r : ℚ, 0 < |x-r|
abbrev StrongIrr := appendix_4_i_3
theorem p177_l27 (x : ℝ) : StrongIrr x ↔ Irrational x := by
  constructor
  · rintro h ⟨r,rfl⟩; simpa using h r
  · intro h r; exact abs_pos.mpr (sub_ne_zero.mpr (h.ne_rat r))

theorem appendix_4_i_3_a_hint {r s : ℚ} {n : ℕ} (p : 0 < n) (h : 0 < s) (t : s < r^n)
    (k : 0 < r) : root n s < (r:ℝ) := by
  have w : root n s ^ n = (s:ℝ) := Real.rpow_inv_natCast_pow (by exact_mod_cast h.le) p.ne'
  by_contra! u
  have j := pow_le_pow_left₀ (by exact_mod_cast k.le) u n
  rw [w] at j
  exact t.not_ge (by exact_mod_cast j)

theorem appendix_4_i_3_a {s : ℚ} {n : ℕ} (p : 0 < n) (h : 0 < s)
    (w : ∀ r : ℚ, 0 < r → r^n ≠ s) : StrongIrr (root n s) := by
  intro r
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  rcases lt_or_ge 0 r with k|k
  · rcases lt_trichotomy (r^n) s with m|m|m
    · intro t
      have j : root n s ^ n = (s:ℝ) := Real.rpow_inv_natCast_pow (by exact_mod_cast h.le) p.ne'
      rw [t] at j; exact m.ne (by exact_mod_cast j)
    · exact (w r k m).elim
    · exact (appendix_4_i_3_a_hint p h m k).ne
  · exact ((show (r:ℝ) ≤ 0 by exact_mod_cast k).trans_lt
      (show 0 < root n s from Real.rpow_pos_of_pos (by exact_mod_cast h) _)).ne'

theorem p177_l35 : StrongIrr (Real.sqrt 2) ∧ StrongIrr (Real.sqrt 3) :=
  ⟨(p177_l27 _).mpr irrational_sqrt_two,(p177_l27 _).mpr
    (by simpa using (show Nat.Prime 3 by decide).irrational_sqrt)⟩

inductive Known (x : ℝ) : Type
  | rational (q : ℚ) (e : x = q)
  | irrational (h : StrongIrr x)

def p176_l55 {x : ℝ} : Known x → ℝ
  | .rational q _ => 1/(q.den:ℝ)
  | .irrational _ => 0
def p177_l39 := {x : ℝ | 0 < x ∧ Nonempty (Known x)}
abbrev classified := p177_l39
open scoped Classical in
def riemann (x : ℝ) := if h : ∃ q : ℚ, x = q then 1/((h.choose.den:ℕ):ℝ) else 0

theorem p176_l60 {x : ℝ} (i : Known x) : riemann x = p176_l55 i := by
  cases i with
  | rational q e =>
    have h : ∃ q : ℚ, x = q := ⟨q,e⟩
    have k : h.choose = q := by exact_mod_cast h.choose_spec.symm.trans e
    simp only [riemann,dif_pos h,k,p176_l55]
  | irrational t =>
    have h : ¬∃ q : ℚ, x = q := by rintro ⟨q,rfl⟩; simpa using t q
    simp only [riemann,dif_neg h,p176_l55]

theorem p176_l67 (x : ℝ) : riemann x = 0 ↔ StrongIrr x := by
  constructor
  · intro h; apply (p177_l27 _).mpr
    rintro ⟨q,rfl⟩
    rw [p176_l60 (.rational q rfl),p176_l55] at h
    have k : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
    exact (one_div_pos.mpr k).ne' h
  · intro h; exact p176_l60 (.irrational h)

theorem p176_l68 :
    riemann (Real.pi+Real.exp 1) = 0 ↔ Irrational (Real.pi+Real.exp 1) :=
  (p176_l67 _).trans (p177_l27 _)

def p176_l68_obstruction (k : Known (Real.pi+Real.exp 1)) :
    Decidable (Irrational (Real.pi+Real.exp 1)) :=
  match k with
  | .rational q e => isFalse (fun h => h.ne_rat q e)
  | .irrational h => isTrue ((p177_l27 _).mp h)

def low (x : ℝ) (N : ℕ) :=
  {y : ℝ | 0 < |y-x| ∧ |y-x| < 1 ∧ ∃ r : ℚ, y = r ∧ r.den ≤ N}

lemma candidates (x : ℝ) (N : ℕ) : ∃ V : Set ℚ, V.Finite ∧
    ∀ r : ℚ, |(r:ℝ)-x| < 1 → r.den ≤ N → r ∈ V := by
  obtain ⟨m,h⟩ := exists_nat_gt ((|x|+1)*N)
  let U := Icc (-(m:ℤ)) m ×ˢ Icc (1:ℕ) N
  have u : U.Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  refine ⟨_,u.image (fun z => (z.1:ℚ)/z.2),fun r t k => ?_⟩
  have w : (r:ℝ) = (r.num:ℝ)/r.den := Rat.cast_def r
  have d : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have a : |(r:ℝ)| ≤ |x|+1 := by linarith [abs_sub_abs_le_abs_sub (r:ℝ) x]
  have b : |(r.num:ℝ)| ≤ m := by
    rw [w,abs_div,abs_of_pos d,div_le_iff₀ d] at a
    exact a.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast k :
      (r.den:ℝ) ≤ N) (by positivity : 0 ≤ |x|+1)).trans h.le)
  obtain ⟨l,v⟩ := abs_le.mp b
  refine ⟨(r.num,r.den),⟨⟨by exact_mod_cast l,by exact_mod_cast v⟩,r.pos,k⟩,?_⟩
  change (r.num:ℚ)/r.den = r
  exact Rat.num_div_den r

theorem appendix_4_i_3_b_hint (x : ℝ) (N : ℕ) : (low x N).Finite := by
  obtain ⟨V,v,k⟩ := candidates x N
  apply (v.image (fun r : ℚ => (r:ℝ))).subset
  rintro _ ⟨_,t,r,rfl,h⟩
  exact ⟨r,k r t h,rfl⟩

lemma finiteGap {s : Set ℚ} (t : s.Finite) {x : ℝ} (h : Known x) :
    ∃ d > 0, d ≤ 1 ∧ ∀ y ∈ s, 0 < |(y:ℝ)-x| → d ≤ |(y:ℝ)-x| := by
  induction s, t using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert y s _ _ ih =>
    obtain ⟨d,p,q,k⟩ := ih
    have alt : (y:ℝ) = x ∨ 0 < |(y:ℝ)-x| := by
      cases h with
      | irrational a => exact .inr (by rw [abs_sub_comm]; exact a y)
      | rational r e =>
        rw [e]
        by_cases i : y = r
        · exact .inl (by rw [i])
        · exact .inr (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast i)))
    rcases alt with e|e
    · refine ⟨d,p,q,?_⟩
      rintro z (rfl|i) j
      · simp [e] at j
      · exact k z i j
    · refine ⟨_,lt_min p e,(min_le_left _ _).trans q,?_⟩
      rintro z (rfl|i) j
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (k z i j)

theorem p177_l47 {x : ℝ} (i : Known x) (N : ℕ) :
    ∃ d > 0, ∀ r : ℚ, 0 < |(r:ℝ)-x| → |(r:ℝ)-x| < d → N < r.den := by
  obtain ⟨V,v,a⟩ := candidates x N
  obtain ⟨d,q,t,k⟩ := finiteGap v i
  refine ⟨d,q,fun r p u => lt_of_not_ge fun w => ?_⟩
  exact u.not_ge (k r (a r (u.trans_le t) w) p)

theorem p177_l44 {x e : ℝ} (i : Known x) (p : 0 < e) :
    ∃ d > 0, ∀ y, ∀ w : Known y, 0 < |y-x| → |y-x| < d → |p176_l55 w| < e := by
  obtain ⟨N,n⟩ := exists_nat_gt (1/e)
  obtain ⟨d,q,k⟩ := p177_l47 i N
  refine ⟨d,q,fun y w j t => ?_⟩
  cases w with
  | irrational h => simpa [p176_l55] using p
  | rational r u =>
    subst y
    have a := k r j t
    have b : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
    rw [p176_l55,abs_of_pos (one_div_pos.mpr b),div_lt_iff₀ b,mul_comm]
    exact (div_lt_iff₀ p).mp (n.trans (by exact_mod_cast a))

theorem appendix_4_i_3_b {x : ℝ} (i : x ∈ classified) :
    Tendsto riemann (𝓝[classified \ {x}] x) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro e p
  obtain ⟨a⟩ := i.2
  obtain ⟨d,q,k⟩ := p177_l44 a p
  refine ⟨d,q,fun y j t => ?_⟩
  obtain ⟨w⟩ := j.1.2
  rw [Real.dist_eq] at t
  rw [Real.dist_eq,sub_zero,p176_l60 w]
  exact k y w (abs_pos.mpr (sub_ne_zero.mpr j.2)) t

theorem appendix_4_i_3_c_irr {x : ℝ} (p : 0 < x) (h : StrongIrr x) :
    ContinuousWithinAt riemann classified x := by
  apply exercise_4_1_13_a.mpr
  rw [(p176_l67 _).mpr h]
  exact appendix_4_i_3_b ⟨p,⟨.irrational h⟩⟩

theorem appendix_4_i_3_c_rat (r : ℚ) (p : 0 < r) :
    ¬ ContinuousWithinAt riemann classified (r:ℝ) := by
  intro h
  have q : 0 < (r:ℝ) := by exact_mod_cast p
  have d : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  obtain ⟨s,t,k⟩ := Metric.continuousWithinAt_iff.mp h _ (one_div_pos.mpr d)
  obtain ⟨x,u,v,w⟩ := exists_irrational_btwn (show (r:ℝ) < r+s by linarith)
  have j := (p177_l27 x).mpr u
  have z := k (show x ∈ classified from ⟨q.trans v,⟨.irrational j⟩⟩)
    (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr v)]; linarith)
  rw [Real.dist_eq,(p176_l67 _).mpr j,p176_l60 (.rational r rfl),p176_l55,zero_sub,abs_neg,
    abs_of_pos (one_div_pos.mpr d)] at z
  exact (lt_irrefl _ z)

theorem p176_l62_corrected {a b x : ℝ} (h : 0 < a) (o : a < b) (i : x ∈ Icc a b) :
    ContinuousWithinAt riemann (Icc a b) x ↔ Irrational x := by
  constructor
  · rintro k ⟨r,rfl⟩
    have d : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
    obtain ⟨s,t,w⟩ := Metric.continuousWithinAt_iff.mp k _ (one_div_pos.mpr d)
    have z := interiorRoom o (show (Ioo ((r:ℝ)-s) (r+s) ∩ Icc a b).Nonempty from
      ⟨r,⟨by linarith,by linarith⟩,i⟩)
    obtain ⟨y,u,l,v⟩ := exists_irrational_btwn z
    obtain ⟨p,q⟩ := max_lt_iff.mp l
    obtain ⟨m,n⟩ := lt_min_iff.mp v
    have k' := w (show y ∈ Icc a b from ⟨p.le,m.le⟩)
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,(p176_l67 _).mpr ((p177_l27 _).mpr u),p176_l60 (.rational r rfl),
      p176_l55,zero_sub,abs_neg,abs_of_pos (one_div_pos.mpr d)] at k'
    exact (lt_irrefl _ k')
  · intro k
    apply (appendix_4_i_3_c_irr (h.trans_le i.1) ((p177_l27 _).mpr k)).mono
    intro y j
    refine ⟨h.trans_le j.1,?_⟩
    by_cases t : Irrational y
    · exact ⟨.irrational ((p177_l27 _).mpr t)⟩
    · obtain ⟨r,u⟩ := not_not.mp (show ¬y ∉ range (fun q : ℚ => (q:ℝ)) from t)
      exact ⟨.rational r u.symm⟩
theorem p176_l62_counterexample : ContinuousWithinAt riemann (Icc 1 1) 1 := by
  rw [Icc_self]; exact continuousWithinAt_singleton

abbrev RationalSingleton := @p176_l62_counterexample
abbrev IntervalRiemannCriterion := @p176_l62_corrected
abbrev StrongIrrationality := @appendix_4_i_3
abbrev IrrationalComparison := @p177_l27
abbrev RationalRootTest := @appendix_4_i_3_a_hint
abbrev RootApartness := @appendix_4_i_3_a
abbrev TwoStrongRadicals := @p177_l35
abbrev ClassifiedValue := @p176_l55
abbrev ClassifiedDomain := @p177_l39
abbrev RiemannBridge := @p176_l60
abbrev RiemannZeroTest := @p176_l67
abbrev PiPlusEulerTest := @p176_l68
abbrev PiPlusEulerDecision := @p176_l68_obstruction
abbrev FewSmallDenominators := @appendix_4_i_3_b_hint
abbrev ExcludeSmallDenominators := @p177_l47
abbrev TaggedRiemannRadius := @p177_l44
abbrev RiemannDeletedLimit := @appendix_4_i_3_b
abbrev IrrationalContinuity := @appendix_4_i_3_c_irr
abbrev RationalDiscontinuity := @appendix_4_i_3_c_rat
end
end Bridger.RealAnalysisConstructive.Chapter04
