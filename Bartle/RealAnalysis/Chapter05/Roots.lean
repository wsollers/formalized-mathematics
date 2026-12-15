import Bartle.RealAnalysis.Chapter05.Inverses
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Real
variable {n q : ℕ} {x y : ℝ}

theorem p164_l61 (hn : 0 < n) :
    StrictMonoOn (fun x : ℝ => x^n) (Ici 0) ∧ ContinuousOn (fun x : ℝ => x^n) (Ici 0) ∧
    OrdConnected ((fun x : ℝ => x^n) '' Ici 0) :=
  ⟨fun _ hx _ _ e => pow_lt_pow_left₀ e hx hn.ne',(continuous_id.pow n).continuousOn,
    theorem_5_3_10 ordConnected_Ici (continuous_id.pow n).continuousOn⟩
theorem p165_l15 (hn : 0 < n) (h : 0 ≤ y) : ∃ k : ℕ, 0 < k ∧
    (0:ℝ)^n = 0 ∧ y < (k:ℝ) ∧ (k:ℝ) ≤ (k:ℝ)^n := by
  obtain ⟨k,hk⟩ := exists_nat_gt y
  have t : 0 < k := by exact_mod_cast h.trans_lt hk
  have u : (1:ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt t
  exact ⟨k,t,zero_pow hn.ne',hk,le_self_pow₀ u hn.ne'⟩
theorem p165_l21 (hn : 0 < n) : (fun x : ℝ => x^n) '' Ici 0 = Ici 0 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact mem_Ici.mpr (pow_nonneg (mem_Ici.mp hx) _)
  intro h
  obtain ⟨k,_,e,l,r⟩ := p165_l15 hn h
  exact (p164_l61 hn).2.2.out (mem_image_of_mem _ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))
    (mem_image_of_mem _ (show (k:ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg k))) ⟨e.trans_le h,l.le.trans r⟩
abbrev p165_l27 (n : ℕ) (x : ℝ) := x ^ ((n:ℝ)⁻¹)
abbrev rootN := p165_l27
theorem p165_l31 (hn : 0 < n) (hx : 0 ≤ x) :
    rootN n (x^n) = x ∧ (rootN n x)^n = x :=
  ⟨pow_rpow_inv_natCast hx hn.ne',rpow_inv_natCast_pow hx hn.ne'⟩
theorem figure_5_6_4 (hn : 0 < n) (e : Even n) :
    (∀ x : ℝ, (-x)^n = x^n) ∧ StrictMonoOn (fun x : ℝ => x^n) (Ici 0) ∧
    (fun x : ℝ => x^n) '' Ici 0 = Ici 0 := ⟨fun _ => e.neg_pow _,(p164_l61 hn).1,p165_l21 hn⟩
theorem figure_5_6_5 (hn : 0 < n) : ContinuousOn (rootN n) (Ici 0) ∧
    StrictMonoOn (rootN n) (Ici 0) ∧ InvOn (rootN n) (fun x => x^n) (Ici 0) (Ici 0) :=
  ⟨(continuous_rpow_const (by positivity : 0 ≤ (n:ℝ)⁻¹)).continuousOn,
    fun _ h _ _ l => rpow_lt_rpow h l (by positivity),
    fun _ h => (p165_l31 hn h).1,fun _ h => (p165_l31 hn h).2⟩
def p166_l10 (n : ℕ) (x : ℝ) := if x < 0 then -rootN n (-x) else rootN n x
abbrev oddRoot := p166_l10
theorem p166_l15 (h : Odd n) (x : ℝ) : oddRoot n (x^n) = x ∧ (oddRoot n x)^n = x := by
  have E (y : ℝ) : (oddRoot n y)^n = y := by
    unfold oddRoot p166_l10
    split
    · rw [h.neg_pow,(p165_l31 h.pos (neg_nonneg.mpr (le_of_lt ‹y < 0›))).2,neg_neg]
    exact (p165_l31 h.pos (le_of_not_gt ‹¬ y < 0›)).2
  exact ⟨(h.strictMono_pow (R := ℝ)).injective (E _),E x⟩
theorem figure_5_6_6 (h : Odd n) : Continuous (fun x : ℝ => x^n) ∧
    StrictMono (fun x : ℝ => x^n) ∧ (fun x : ℝ => x^n) '' univ = univ :=
  ⟨continuous_id.pow _,h.strictMono_pow,eq_univ_of_forall fun x => ⟨oddRoot n x,mem_univ _,(p166_l15 h x).2⟩⟩
theorem figure_5_6_7 (h : Odd n) : StrictMono (oddRoot n) ∧ Continuous (oddRoot n) := by
  obtain ⟨p,m,e⟩ := figure_5_6_6 h
  obtain ⟨_,g,_,inv,_,C,_,H,_⟩ := theorem_5_6_5 ordConnected_univ
    (Or.inl (m.strictMonoOn univ)) p.continuousOn
  have G : g = oddRoot n := funext fun x => m.injective
    ((inv.2 (e.symm ▸ mem_univ x)).trans (p166_l15 h x).2.symm)
  have M := H (m.strictMonoOn univ)
  rw [G,e] at M C
  exact ⟨fun _ _ l => M (mem_univ _) (mem_univ _) l,continuousOn_univ.mp C⟩

theorem definition_5_6_6_i (hx : 0 ≤ x) {m : ℕ} (_ : 0 < m) (_ : 0 < n) :
    x ^ ((m:ℝ)/n) = (rootN n x)^m := by
  rw [div_eq_inv_mul,rpow_mul hx,rpow_natCast] <;> rfl
theorem definition_5_6_6_ii (hx : 0 < x) {m : ℕ} (_ : 0 < m) (_ : 0 < n) :
    x ^ (-(m:ℝ)/n) = (rootN n x)^(-(m:ℤ)) := by
  rw [div_eq_inv_mul,rpow_mul hx.le,← rpow_intCast,Int.cast_neg,Int.cast_natCast] <;> rfl
theorem p166_l36 (r : ℚ) : ∃ m : ℤ, ∃ n : ℕ, 0 < n ∧ r = (m:ℚ)/n :=
  ⟨r.num,r.den,r.den_pos,r.num_div_den.symm⟩
theorem p166_l45 (x : ℝ) (m n : ℤ) : (x^m)^n = x^(m*n) ∧ x^(m*n) = (x^n)^m :=
  ⟨(zpow_mul _ _ _).symm,zpow_mul' _ _ _⟩
theorem theorem_5_6_7 (hx : 0 < x) (m : ℤ) (_ : 0 < n) :
    (rootN n x)^m = x^((m:ℝ)/n) ∧ x^((m:ℝ)/n) = rootN n (x^m) := by
  unfold rootN p165_l27
  constructor
  · rw [← rpow_intCast,← rpow_mul hx.le,div_eq_inv_mul]
  rw [← rpow_intCast,← rpow_mul hx.le,div_eq_mul_inv]
theorem hint_5_6_14 (hx : 0 < x) (hn : 0 < n) (hq : 0 < q) :
    (rootN n x)^(n*q) = x^q ∧ (rootN q x)^(n*q) = x^n := by
  constructor
  · rw [pow_mul,(p165_l31 hn hx.le).2]
  rw [Nat.mul_comm,pow_mul,(p165_l31 hq hx.le).2]
theorem exercise_5_6_14 (hx : 0 < x) (m p : ℤ) (hn : 0 < n) (hq : 0 < q)
    (e : m*q = n*p) : (rootN n x)^m = (rootN q x)^p := by
  have t : (m:ℝ)/n = (p:ℝ)/q := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (p:ℝ)]
    exact_mod_cast e
  rw [(theorem_5_6_7 hx m hn).1,(theorem_5_6_7 hx p hq).1,t]
theorem exercise_5_6_15 (hx : 0 < x) (r s : ℚ) :
    x^(r:ℝ)*x^(s:ℝ) = x^((↑(r+s):ℝ)) ∧ x^((↑(r+s):ℝ)) = x^(s:ℝ)*x^(r:ℝ) ∧
    (x^(r:ℝ))^(s:ℝ) = x^((↑(r*s):ℝ)) ∧ x^((↑(r*s):ℝ)) = (x^(s:ℝ))^(r:ℝ) := by
  push_cast
  rw [rpow_add hx,rpow_mul hx.le]
  exact ⟨rfl,mul_comm _ _,rfl,by rw [← rpow_mul hx.le,← rpow_mul hx.le,mul_comm]⟩
theorem figure_5_6_8 (r : ℚ) :
    (1:ℝ)^(r:ℝ) = 1 ∧ (0 < r → StrictMonoOn (fun x : ℝ => x^(r:ℝ)) (Ici 0)) ∧
    (r < 0 → StrictAntiOn (fun x : ℝ => x^(r:ℝ)) (Ioi 0)) ∧
    (∀ x : ℝ, x^(1:ℝ) = x ∧ x^(0:ℝ) = 1) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, (1 < r → x^(r:ℝ) < x) ∧ (0 < r ∧ r < 1 → x < x^(r:ℝ))) ∧
    (∀ x : ℝ, 1 < x → (1 < r → x < x^(r:ℝ)) ∧ (0 < r ∧ r < 1 → x^(r:ℝ) < x)) :=
  ⟨one_rpow _,fun h _ i _ _ e => rpow_lt_rpow i e (by exact_mod_cast h),
    fun h => strictAntiOn_rpow_Ioi_of_exponent_neg (by exact_mod_cast h),
    fun x => ⟨rpow_one x,rpow_zero x⟩,fun _ hx =>
      ⟨fun h => rpow_lt_self_of_lt_one hx.1 hx.2 (by exact_mod_cast h),
        fun h => self_lt_rpow_of_lt_one hx.1 hx.2 (by exact_mod_cast h.2)⟩,fun _ hx =>
      ⟨fun h => self_lt_rpow_of_one_lt hx (by exact_mod_cast h),
        fun h => rpow_lt_self_of_one_lt hx (by exact_mod_cast h.2)⟩⟩

abbrev PositivePowerMap := @p164_l61
abbrev NaturalBracket := @p165_l15
abbrev NonnegativeRange := @p165_l21
abbrev NonnegativeRoot := @p165_l27
abbrev RootInverse := @p165_l31
abbrev EvenPowerGraph := @figure_5_6_4
abbrev EvenRootGraph := @figure_5_6_5
abbrev SignedRoot := @p166_l10
abbrev OddRootInverse := @p166_l15
abbrev OddPowerGraph := @figure_5_6_6
abbrev OddRootGraph := @figure_5_6_7
abbrev PositiveFractionPower := @definition_5_6_6_i
abbrev NegativeFractionPower := @definition_5_6_6_ii
abbrev RationalRepresentation := @p166_l36
abbrev ExchangeIntegerPowers := @p166_l45
abbrev RootOfPower := @theorem_5_6_7
abbrev CommonRootPower := @hint_5_6_14
abbrev EquivalentFractions := @exercise_5_6_14
abbrev RationalExponentLaws := @exercise_5_6_15
abbrev RationalPowerGraphs := @figure_5_6_8

end
end Bartle.RealAnalysis.Chapter05
