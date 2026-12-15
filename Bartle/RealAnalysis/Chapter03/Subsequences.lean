import Bartle.RealAnalysis.Chapter03.Harmonics
import Mathlib.Topology.MetricSpace.Sequences

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set
variable {u v w : SeqR} {a b : ℝ} {φ ψ : ℕ → ℕ}

-- 87:47-52 Subsequence
def definition_3_4_1 (u v : SeqR) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n ≥ 1, v n = u (φ n)

theorem evenMono : StrictMono (fun n : ℕ => 2*n) := fun _ _ h => by dsimp only; omega
theorem oddMono : StrictMono (fun n : ℕ => 2*n-1) := fun _ _ h => by dsimp only; omega

-- 87:54-61 ReciprocalSelections
theorem p087_l54 : let r : SeqR := fun n => 1/(n:ℝ)
    definition_3_4_1 r (fun k => 1/(2*(k:ℝ))) ∧
    definition_3_4_1 r (fun k => 1/(2*(k:ℝ)-1)) ∧
    definition_3_4_1 r (fun k => 1/((2*k).factorial:ℝ)) := by
  intro r
  refine ⟨⟨_,evenMono,by simp [r]⟩,⟨_,oddMono,fun n hn => by simp [r,Nat.cast_sub (by omega : 1 ≤ 2*n)]⟩,
    ⟨fun n => (2*n).factorial,strictMono_nat_of_lt_succ ?_,fun _ _ => rfl⟩⟩
  intro n
  rw [show 2*(n+1) = 2*n+1+1 by omega,Nat.factorial_succ]
  exact (Nat.factorial_le (Nat.le_succ _)).trans_lt
    (lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega))

-- 87:63-74 InvalidSelections
theorem p087_l63 (v : SeqR) (h : v 2 = 1 ∨ v 2 = 0) :
    ¬ definition_3_4_1 (fun n => 1/(n:ℝ)) v := by
  rintro ⟨f,hf,g⟩
  have t : (2:ℝ) ≤ f 2 := by exact_mod_cast hf.id_le 2
  have k := g 2 (by decide)
  have p : 0 < (f 2:ℝ) := by linarith
  rcases h with h|h <;> linarith [one_div_pos.mpr p,(div_lt_one p).mpr (show (1:ℝ) < f 2 by linarith)]

-- 88:3-8 TailsAreSelections
theorem p088_l03 (u : SeqR) (m : ℕ) : definition_3_4_1 u (definition_3_1_8 u m) ∧
    ¬ (∀ n : ℕ, 1 ≤ n → 2*n = n+m) :=
  ⟨⟨fun n => n+m,fun _ _ h => by dsimp only; omega,fun _ _ => rfl⟩,fun h => by
    have := h (m+1) (by omega); omega⟩
-- 88:12-18 SubsequenceLimit
theorem theorem_3_4_2 (h : Lim u a) (s : definition_3_4_1 u v) : Lim v a := by
  obtain ⟨f,m,g⟩ := s
  exact (h.comp m.tendsto_atTop).congr' (eventually_atTop.mpr ⟨1,fun n hn => (g n hn).symm⟩)

-- 88:20-33 PowersByDoubling
theorem example_3_4_3_a (p : 0 < b) (g : b < 1) : Lim (fun n => b^n) 0 := by
  obtain ⟨x,h⟩ : p066_l31 (fun n => b^n) :=
    ⟨_,decLim (p081_l22 p g).2.2 (a := 0) (by intros; positivity)⟩
  have e : x = x^2 := tendsto_nhds_unique (h.comp evenMono.tendsto_atTop)
    (by simpa [Function.comp_def,Nat.mul_comm 2,pow_mul] using h.pow 2)
  have t : x ≤ b := le_of_tendsto h (eventually_atTop.mpr ⟨1,fun n hn => by
    simpa using pow_le_pow_of_le_one p.le g.le hn⟩)
  have : x = 0 := by nlinarith
  rwa [this] at h

theorem rootDoubling (p : 0 < b) (t : Lim (fun n => b^(1/(n:ℝ))) a) (h : 0 < a) : a = 1 := by
  have e : a = Real.sqrt a := tendsto_nhds_unique (t.comp evenMono.tendsto_atTop)
    (t.sqrt.congr' (by
      filter_upwards with n
      simp only [Function.comp_apply,Real.sqrt_eq_rpow,← Real.rpow_mul p.le,Nat.cast_mul,Nat.cast_ofNat]
      ring_nf))
  nlinarith [Real.sq_sqrt h.le]

-- 88:34-49 RootsByDoubling
theorem example_3_4_3_b (p : 1 < b) : Lim (fun n => b^(1/(n:ℝ))) 1 := by
  have m : definition_3_3_1_b (fun n => b^(1/(n:ℝ))) := fun _ hi _ _ e =>
    Real.rpow_le_rpow_of_exponent_le p.le (one_div_le_one_div_of_le (Nat.cast_pos.mpr hi) (by exact_mod_cast e))
  have k (n : ℕ) (_ : n ≥ 1) : 1 ≤ b^(1/(n:ℝ)) := Real.one_le_rpow p.le (by positivity)
  have t := decLim m k
  rwa [rootDoubling (by linarith : 0 < b) t
    (one_pos.trans_le (ge_of_tendsto t (eventually_atTop.mpr ⟨1,k⟩)))] at t

-- 92:25-25 SmallBaseRootsByDoubling
theorem exercise_3_4_2 (p : 0 < b) (g : b < 1) : Lim (fun n => b^(1/(n:ℝ))) 1 := by
  have m : definition_3_3_1_a (fun n => b^(1/(n:ℝ))) := fun _ hi _ _ e =>
    Real.rpow_le_rpow_of_exponent_ge p g.le (one_div_le_one_div_of_le (Nat.cast_pos.mpr hi) (by exact_mod_cast e))
  have t := incLim m (a := 1) fun n _ => Real.rpow_le_one p.le g.le (by positivity)
  have l := ge_of_tendsto t (eventually_atTop.mpr ⟨1,fun n hn => m (mem_Ici.mpr le_rfl) hn hn⟩)
  rwa [rootDoubling p t (lt_of_lt_of_le (by positivity) l)] at t

-- 88:55-89:22 SeparatedSubsequenceCriterion
theorem theorem_3_4_4 : ¬ Lim u a ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k ≥ 1, ε ≤ |u (f k)-a| := by
  constructor
  · intro h
    obtain ⟨ε,p,g⟩ := p068_l97.mp h
    obtain ⟨f,m,e⟩ := Nat.exists_strictMono_subsequence (P := fun n => ε ≤ |u n-a|)
      (fun n => g (n+1))
    exact ⟨ε,p,f,m,fun n _ => e n⟩
  · rintro ⟨ε,p,f,m,e⟩ h
    obtain ⟨n,hn,g⟩ := definition_3_1_3.mp (h.comp m.tendsto_atTop) ε p
    exact (g n le_rfl).not_ge (e n hn)
-- 89:28-32 DistinctSubsequenceLimits
theorem theorem_3_4_5_i (s : definition_3_4_1 u v) (t : definition_3_4_1 u w)
    (h : Lim v a) (g : Lim w b) (e : a ≠ b) : p066_l32 u :=
  fun ⟨_,k⟩ => e ((theorem_3_1_4 h (theorem_3_4_2 k s)).trans (theorem_3_1_4 (theorem_3_4_2 k t) g))
-- 89:34-34 UnboundedDiverges
theorem theorem_3_4_5_ii (h : ¬ definition_3_2_1 u) : p066_l32 u := fun ⟨_,t⟩ => h (theorem_3_2_2 t)

-- 89:36-40 AlternatingSelections
theorem example_3_4_6_a : let x : SeqR := fun n => (-1)^n
    definition_3_4_1 x (fun _ => 1) ∧ definition_3_4_1 x (fun _ => -1) ∧ p066_l32 x := by
  intro x
  refine ⟨⟨_,evenMono,by norm_num [x,pow_mul]⟩,⟨_,oddMono,?_⟩,alternating⟩
  intro n hn
  rw [show 2*n-1 = 2*(n-1)+1 by omega]
  norm_num [x,pow_succ,pow_mul]

def mixed (n : ℕ) : ℝ := if n%2 = 0 then 1/n else n
-- 89:41-45 OddGrowthEvenDecay
theorem example_3_4_6_b : ¬ definition_3_2_1 mixed ∧ p066_l32 mixed := by
  suffices h : ¬ definition_3_2_1 mixed from ⟨h,theorem_3_4_5_ii h⟩
  rintro ⟨M,p,g⟩
  obtain ⟨n,e⟩ := exists_nat_gt M
  have t := g (2*n+1) (by omega)
  simp [mixed,show (2*n+1)%2 ≠ 0 by omega,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)+1)] at t
  linarith
-- 92:24-24 UnboundedWithNullSelection
theorem exercise_3_4_1 : ¬ definition_3_2_1 mixed ∧ Lim (mixed ∘ fun n => 2*n) 0 :=
  ⟨example_3_4_6_b.1,by simpa [mixed,Function.comp_def] using example_3_1_6_a.comp evenMono.tendsto_atTop⟩

-- 89:47-90:12 SineDiverges
theorem example_3_4_6_c : p066_l32 (fun n => Real.sin n) := p077_l40
-- 89:49-90:8 SineBands
theorem p089_l49 {x : ℝ} (k : ℕ) (h : x ∈ Ioo (Real.pi/6) (5*Real.pi/6)) :
    1/2 < Real.sin (x+k*(2*Real.pi)) ∧ Real.sin (x+Real.pi+k*(2*Real.pi)) < -1/2 := by
  have p : 1/2 < Real.sin x := by
    rw [← Real.sin_pi_div_six]
    rcases le_total x (Real.pi/2) with e|e
    · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) e h.1
    · rw [← Real.sin_pi_sub x]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith [h.2])
  rw [Real.sin_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi,Real.sin_add_pi]
  exact ⟨p,by linarith⟩
-- 89:52-90:8 FirstTwoBandIntegers
theorem p089_l52 (l : ℝ) (h : 0 ≤ l) :
    let n := ⌊l⌋₊+1
    l < (n:ℝ) ∧ (n:ℝ)+1 < l+2*Real.pi/3 ∧ ∀ j : ℕ, l < j → n ≤ j := by
  intro n
  unfold n
  push_cast
  exact ⟨Nat.lt_floor_add_one _,by linarith [Nat.floor_le h,Real.pi_gt_three],
    fun _ hj => Nat.floor_lt h |>.mpr hj⟩

-- 90:22-24 Peak
def p090_l22 (u : SeqR) (m : ℕ) := ∀ n ≥ m, u n ≤ u m
-- 90:24-25 DecreasingPeaks
theorem p090_l24 (h : definition_3_3_1_b u) (m) (hm : 1 ≤ m) : p090_l22 u m :=
  fun _ hn => h hm (hm.trans hn) hn
-- 90:24-25 ConstantPeakObstruction
theorem p090_l25_counterexample : definition_3_3_1_a (fun _ => 0) ∧ p090_l22 (fun _ => 0) 1 :=
  ⟨fun _ _ _ _ _ => le_rfl,fun _ _ => le_rfl⟩
-- 90:24-25 StrictIncreaseHasNoPeak
theorem p090_l25_corrected (h : StrictMonoOn u (Ici 1)) (n) (hn : 1 ≤ n) : ¬ p090_l22 u n :=
  fun g => (h hn (show 1 ≤ n+1 by omega) (Nat.lt_succ_self n)).not_ge (g _ (Nat.le_succ _))

-- 90:19-43 MonotoneSubsequence
theorem theorem_3_4_7 (u : SeqR) : ∃ f : ℕ → ℕ, StrictMono f ∧ definition_3_3_1 (u ∘ f) := by
  by_cases h : ∀ N, ∃ n > N, p090_l22 u n
  · obtain ⟨f,m,k⟩ := Nat.exists_strictMono_subsequence h
    exact ⟨f,m,Or.inr fun i _ j _ e => k i _ (m.monotone e)⟩
  push Not at h
  obtain ⟨N,h⟩ := h
  have e (i : Ici (N+1)) : ∃ j : Ici (N+1), i.val < j.val ∧ u i.val < u j.val := by
    have t := h i i.property
    unfold p090_l22 at t
    push Not at t
    obtain ⟨j,hj,p⟩ := t
    exact ⟨⟨j,i.property.trans hj⟩,hj.lt_of_ne (by intro he; rw [he] at p; exact lt_irrefl _ p),p⟩
  choose F g k using e
  let f := fun n : ℕ => F^[n] (⟨N+1,mem_Ici.mpr le_rfl⟩ : Ici (N+1))
  exact ⟨fun n => (f n).val,strictMono_nat_of_lt_succ (fun n => by
    simp only [f,Function.iterate_succ_apply']; exact g _),
    Or.inl (monotoneOn_nat_Ici_of_le_succ fun n _ => by
      simp only [Function.comp_apply,f,Function.iterate_succ_apply']; exact (k _).le)⟩

-- 90:45-46 OppositeSubsequences
theorem p090_l45 : StrictMono (mixed ∘ fun n => 2*n+1) ∧ definition_3_3_1_b (mixed ∘ fun n => 2*n) := by
  constructor
  · intro i j e
    simp only [Function.comp_apply,mixed,if_neg (show (2*i+1)%2 ≠ 0 by omega),
      if_neg (show (2*j+1)%2 ≠ 0 by omega)]
    exact_mod_cast (show 2*i+1 < 2*j+1 by omega)
  · intro i hi j _ e
    simp only [Function.comp_apply, mixed, Nat.mul_mod_right, if_true]
    apply one_div_le_one_div_of_le
    · have : 1 ≤ i := hi
      positivity
    · exact_mod_cast Nat.mul_le_mul_left 2 e

theorem boundedSelection (h : definition_3_2_1 u) (m : StrictMono φ) : definition_3_2_1 (u ∘ φ) := by
  obtain ⟨M,p,g⟩ := h
  exact ⟨M,p,fun n hn => g _ (hn.trans (m.id_le n))⟩

-- 90:57-91:4 BolzanoWeierstrass
theorem theorem_3_4_8 (h : definition_3_2_1 u) : ∃ f : ℕ → ℕ, StrictMono f ∧ p066_l31 (u ∘ f) := by
  obtain ⟨f,m,g⟩ := theorem_3_4_7 u
  exact ⟨f,m,(theorem_3_3_2 g).mpr (boundedSelection h m)⟩

-- 91:40-43 DivergentSelection
theorem p091_l40 : definition_3_4_1 (fun n => (-1)^n) (fun n => (-1)^n) ∧ p066_l32 (fun n => (-1)^n) :=
  ⟨⟨id,strictMono_id,fun _ _ => rfl⟩,alternating⟩
-- 91:45-47 SelectionComposition
theorem p091_l45 (s : definition_3_4_1 u v) (t : definition_3_4_1 v w) : definition_3_4_1 u w := by
  obtain ⟨f,m,g⟩ := s
  obtain ⟨k,p,q⟩ := t
  exact ⟨_,m.comp p,fun n hn => (q n hn).trans (g _ (hn.trans (p.id_le _)))⟩

theorem subseqCriterion (h : ∀ f : ℕ → ℕ, StrictMono f →
    ∃ g : ℕ → ℕ, StrictMono g ∧ Lim (u ∘ f ∘ g) a) : Lim u a := by
  by_contra e
  obtain ⟨ε,p,f,m,k⟩ := theorem_3_4_4.mp e
  obtain ⟨g,t,s⟩ := h f m
  obtain ⟨n,hn,r⟩ := definition_3_1_3.mp s ε p
  exact (r n le_rfl).not_ge (k _ (hn.trans (t.id_le n)))

-- 91:49-62 UniqueClusterLimit
theorem theorem_3_4_9 (h : definition_3_2_1 u)
    (g : ∀ f : ℕ → ℕ, StrictMono f → ∀ b, Lim (u ∘ f) b → b = a) : Lim u a := by
  apply subseqCriterion
  intro f m
  obtain ⟨k,t,b,l⟩ := theorem_3_4_8 (boundedSelection h m)
  exact ⟨k,t,g _ (m.comp t) b l ▸ l⟩

abbrev Subsequence := @definition_3_4_1
abbrev ReciprocalSelections := @p087_l54
abbrev InvalidSelections := @p087_l63
abbrev TailsAreSelections := @p088_l03
abbrev SubsequenceLimit := @theorem_3_4_2
abbrev PowersByDoubling := @example_3_4_3_a
abbrev RootsByDoubling := @example_3_4_3_b
abbrev SmallBaseRootsByDoubling := @exercise_3_4_2
abbrev SeparatedSubsequenceCriterion := @theorem_3_4_4
abbrev DistinctSubsequenceLimits := @theorem_3_4_5_i
abbrev UnboundedDiverges := @theorem_3_4_5_ii
abbrev AlternatingSelections := @example_3_4_6_a
abbrev OddGrowthEvenDecay := @example_3_4_6_b
abbrev UnboundedWithNullSelection := @exercise_3_4_1
abbrev SineDiverges := @example_3_4_6_c
abbrev SineBands := @p089_l49
abbrev FirstTwoBandIntegers := @p089_l52
abbrev Peak := @p090_l22
abbrev DecreasingPeaks := @p090_l24
abbrev ConstantPeakObstruction := @p090_l25_counterexample
abbrev StrictIncreaseHasNoPeak := @p090_l25_corrected
abbrev MonotoneSubsequence := @theorem_3_4_7
abbrev OppositeSubsequences := @p090_l45
abbrev BolzanoWeierstrass := @theorem_3_4_8
abbrev DivergentSelection := @p091_l40
abbrev SelectionComposition := @p091_l45
abbrev UniqueClusterLimit := @theorem_3_4_9

end
end Bartle.RealAnalysis.Chapter03
