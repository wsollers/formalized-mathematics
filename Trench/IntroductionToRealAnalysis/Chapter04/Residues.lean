import Trench.IntroductionToRealAnalysis.Chapter04.Envelopes
import Mathlib.Tactic.FinCases

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Lebl.BasicAnalysis1.Chapter02 Filter Set Real
open scoped Topology
variable {x y : ℕ → ℝ} {a b : EReal} {r : ℝ}

def ClusterValue (x : ℕ → ℝ) (z : EReal) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (liftSeq x ∘ φ) atTop (𝓝 z)
def Table (x : ℕ → ℝ) {d : ℕ} (v : Fin d → EReal) :=
  (∀ j : Fin d, Tendsto (fun n : ℕ => liftSeq x (d*n+j.val)) atTop (𝓝 (v j))) ∧
  {z | ClusterValue x z} = range v

lemma table {d : ℕ} (p : 0 < d) {v : Fin d → EReal}
    (h : ∀ j : Fin d, Tendsto (fun n : ℕ => liftSeq x (d*n+j.val)) atTop (𝓝 (v j))) :
    Table x v := by
  refine ⟨h,Set.ext fun z => ⟨?_,?_⟩⟩
  · rintro ⟨φ,m,t⟩
    have u : Tendsto (fun n => φ n/d) atTop atTop :=
      tendsto_atTop.mpr fun k => (m.tendsto_atTop.eventually (eventually_ge_atTop (k*d))).mono
        fun _ e => (Nat.le_div_iff_mul_le p).mpr e
    obtain ⟨j,g⟩ := frequently_exists.mp
      (show ∃ᶠ n in atTop, ∃ j : Fin d, φ n % d = j.val from
        (Eventually.of_forall fun n => ⟨⟨_,Nat.mod_lt (φ n) p⟩,rfl⟩).frequently)
    refine ⟨j,tendsto_nhds_unique_of_frequently_eq ((h j).comp u) t ?_⟩
    exact g.mono fun n e => by simp [Function.comp_def,← e,Nat.div_add_mod]
  · rintro ⟨j,rfl⟩
    exact ⟨_,fun i k e => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left e p) _,h j⟩

def Extremes (x : ℕ → ℝ) (a b : EReal) := eHigh x = a ∧ eLow x = b

lemma extremes {d} {v : Fin d → EReal} (H : Table x v) (i j : Fin d)
    (u : ∀ k, v k ≤ v i) (l : ∀ k, v j ≤ v k) : Extremes x (v i) (v j) := by
  have m (k) : ClusterValue x (v k) := by
    change v k ∈ {z | ClusterValue x z}; rw [H.2]; exact mem_range_self k
  obtain ⟨φ,f,t⟩ := m i
  obtain ⟨ψ,g,s⟩ := m j
  obtain ⟨h,k⟩ := exercise_2_3_20 x
  obtain ⟨r,e⟩ : eHigh x ∈ range v := by rw [← H.2]; exact h
  obtain ⟨w,q⟩ : eLow x ∈ range v := by rw [← H.2]; exact k
  exact ⟨le_antisymm (e ▸ u r) (t.limsup_eq.symm.trans_le f.tendsto_atTop.limsup_comp_le_limsup),
    le_antisymm (g.tendsto_atTop.liminf_le_liminf_comp.trans_eq s.liminf_eq) (q ▸ l w)⟩

lemma flat (t : Tendsto (liftSeq x) atTop (𝓝 a)) : Extremes x a a := ⟨t.limsup_eq,t.liminf_eq⟩
lemma parity (e : Tendsto (liftSeq x ∘ odds) atTop (𝓝 a))
    (o : Tendsto (liftSeq x ∘ evens) atTop (𝓝 b)) :
    Extremes x (max a b) (min a b) := by
  have T : Table x ![a,b] := table (by decide) (by intro j; fin_cases j; exact e; exact o)
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact extremes T 1 0 (by intro k; fin_cases k; exact h; exact le_rfl)
      (by intro k; fin_cases k; exact le_rfl; exact h)
  · rw [max_eq_left h,min_eq_right h]
    exact extremes T 0 1 (by intro k; fin_cases k; exact le_rfl; exact h)
      (by intro k; fin_cases k; exact h; exact le_rfl)

lemma oscillation (t : Lim x r) :
    Extremes (fun n => (-1:ℝ)^n*x n) ↑|r| ↑(-|r|) := by
  have e : Tendsto (liftSeq (fun n => (-1:ℝ)^n*x n) ∘ odds) atTop (𝓝 (r:EReal)) :=
    (EReal.tendsto_coe.mpr (t.comp oddsStrict.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => by simp [odds,liftSeq,pow_mul])
  have o : Tendsto (liftSeq (fun n => (-1:ℝ)^n*x n) ∘ evens) atTop (𝓝 ((-r:ℝ):EReal)) :=
    (EReal.tendsto_coe.mpr (t.neg.comp evensStrict.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => by simp [evens,liftSeq,pow_succ,pow_mul])
  have k := parity e o
  rcases le_total 0 r with h|h
  · have p : ((-r:ℝ):EReal) ≤ ↑r := EReal.coe_le_coe_iff.mpr (by linarith)
    rw [max_eq_left p,min_eq_right p] at k
    rw [abs_of_nonneg h]; exact k
  · have p : (r:EReal) ≤ ↑(-r) := EReal.coe_le_coe_iff.mpr (by linarith)
    rw [max_eq_right p,min_eq_left p] at k
    rw [abs_of_nonpos h,neg_neg]; exact k

-- @191:43-43 AlternatingCubesEscapeBothWays
theorem p191_l43 : Extremes (fun n => (-1:ℝ)^n*(n:ℝ)^3) ⊤ ⊥ := by
  have t := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have e : Tendsto (liftSeq (fun n => (-1:ℝ)^n*(n:ℝ)^3) ∘ odds) atTop (𝓝 ⊤) := by
    simpa [Function.comp_def,liftSeq,odds,pow_mul] using
      EReal.tendsto_coe_nhds_top_iff.mpr (t.comp oddsStrict.tendsto_atTop)
  have o : Tendsto (liftSeq (fun n => (-1:ℝ)^n*(n:ℝ)^3) ∘ evens) atTop (𝓝 ⊥) := by
    simpa [Function.comp_def,liftSeq,evens,pow_succ,pow_mul] using
      EReal.tendsto_coe_nhds_bot_iff.mpr
        (tendsto_neg_atTop_atBot.comp (t.comp evensStrict.tendsto_atTop))
  simpa using parity e o

-- @203:66-68 EvenQuadraticSpikes
theorem exercise_4_1_24_a : Extremes (fun n => ((-1:ℝ)^n+1)*n^2) ⊤ 0 := by
  have t := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp oddsStrict.tendsto_atTop)
  have u := EReal.tendsto_coe_nhds_top_iff.mpr (t.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have e : Tendsto (liftSeq (fun n => ((-1:ℝ)^n+1)*n^2) ∘ odds) atTop (𝓝 ⊤) := by
    simpa [Function.comp_def,liftSeq,odds,pow_mul,one_add_one_eq_two] using u
  have o : Tendsto (liftSeq (fun n => ((-1:ℝ)^n+1)*n^2) ∘ evens) atTop (𝓝 0) := by
    simp [Function.comp_def,liftSeq,evens,pow_succ,pow_mul]
  simpa using parity e o
-- @204:7-7 QuadraticEscapeExtremes
theorem exercise_4_1_24_d : Extremes (fun n => (n:ℝ)^2-n) ⊤ ⊤ :=
  flat (EReal.tendsto_coe_nhds_top_iff.mpr quadraticEscape)
-- @204:8-8 AlternatingConvergentAmplitude
abbrev exercise_4_1_24_e := @oscillation
-- @204:9-11 UnitSignExtremes
theorem exercise_4_1_25_a : Extremes (fun n => (-1:ℝ)^n) 1 (-1) := by
  simpa using oscillation (x := fun _ => 1) (r := 1) tendsto_const_nhds
-- @204:12-16 TwoPlusVanishingAmplitude
theorem exercise_4_1_25_b : Extremes (fun n => (-1:ℝ)^n*(2+3/n)) 2 (-2) := by
  have t : Lim (fun n => 2+3/(n:ℝ)) 2 := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).const_add 2
  norm_num at *; simpa using! oscillation t
-- @204:17-18 AlternatingAffineRatio
theorem exercise_4_1_25_c : Extremes (fun n => ((n:ℝ)+(-1)^n*(2*n+1))/n) 3 (-1) := by
  let f := fun n : ℕ => ((n:ℝ)+(-1)^n*(2*n+1))/n
  have e : Lim (f ∘ odds) 3 := by
    have u := (invN.const_add 3).comp oddsStrict.tendsto_atTop
    rw [add_zero] at u
    refine u.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [f,odds,pow_mul]; field_simp; ring
  have o : Lim (f ∘ evens) (-1) := by
    have u := (invN.const_sub (-1)).comp evensStrict.tendsto_atTop
    rw [sub_zero] at u
    refine u.congr' (Eventually.of_forall fun n => ?_)
    simp [f,evens,pow_succ,pow_mul]; field_simp; ring
  have k := parity (x := f) (EReal.tendsto_coe.mpr e) (EReal.tendsto_coe.mpr o)
  have p : ((-1:ℝ):EReal) ≤ ↑(3:ℝ) := EReal.coe_le_coe_iff.mpr (by norm_num)
  rw [max_eq_left p,min_eq_right p] at k
  simpa using! k

lemma angle (d : ℕ) (p : 0 < d) (j n : ℕ) :
    ((↑(2*d*n+j:ℕ):ℝ)*π/d) = j*π/d+n*(2*π) := by
  push_cast; field_simp; ring

-- @204:19-20 SixthTurnExtremes
theorem exercise_4_1_25_d :
    Extremes (fun n => sin (n*π/3)) ↑(√3/2) ↑(-(√3/2)) := by
  let v : Fin 6 → EReal := ![0,↑(√3/2),↑(√3/2),0,↑(-(√3/2)),↑(-(√3/2))]
  have H : Table (fun n => sin (n*π/3)) v := by
    apply table (by decide)
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    have k := angle 3 (by decide) j n
    norm_num only [show (2:ℕ)*3=6 from rfl,Nat.cast_ofNat] at k
    simp only [liftSeq,k,sin_add_nat_mul_two_pi]
    fin_cases j <;> norm_num [v,show 2*π/3 = π-π/3 by ring,
      show 4*π/3 = π/3+π by ring,show 5*π/3 = 2*π-π/3 by ring,
      sin_add_pi,sin_two_pi_sub,sin_pi_sub,sin_pi_div_three]
  have p : (0:EReal) ≤ ↑(√3/2) := EReal.coe_nonneg.mpr (by positivity)
  have q : ((-(√3/2):ℝ):EReal) ≤ 0 := EReal.coe_nonpos.mpr (by exact neg_nonpos.mpr (by positivity))
  refine extremes H 1 4 ?_ ?_
  · change ∀ j, v j ≤ ↑(√3/2)
    intro j; fin_cases j <;> first | exact p | exact le_rfl | exact q.trans p
  change ∀ j, ↑(-(√3/2):ℝ) ≤ v j
  intro j; fin_cases j <;> first | exact q | exact le_rfl | exact q.trans p

-- @209:35-38 AlternatingIntegersSubsequences
theorem exercise_4_2_2_a : Table (fun n => (-1:ℝ)^n*n) ![⊤,⊥] := by
  apply table (by decide)
  intro j; fin_cases j
  · simpa [liftSeq,odds,Function.comp_def,pow_mul] using EReal.tendsto_coe_nhds_top_iff.mpr
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp oddsStrict.tendsto_atTop)
  · simpa [liftSeq,evens,Function.comp_def,pow_succ,pow_mul] using EReal.tendsto_coe_nhds_bot_iff.mpr
      (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp evensStrict.tendsto_atTop))

lemma periodicTimes {d : ℕ} (p : 0 < d) (f : ℕ → ℝ) (h : Lim x 1)
    (e : ∀ j n, f (d*n+j) = f j) :
    Table (fun n => x n*f n) (fun j : Fin d => (f j:EReal)) := by
  apply table p
  intro j
  have t := (h.mul_const (f j.val)).comp (StrictMono.tendsto_atTop
    (show StrictMono (fun n => d*n+j.val) from
      fun i k l => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left l p) _))
  simp only [one_mul] at t
  simpa [liftSeq,e,Function.comp_def] using EReal.tendsto_coe.mpr t

-- @209:39-45 QuarterTurnCosineClasses
theorem exercise_4_2_2_b :
    Table (fun n => (1+1/(n:ℝ))*cos (n*π/2)) ![1,0,-1,0] := by
  convert periodicTimes (d := 4) (by decide) (fun n => cos (n*π/2))
    (x := fun n => 1+1/(n:ℝ)) (by simpa using invN.const_add 1)
    (fun j n => by have e := angle 2 (by decide) j n; norm_num only [show (2:ℕ)*2=4 from rfl,Nat.cast_ofNat] at e; rw [e,cos_add_nat_mul_two_pi]) using 1
  ext j; fin_cases j <;> norm_num [show 3*π/2 = π/2+π by ring,cos_add_pi]
-- @209:46-52 QuarterTurnSineClasses
theorem exercise_4_2_2_c :
    Table (fun n => (1-1/(n:ℝ)^2)*sin (n*π/2)) ![0,1,0,-1] := by
  convert periodicTimes (d := 4) (by decide) (fun n => sin (n*π/2))
    (x := fun n => 1-1/(n:ℝ)^2) (by simpa [div_pow] using (invN.pow 2).const_sub 1)
    (fun j n => by have e := angle 2 (by decide) j n; norm_num only [show (2:ℕ)*2=4 from rfl,Nat.cast_ofNat] at e; rw [e,sin_add_nat_mul_two_pi]) using 1
  ext j; fin_cases j <;> norm_num [show 3*π/2 = π/2+π by ring,sin_add_pi]
-- @209:53-54 ReciprocalOnlyCluster
theorem exercise_4_2_2_d : Table (fun n => 1/(n:ℝ)) ![0] := by
  apply table (by decide)
  intro j; fin_cases j; simpa [liftSeq] using EReal.tendsto_coe.mpr invN
-- @209:55-55 QuadraticSpikeClasses
theorem exercise_4_2_2_e : Table (fun n => ((-1:ℝ)^n+1)*n^2) ![⊤,0] := by
  apply table (by decide)
  intro j; fin_cases j
  · have t := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp oddsStrict.tendsto_atTop)
    simpa [Function.comp_def,liftSeq,odds,pow_mul,one_add_one_eq_two] using
      EReal.tendsto_coe_nhds_top_iff.mpr (t.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  · simp [liftSeq,pow_succ,pow_mul]
-- @209:56-62 EighthTurnClasses
theorem exercise_4_2_2_f :
    Table (fun n => ((n:ℝ)+1)/(n+2)*(sin (n*π/4)+cos (n*π/4)))
      ![1,↑(√2),1,0,-1,↑(-√2),-1,0] := by
  convert periodicTimes (d := 8) (by decide) (fun n => sin (n*π/4)+cos (n*π/4))
    (x := fun n => ((n:ℝ)+1)/(n+2)) (by simpa [add_comm] using! (exercise_4_1_14_a 1 (b := 2) (by norm_num)))
    (fun j n => by have e := angle 4 (by decide) j n; norm_num only [show (2:ℕ)*4=8 from rfl,Nat.cast_ofNat] at e; rw [e,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]) using 1
  ext j; fin_cases j <;>
    norm_num [show 2*π/4 = π/2 by ring,show 3*π/4 = π-π/4 by ring,
      show 5*π/4 = π/4+π by ring,show 6*π/4 = π/2+π by ring,
      show 7*π/4 = 2*π-π/4 by ring,sin_add_pi,cos_add_pi,sin_two_pi_sub,cos_two_pi_sub,
      sin_pi_sub,cos_pi_sub,sin_pi_div_four,cos_pi_div_four] <;> try rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring

abbrev AlternatingCubesEscapeBothWays := @p191_l43 -- 191:43-43
abbrev EvenQuadraticSpikes := @exercise_4_1_24_a -- 203:66-68
abbrev QuadraticEscapeExtremes := @exercise_4_1_24_d -- 204:7-7
abbrev AlternatingConvergentAmplitude := @exercise_4_1_24_e -- 204:8-8
abbrev UnitSignExtremes := @exercise_4_1_25_a -- 204:9-11
abbrev TwoPlusVanishingAmplitude := @exercise_4_1_25_b -- 204:12-16
abbrev AlternatingAffineRatio := @exercise_4_1_25_c -- 204:17-18
abbrev SixthTurnExtremes := @exercise_4_1_25_d -- 204:19-20
abbrev AlternatingIntegersSubsequences := @exercise_4_2_2_a -- 209:35-38
abbrev QuarterTurnCosineClasses := @exercise_4_2_2_b -- 209:39-45
abbrev QuarterTurnSineClasses := @exercise_4_2_2_c -- 209:46-52
abbrev ReciprocalOnlyCluster := @exercise_4_2_2_d -- 209:53-54
abbrev QuadraticSpikeClasses := @exercise_4_2_2_e -- 209:55-55
abbrev EighthTurnClasses := @exercise_4_2_2_f -- 209:56-62

end Trench.IntroductionToRealAnalysis.Chapter04
