import Bartle.RealAnalysis.Chapter03.Tests
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set
variable {u v : SeqR} {a b : ℝ}

-- 81:3-6 Increasing
abbrev definition_3_3_1_a (u : SeqR) := MonotoneOn u (Ici 1)
-- 81:8-9 Decreasing
abbrev definition_3_3_1_b (u : SeqR) := AntitoneOn u (Ici 1)
-- 81:10-10 EitherDirection
def definition_3_3_1 (u : SeqR) := definition_3_3_1_a u ∨ definition_3_3_1_b u

-- 81:3-10 SuccessorCriteria
theorem p081_l03 : (definition_3_3_1_a u ↔ ∀ n ≥ 1, u n ≤ u (n+1)) ∧
    (definition_3_3_1_b u ↔ ∀ n ≥ 1, u (n+1) ≤ u n) :=
  ⟨⟨fun h n hn => h hn (by show 1 ≤ n+1; omega) (Nat.le_succ _),monotoneOn_nat_Ici_of_le_succ⟩,
   ⟨fun h n hn => h hn (by show 1 ≤ n+1; omega) (Nat.le_succ _),antitoneOn_nat_Ici_of_succ_le⟩⟩

private theorem exists_triangular_bound (n : ℕ) : ∃ k : ℕ, n ≤ k*(k+1)/2 := by
  refine ⟨2*n, ?_⟩
  have : 2*n ≤ 2*n*(2*n+1) := by nlinarith
  omega

def stair (n : ℕ) := Nat.find (exists_triangular_bound n)

-- 81:11-18 IncreasingExamples
theorem p081_l11 (ha : 1 < a) : definition_3_3_1_a (fun n => n) ∧ Monotone stair ∧
    (∀ n k, stair n ≤ k ↔ n ≤ k*(k+1)/2) ∧ definition_3_3_1_a (fun n => a^n) := by
  have e (n k : ℕ) : stair n ≤ k ↔ n ≤ k*(k+1)/2 := by
    have lower : n ≤ stair n * (stair n+1)/2 := Nat.find_spec (exists_triangular_bound n)
    refine ⟨fun h => lower.trans (Nat.div_le_div_right (by gcongr)), ?_⟩
    exact fun hk => Nat.find_min' (exists_triangular_bound n) hk
  exact ⟨fun i _ j _ h => Nat.cast_le.mpr h,fun i j h => (e _ _).mpr
    (h.trans ((e j _).mp le_rfl)),e,fun _ _ _ _ h => pow_le_pow_right₀ ha.le h⟩

-- 81:22-25 DecreasingExamples
theorem p081_l22 (p : 0 < b) (h : b < 1) : definition_3_3_1_b (fun n => 1/(n:ℝ)) ∧
    definition_3_3_1_b (fun n => 1/2^(n-1)) ∧ definition_3_3_1_b (fun n => b^n) :=
  ⟨fun _ hn _ _ e => one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by exact_mod_cast e),
    fun _ _ _ _ e => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right e _)),
    fun _ _ _ _ e => pow_le_pow_of_le_one p.le h.le e⟩

theorem turns (u : SeqR) (i j : ℕ) (p : 1 ≤ i) (q : 1 ≤ j) (h : u i > u (i+1)) (g : u j < u (j+1)) :
    ¬ definition_3_3_1 u := fun t => t.elim
  (fun k => h.not_ge (p081_l03.1.mp k i p)) (fun k => g.not_ge (p081_l03.2.mp k j q))

-- 81:27-28 NeitherDirection
theorem p081_l27 : ¬ definition_3_3_1 (fun n => (-1)^(n+1)) ∧
    ¬ definition_3_3_1 (fun n => (-1)^n*(n:ℝ)) :=
  ⟨turns _ 1 2 le_rfl (by decide) (by norm_num) (by norm_num),
    turns _ 2 1 (by decide) le_rfl (by norm_num) (by norm_num)⟩
-- 81:29-31 UltimatelyMonotone
theorem p081_l29 :
    let x : SeqR := fun n => if n = 1 then 7 else if n = 2 then 6 else if n = 3 then 2 else n-3
    let y : SeqR := fun n => if n = 1 then -2 else if n = 2 then 0 else 1/((n:ℝ)-2)
    ¬ definition_3_3_1 x ∧ MonotoneOn x (Ici 4) ∧ ¬ definition_3_3_1 y ∧ AntitoneOn y (Ici 3) := by
  intro x y
  refine ⟨turns _ 1 4 le_rfl (by decide) (by norm_num [x]) (by norm_num [x]),
    monotoneOn_nat_Ici_of_le_succ ?_,turns _ 3 1 (by decide) le_rfl (by norm_num [y]) (by norm_num [y]),
    antitoneOn_nat_Ici_of_succ_le ?_⟩
  · intro n hn; unfold x; split_ifs <;> first | omega | (push_cast; linarith)
  · intro n hn
    have h : (3:ℝ) ≤ n := by exact_mod_cast hn
    unfold y; split_ifs <;> first | omega | (apply one_div_le_one_div_of_le <;> push_cast <;> linarith)

theorem incLim {k : ℕ} (h : MonotoneOn u (Ici k)) (g : ∀ n ≥ k, u n ≤ a) :
    Lim u (sSup (u '' Ici k)) :=
  Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici h ⟨a,by rintro _ ⟨n,hn,rfl⟩; exact g n hn⟩
theorem decLim {k : ℕ} (h : AntitoneOn u (Ici k)) (g : ∀ n ≥ k, a ≤ u n) :
    Lim u (sInf (u '' Ici k)) :=
  Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici h ⟨a,by rintro _ ⟨n,hn,rfl⟩; exact g n hn⟩

-- 81:36-60 IncreasingSupremum
theorem theorem_3_3_2_a (h : definition_3_3_1_a u) (g : definition_3_2_1 u) :
    Lim u (sSup (u '' Ici 1)) := by
  obtain ⟨m,_,k⟩ := g
  exact incLim h fun n hn => (abs_le.mp (k n hn)).2
-- 81:39-82:8 DecreasingInfimum
theorem theorem_3_3_2_b (h : definition_3_3_1_b u) (g : definition_3_2_1 u) :
    Lim u (sInf (u '' Ici 1)) := by
  obtain ⟨m,_,k⟩ := g
  exact decLim h fun n hn => (abs_le.mp (k n hn)).1
-- 81:33-82:8 MonotoneConvergence
theorem theorem_3_3_2 (h : definition_3_3_1 u) : p066_l31 u ↔ definition_3_2_1 u :=
  ⟨fun ⟨_,t⟩ => theorem_3_2_2 t,fun g => h.elim (fun k => ⟨_,theorem_3_3_2_a k g⟩)
    (fun k => ⟨_,theorem_3_3_2_b k g⟩)⟩

-- 82:16-25 ReciprocalRootInfimum
theorem example_3_3_3_a : let x : SeqR := fun n => 1/Real.sqrt n
    definition_3_3_1_b x ∧ sInf (x '' Ici 1) = 0 ∧ Lim x 0 := by
  intro x
  have m : definition_3_3_1_b x := fun _ hn _ _ e => one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (Real.sqrt_le_sqrt (by exact_mod_cast e))
  have h := decLim m (a := 0) (by intros; unfold x; positivity)
  exact ⟨m,tendsto_nhds_unique h invRoot,invRoot⟩

-- 86:67-69 NestedEndpoints
theorem exercise_3_3_8 (p : definition_3_3_1_a u) (q : definition_3_3_1_b v)
    (e : ∀ n ≥ 1, u n ≤ v n) :
    ∃ a b, Lim u a ∧ Lim v b ∧ a ≤ b ∧ ∀ n ≥ 1, a ∈ Icc (u n) (v n) := by
  have t := incLim p (a := v 1) (fun n hn => (e n hn).trans (q (mem_Ici.mpr le_rfl) hn hn))
  have s := decLim q (a := u 1) (fun n hn => (p (mem_Ici.mpr le_rfl) hn hn).trans (e n hn))
  refine ⟨_,_,t,s,theorem_3_2_5 t s e,fun n hn => ⟨ge_of_tendsto t ?_,le_of_tendsto t ?_⟩⟩
  · filter_upwards [eventually_ge_atTop n] with k hk using p hn (hn.trans hk) hk
  · filter_upwards [eventually_ge_atTop n] with k hk using (e k (hn.trans hk)).trans (q hn (hn.trans hk) hk)
-- 86:71-72 MonotoneApproach
theorem exercise_3_3_9 {A : Set ℝ} (h : A.Infinite) (g : BddAbove A) :
    ∃ u : SeqR, definition_3_3_1_a u ∧ (∀ n ≥ 1, u n ∈ A) ∧ Lim u (sSup A) := by
  obtain ⟨x,m,_,t,p⟩ := (isLUB_csSup h.nonempty g).exists_seq_monotone_tendsto h.nonempty
  exact ⟨x,m.monotoneOn _,fun n _ => p n,t⟩

abbrev upper (u : SeqR) (n : ℕ) := sSup (u '' Ici n)
abbrev lower (u : SeqR) (n : ℕ) := sInf (u '' Ici n)

-- 86:74-77 TailExtrema
theorem exercise_3_3_10 (g : definition_3_2_1 u) :
    definition_3_3_1_b (upper u) ∧ definition_3_3_1_a (lower u) ∧
    (∀ n ≥ 1, lower u n ≤ u n ∧ u n ≤ upper u n) ∧
    p066_l31 (upper u) ∧ p066_l31 (lower u) ∧
    ∀ a, Lim (upper u) a → Lim (lower u) a → Lim u a := by
  obtain ⟨M,_,k⟩ := g
  have l (n : ℕ) (h : 1 ≤ n) : -M ∈ lowerBounds (u '' Ici n) := by
    rintro _ ⟨j,hj,rfl⟩; exact (abs_le.mp (k _ (h.trans hj))).1
  have r (n : ℕ) (h : 1 ≤ n) : M ∈ upperBounds (u '' Ici n) := by
    rintro _ ⟨j,hj,rfl⟩; exact (abs_le.mp (k _ (h.trans hj))).2
  have ne (n : ℕ) : (u '' Ici n).Nonempty := ⟨_,n,mem_Ici.mpr le_rfl,rfl⟩
  have p : definition_3_3_1_b (upper u) := fun i hi j _ e =>
    csSup_le_csSup ⟨M,r i hi⟩ (ne j) (image_mono (Ici_subset_Ici.mpr e))
  have q : definition_3_3_1_a (lower u) := fun i hi j _ e =>
    csInf_le_csInf ⟨-M,l i hi⟩ (ne j) (image_mono (Ici_subset_Ici.mpr e))
  have s (n : ℕ) (h : 1 ≤ n) : lower u n ≤ u n ∧ u n ≤ upper u n :=
    ⟨csInf_le ⟨_,l n h⟩ ⟨n,mem_Ici.mpr le_rfl,rfl⟩,le_csSup ⟨_,r n h⟩ ⟨n,mem_Ici.mpr le_rfl,rfl⟩⟩
  exact ⟨p,q,s,⟨_,decLim p fun n hn => (abs_le.mp (k n hn)).1.trans (s n hn).2⟩,
    ⟨_,incLim q fun n hn => (s n hn).1.trans (abs_le.mp (k n hn)).2⟩,
    fun _ a b => theorem_3_2_7 b a s⟩

abbrev Increasing := @definition_3_3_1_a
abbrev Decreasing := @definition_3_3_1_b
abbrev EitherDirection := @definition_3_3_1
abbrev SuccessorCriteria := @p081_l03
abbrev IncreasingExamples := @p081_l11
abbrev DecreasingExamples := @p081_l22
abbrev NeitherDirection := @p081_l27
abbrev UltimatelyMonotone := @p081_l29
abbrev IncreasingSupremum := @theorem_3_3_2_a
abbrev DecreasingInfimum := @theorem_3_3_2_b
abbrev MonotoneConvergence := @theorem_3_3_2
abbrev ReciprocalRootInfimum := @example_3_3_3_a
abbrev NestedEndpoints := @exercise_3_3_8
abbrev MonotoneApproach := @exercise_3_3_9
abbrev TailExtrema := @exercise_3_3_10

end
end Bartle.RealAnalysis.Chapter03
