import Bartle.RealAnalysis.Chapter03.Condensation

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Finset
variable {x : SeqR}

def alt (x : SeqR) (n : ℕ) := (-1:ℝ)^(n+1)*x n
abbrev evenSum (x : SeqR) (n : ℕ) := ps (alt x) (2*n)
abbrev oddSum (x : SeqR) (n : ℕ) := ps (alt x) (2*n+1)

theorem paritySteps (x : SeqR) (n : ℕ) : oddSum x n = evenSum x n+x (2*n+1) ∧
    evenSum x (n+1) = oddSum x n-x (2*n+2) := by
  unfold oddSum evenSum
  rw [show 2*(n+1) = 2*n+1+1 by omega,(p101_l26 _).2 (2*n+1),(p101_l26 _).2 (2*n)]
  norm_num [alt,pow_mul,pow_succ,sub_eq_add_neg]

-- 104:66-80 AlternatingBounds
theorem p104_l66 (p : ∀ n ≥ 1, 0 < x n) (q : StrictAntiOn x (Set.Ici 1)) :
    StrictMono (evenSum x) ∧ StrictAnti (oddSum x) ∧
    ∀ n, 0 ≤ evenSum x n ∧ evenSum x n < oddSum x n ∧ oddSum x n ≤ x 1 := by
  have a : StrictMono (evenSum x) := strictMono_nat_of_lt_succ fun n => by
    have e : x (2*n+2) < x (2*n+1) := q (by show 1 ≤ 2*n+1; omega) (by show 1 ≤ 2*n+2; omega) (by omega)
    linarith [(paritySteps x n).1,(paritySteps x n).2]
  have b : StrictAnti (oddSum x) := strictAnti_nat_of_succ_lt fun n => by
    have e : x (2*(n+1)+1) < x (2*n+2) := q (by show 1 ≤ 2*n+2; omega)
      (by show 1 ≤ 2*(n+1)+1; omega) (by omega)
    linarith [(paritySteps x (n+1)).1,(paritySteps x n).2]
  have e : evenSum x 0 = 0 := by simp [evenSum,ps,definition_3_7_1]
  have g : oddSum x 0 = x 1 := by simpa [e] using (paritySteps x 0).1
  exact ⟨a,b,fun n => ⟨e ▸ a.monotone (Nat.zero_le n),by
    rw [(paritySteps x n).1]; exact lt_add_of_pos_right _ (p _ (by omega)),
    (b.antitone (Nat.zero_le n)).trans_eq g⟩⟩

-- 104:79-105:4 AlternatingCommonLimit
theorem p104_l79 (p : ∀ n ≥ 1, 0 < x n) (q : StrictAntiOn x (Set.Ici 1)) (t : Lim x 0) :
    ∃ a, Lim (evenSum x) a ∧ Lim (oddSum x) a ∧ sumsTo (alt x) a := by
  obtain ⟨m,_,e⟩ := p104_l66 p q
  have l := incLim (k := 0) (m.monotone.monotoneOn _) (a := x 1) fun n _ => (e n).2.1.le.trans (e n).2.2
  have y := t.comp (show StrictMono (fun n : ℕ => 2*n+1) from fun _ _ h => by dsimp only; omega).tendsto_atTop
  have g := l.add y
  rw [add_zero] at g
  have o : Lim (oddSum x) (sSup (evenSum x '' Set.Ici 0)) :=
    g.congr' (Eventually.of_forall fun n => (paritySteps x n).1.symm)
  refine ⟨_,l,o,(exercise_3_4_5 (z := ps (alt x)) (x := fun n => ps (alt x) (2*n-1))
    (y := evenSum x) (fun _ _ => rfl) (fun _ _ => rfl)).mpr ⟨?_,l⟩⟩
  apply (theorem_3_1_9 1).mp
  exact o.congr' (Eventually.of_forall fun n => by
    unfold oddSum definition_3_1_8; dsimp only; rw [show 2*(n+1)-1 = 2*n+1 by omega])

abbrev recips : SeqR := fun n => 1/(n:ℝ)
-- 104:66-78 AlternatingHarmonicEvenSum
theorem p104_l68 (n : ℕ) : evenSum recips n = blockH n := by
  induction n with
  | zero => simp [evenSum,blockH,ps,definition_3_7_1]
  | succ n ih =>
    rw [(paritySteps _ _).2,(paritySteps _ _).1,ih]
    unfold recips blockH
    rw [show 2*(n+1) = 2*n+1+1 by omega,harmStep (2*n+1),harmStep (2*n),harmStep n]
    push_cast
    have e : 1/(2*(n:ℝ)+2) = (1/(n+1))/2 := by field_simp
    rw [show 2*(n:ℝ)+1+1 = 2*n+2 by ring]; linarith
-- 104:51-105:4 AlternatingHarmonicSum
theorem example_3_7_6_f : sumsTo (fun n => (-1:ℝ)^(n+1)/n) (Real.log 2) := by
  obtain ⟨a,l,_,h⟩ := p104_l79 (x := recips) (by intro n hn; unfold recips; positivity)
    (fun _ hn _ _ e => one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hn) (by exact_mod_cast e)) example_3_1_6_a
  have s : a = Real.log 2 := tendsto_nhds_unique l (by
    rw [show evenSum recips = blockH from funext p104_l68]; exact exercise_3_3_11.2)
  rw [← s]
  rw [show (fun n : ℕ => (-1:ℝ)^(n+1)/n) = alt recips by
    funext n; simp [alt,recips,div_eq_mul_inv]]
  exact h
abbrev invRoots : SeqR := fun n => 1/Real.sqrt n
theorem rootParity : StrictMono (evenSum invRoots) ∧ StrictAnti (oddSum invRoots) ∧
    ∀ n, 0 ≤ evenSum invRoots n ∧ evenSum invRoots n < oddSum invRoots n ∧ oddSum invRoots n ≤ invRoots 1 :=
  p104_l66 (by intro n hn; unfold invRoots; positivity) (fun i hi j _ e =>
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi)) (Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast e)))

def signedRoots (n : ℕ) := (-1:ℝ)^n/Real.sqrt n
theorem signFlip (n) : ps signedRoots n = -ps (alt invRoots) n := by
  simp [ps,definition_3_7_1,signedRoots,alt,invRoots,pow_succ,div_eq_mul_inv,sum_neg_distrib]
-- 376:70-71 AlternatingRootBounds
theorem hint_3_7_7 :
    let s := ps signedRoots
    StrictAnti (fun n => s (2*n)) ∧ StrictMono (fun n => s (2*n+1)) ∧
    (∀ n, -1 ≤ s n ∧ s n ≤ 0) ∧ ∀ n, s (2*n)-s (2*n+1) = 1/Real.sqrt (2*n+1) := by
  intro s
  obtain ⟨m,g,e⟩ := rootParity
  refine ⟨fun i j h => by dsimp only; unfold s; rw [signFlip,signFlip]; exact neg_lt_neg (m h),
    fun i j h => by dsimp only; unfold s; rw [signFlip,signFlip]; exact neg_lt_neg (g h),?_,?_⟩
  · intro n
    obtain ⟨p,q,t⟩ := e (n/2)
    have k : invRoots 1 = 1 := by simp [invRoots]
    unfold s
    rw [signFlip]
    by_cases h : n%2 = 0
    · have b : ps (alt invRoots) n = evenSum invRoots (n/2) := by
        unfold evenSum; rw [show 2*(n/2) = n by omega]
      constructor <;> linarith
    · have b : ps (alt invRoots) n = oddSum invRoots (n/2) := by
        unfold oddSum; rw [show 2*(n/2)+1 = n by omega]
      constructor <;> linarith
  · intro n
    unfold s; rw [signFlip,signFlip]
    change -evenSum invRoots n - -oddSum invRoots n = _
    rw [(paritySteps _ _).1]; simp [invRoots]
-- 107:36-44 AlternatingRootSeries
theorem exercise_3_7_7 : ordered signedRoots := by
  obtain ⟨a,_,_,l⟩ := p104_l79 (x := invRoots) (by intro n hn; unfold invRoots; positivity)
    (fun _ hi _ _ e => one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi))
      (Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast e)))
    (by change Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (𝓝 0)
        simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp exercise_3_6_4_a)
  exact ⟨-a,l.neg.congr' (Eventually.of_forall fun n => (signFlip n).symm)⟩

abbrev AlternatingBounds := @p104_l66
abbrev AlternatingCommonLimit := @p104_l79
abbrev AlternatingHarmonicEvenSum := @p104_l68
abbrev AlternatingHarmonicSum := @example_3_7_6_f
abbrev AlternatingRootBounds := @hint_3_7_7
abbrev AlternatingRootSeries := @exercise_3_7_7

end
end Bartle.RealAnalysis.Chapter03
