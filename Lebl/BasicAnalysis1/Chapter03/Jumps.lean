import Lebl.BasicAnalysis1.Chapter03.Monotone
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Filter Set
open scoped Topology
variable {f : ℝ → ℝ} {c B : ℝ}

theorem leftGap (p : 0 < c) (e : c ≤ 1) (h : B < f c)
    (w : ∀ x ∈ Ico 0 c, f x ≤ B) : ¬ContinuousWithinAt f (Icc 0 1) c := by
  intro u
  have m := clusterIoo p ⟨p.le,le_rfl⟩
  haveI := accPt_principal_iff_nhdsWithin.mp m
  have k : Tendsto f (punct (Ioo 0 c) c) (𝓝 (f c)) :=
    u.mono fun _ hx => ⟨hx.1.1.le,hx.1.2.le.trans e⟩
  exact h.not_ge (le_of_tendsto k ((inPunct _ _).mono fun x hx => w x ⟨hx.1.le,hx.2⟩))

def steps (n : ℕ) := ∑ i ∈ Finset.range n, (1/2:ℝ)^i
def level (x : ℝ) := ⌊1/(1-x)⌋₊
def stairs (x : ℝ) := if x < 1 then x + steps (level x + 1) else 3
def threshold (k : ℕ) : ℝ := 1-1/(k:ℝ)

theorem p151_l23 (x : ℝ) (z : ℤ) :
    (⌊x⌋ = z ↔ (z : ℝ) ≤ x ∧ x < z + 1) ∧
    (x < 1 → (level x : ℤ) = ⌊1/(1-x)⌋) :=
  ⟨Int.floor_eq_iff,fun h => Int.natCast_floor_eq_floor (one_div_pos.mpr (sub_pos.mpr h)).le⟩
abbrev StaircaseFloor := p151_l23

theorem stepsClosed (n : ℕ) : steps n = 2-2*(1/2:ℝ)^n := by
  unfold steps
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  ring
theorem stepsStrict : StrictMono steps := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold steps
  rw [Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (by positivity)
theorem stairsStrict : StrictMonoOn stairs (Icc 0 1) := by
  intro x hx y hy e
  have h := e.trans_le hy.2
  rw [stairs,if_pos h,stairs]
  split_ifs with t
  · exact add_lt_add_of_lt_of_le e (stepsStrict.monotone
      (Nat.succ_le_succ (Nat.floor_mono (one_div_le_one_div_of_le
        (sub_pos.mpr t) (by linarith)))))
  · rw [stepsClosed]
    linarith [show 0 < (1/2:ℝ)^(level x+1) by positivity]
theorem thresholdFacts {k : ℕ} (hk : 0 < k) :
    threshold k ∈ Ico 0 1 ∧ 1/(1-threshold k) = (k:ℝ) ∧
    level (threshold k) = k := by
  have p : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have q : 0 < (k:ℝ) := by linarith
  have w : 1/(1-threshold k) = (k:ℝ) := by simp [threshold]
  exact ⟨⟨sub_nonneg.mpr ((div_le_iff₀ q).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩,w,by simp [level,w]⟩
theorem stairJump {k : ℕ} (h : 1 < k) :
    ¬ContinuousWithinAt stairs (Icc 0 1) (threshold k) := by
  obtain ⟨m,w,q⟩ := thresholdFacts (by omega : 0 < k)
  have p : 0 < threshold k := sub_pos.mpr
    ((div_lt_iff₀ (by positivity : 0 < (k:ℝ))).mpr (by simpa using (show 1 < (k:ℝ) by exact_mod_cast h)))
  apply leftGap (B := threshold k + steps k) p m.2.le
  · rw [stairs,if_pos m.2,q]
    linarith [stepsStrict (Nat.lt_succ_self k)]
  intro x hx
  have a := hx.2.trans m.2
  have b : 1/(1-x) < k := by
    rw [← w]
    exact one_div_lt_one_div_of_lt (sub_pos.mpr m.2) (sub_lt_sub_left hx.2 1)
  have t : level x < k := (Nat.floor_lt (one_div_pos.mpr (sub_pos.mpr a)).le).mpr b
  rw [stairs,if_pos a]
  exact add_le_add hx.2.le (stepsStrict.monotone t)

theorem p151_l30_counterexample : threshold 1 = 0 ∧
    ContinuousWithinAt stairs (Icc 0 1) (threshold 1) := by
  have z : threshold 1 = 0 := by norm_num [threshold]
  refine ⟨z,?_⟩
  rw [z]
  have u : ContinuousAt (fun x : ℝ => x + steps 2) 0 := continuousAt_id.add continuousAt_const
  apply u.continuousWithinAt.congr_of_eventuallyEq_of_mem _ (left_mem_Icc.mpr zero_le_one)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x hx h
  change x < 1/2 at h
  have a : x < 1 := by linarith
  have d := sub_pos.mpr a
  have e : level x = 1 := Nat.floor_eq_iff (one_div_pos.mpr d).le |>.mpr
    ⟨(le_div_iff₀ d).mpr (by norm_num; linarith [hx.1]),(div_lt_iff₀ d).mpr (by norm_num; linarith)⟩
  simp [stairs,a,e]
abbrev FirstStepIsContinuous := p151_l30_counterexample
theorem example_3_6_5_corrected :
    StrictMonoOn stairs (Icc 0 1) ∧ BoundedOn stairs (Icc 0 1) ∧ stairs 1 = 3 ∧
    (∀ k : ℕ, 1 < k → ¬ContinuousWithinAt stairs (Icc 0 1) (threshold k)) ∧
    {x ∈ Icc 0 1 | ¬ContinuousWithinAt stairs (Icc 0 1) x}.Countable ∧
    {x ∈ Icc 0 1 | ¬ContinuousWithinAt stairs (Icc 0 1) x}.Infinite := by
  have v : stairs 1 = 3 := by simp [stairs]
  refine ⟨stairsStrict,⟨3,?_⟩,v,fun _ h => stairJump h,
    corollary_3_6_4 (.inl stairsStrict.monotoneOn),?_⟩
  · intro x hx
    have a := stairsStrict.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1
    have b := stairsStrict.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2
    have z : stairs 0 = 3/2 := by norm_num [stairs,level,stepsClosed]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have inj : Function.Injective (fun n : ℕ => threshold (n+2)) := by
      intro n m h
      have k := congrArg level h
      rw [(thresholdFacts (show 0 < n+2 by omega)).2.2,
        (thresholdFacts (show 0 < m+2 by omega)).2.2] at k
      omega
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨Ico_subset_Icc_self (thresholdFacts (show 0 < n+2 by omega)).1,stairJump (by omega)⟩
abbrev CountablyInfiniteStaircase := example_3_6_5_corrected
abbrev exercise_3_6_4_corrected := example_3_6_5_corrected
abbrev StaircaseAfterFirstThreshold := exercise_3_6_4_corrected

def mass (q : ℕ → ℚ) (x : ℝ) (n : ℕ) : ℝ :=
  if 0 < x ∧ (q n : ℝ) ≤ x then (1/2:ℝ)^n else 0
def jumps (q : ℕ → ℚ) (x : ℝ) := ∑' n, mass q x n
def before (q : ℕ → ℚ) (x : ℝ) (n : ℕ) : ℝ :=
  if 0 < x ∧ (q n : ℝ) < x then (1/2:ℝ)^n else 0

theorem massSum (q : ℕ → ℚ) (x : ℝ) : Summable (mass q x) := by
  apply Summable.of_nonneg_of_le _ _
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)| < 1))
  · intro i; unfold mass; split <;> positivity
  · intro i; unfold mass; split <;> first | exact le_rfl | positivity
theorem massOrder (q : ℕ → ℚ) {x y : ℝ} (e : x ≤ y) (n : ℕ) : mass q x n ≤ mass q y n := by
  unfold mass
  split_ifs with h k
  · exact le_rfl
  · exact (k ⟨h.1.trans_le e,h.2.trans e⟩).elim
  · positivity
  · exact le_rfl
theorem jumpsMono (q : ℕ → ℚ) : Monotone (jumps q) :=
  fun x y e => (massSum q x).tsum_le_tsum (massOrder q e) (massSum q y)

theorem p154_l05 {q : ℕ → ℚ} (e : Function.Surjective q) (p : 0 < c)
    (m : c ∈ rationals) : ∃ B < jumps q c, ∀ x < c, jumps q x ≤ B := by
  obtain ⟨a,rfl⟩ := m
  obtain ⟨i,rfl⟩ := e a
  have t : ∀ n, before q (q i) n ≤ mass q (q i) n := by
    intro n
    unfold before mass
    split_ifs with h k
    · exact le_rfl
    · exact (k ⟨h.1,h.2.le⟩).elim
    · positivity
    · exact le_rfl
  have s := Summable.of_nonneg_of_le (fun n => by unfold before; split <;> positivity)
    t (massSum q (q i))
  refine ⟨∑' n, before q (q i) n,s.tsum_lt_tsum (i := i) t ?_ (massSum q _),?_⟩
  · simp [before,mass,p]; positivity
  · intro x l
    apply (massSum q x).tsum_le_tsum _ s
    intro n
    unfold before mass
    split_ifs with h k
    · exact le_rfl
    · exact (k ⟨p,h.2.trans_lt l⟩).elim
    · positivity
    · exact le_rfl
abbrev RationalMassGap := @p154_l05

theorem exercise_3_6_11 : ∃ f : ℝ → ℝ, MonotoneOn f (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, x ∈ rationals → ¬ContinuousWithinAt f (Icc 0 1) x) ∧
    ∀ J, Chapter01.BookInterval J → ¬J ⊆ f '' Icc 0 1 := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  refine ⟨jumps q,(jumpsMono q).monotoneOn,?_,?_⟩
  · intro x hx r
    rcases hx.1.eq_or_lt with h|h
    · subst x
      obtain ⟨i,hi⟩ := hq 0
      have z : jumps q 0 = 0 := by simp [jumps,mass]
      intro u
      haveI := accPt_principal_iff_nhdsWithin.mp (p113_l20.mpr ⟨le_rfl,zero_le_one⟩)
      have t : Tendsto (jumps q) (punct (Ioo 0 1) 0) (𝓝 0) := by
        have t' : Limit (Ioo 0 1) (jumps q) 0 (jumps q 0) :=
          u.mono (diff_subset.trans Ioo_subset_Icc_self)
        simpa only [z] using t'
      have a : (1/2:ℝ)^i ≤ 0 := by
        apply ge_of_tendsto t
        filter_upwards [inPunct (Ioo 0 1) 0] with x m
        have k := (massSum q x).le_tsum i (fun n _ => by unfold mass; split <;> positivity)
        simpa [mass,hi,m.1,m.1.le,jumps] using k
      exact (not_le.mpr (by positivity)) a
    obtain ⟨b,w,k⟩ := p154_l05 hq h r
    exact leftGap h hx.2 w (fun _ m => k _ m.2)
  · intro J j sub
    obtain ⟨x,hx,y,hy,l⟩ := (intervalOrd.mp j).1.exists_lt
    obtain ⟨a,ha,rfl⟩ := sub hx
    obtain ⟨b,hb,rfl⟩ := sub hy
    have ab : a < b := lt_of_not_ge fun d => l.not_ge (jumpsMono q d)
    obtain ⟨r,u,v⟩ := exists_rat_btwn ab
    obtain ⟨B,lo,w⟩ := p154_l05 hq (ha.1.trans_lt u) ⟨r,rfl⟩
    obtain ⟨t,s,d⟩ := exists_between lo
    obtain ⟨x,_,rfl⟩ := sub ((intervalOrd.mp j).2.out hx hy
      (show t ∈ Icc (jumps q a) (jumps q b) from
        ⟨(w _ u).trans s.le,d.le.trans (jumpsMono q v.le)⟩))
    rcases lt_or_ge x (r:ℝ) with m|m
    · exact s.not_ge (w x m)
    · exact d.not_ge (jumpsMono q m)
abbrev DenseRationalJumps := exercise_3_6_11
theorem p151_l41 : ∃ f : ℝ → ℝ, MonotoneOn f (Icc 0 1) ∧
    ∀ x ∈ Icc 0 1, x ∈ rationals → ¬ContinuousWithinAt f (Icc 0 1) x := by
  obtain ⟨f,h,p,_⟩ := exercise_3_6_11
  exact ⟨f,h,p⟩
abbrev MonotoneWithDenseJumps := p151_l41

end Lebl.BasicAnalysis1.Chapter03
