import Tao.Analysis1.Chapter11.Monotone

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter07
open scoped Classical
variable {f : ℝ → ℝ} {a b : ℝ}

def area (f : ℝ → ℝ) (x : ℝ) := lower id (Icc 0 x) f
def finiteArea (f : ℝ → ℝ) := ∃ M, ∀ x : ℝ, 0 < x → area f x ≤ M
def samples (f : ℝ → ℝ) (n : ℕ) := f n

theorem antiArea (h : AntitoneOn f (Ici 0)) (x : ℝ) : RI (Icc 0 x) f (area f x) := by
  obtain ⟨t,u⟩ := proposition_11_6_1 (.inr (h.mono (show Icc 0 x ⊆ Ici 0 from fun _ m => m.1)))
  unfold area; rw [u.low]; exact u

theorem antiBlock (h : AntitoneOn f (Ici 0)) (m : 0 ≤ a) (d : a ≤ b) :
    f b * (b-a) ≤ area f b - area f a ∧ area f b - area f a ≤ f a * (b-a) := by
  have r := (antiArea h b).restrict (boxCC (a := a) (b := b)) (Icc_subset_Icc m le_rfl)
  have e := (antiArea h b).unique (RI.append (antiArea h a) r m d)
  have l := (RIcc d (f b)).mono r (fun x u => h (m.trans u.1) (m.trans d) u.2)
  have k := r.mono (RIcc d (f a)) (fun x u => h m (m.trans u.1) u.1)
  constructor <;> linarith

theorem areaZero (f : ℝ → ℝ) : area f 0 = 0 :=
  (remark_11_3_8 (show (Icc (0:ℝ) 0).Subsingleton by simp) f).low

theorem exercise_11_6_3_hint (h : AntitoneOn f (Ici 0)) (N : ℕ) :
    (∑ n ∈ Finset.range N, f ((n:ℝ)+1)) ≤ area f N ∧
    area f N ≤ ∑ n ∈ Finset.range N, f n := by
  induction N with
  | zero => simp [areaZero]
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ]
    have k := antiBlock h (Nat.cast_nonneg N) (show (N:ℝ) ≤ N+1 by linarith)
    constructor <;> linarith
abbrev RightAndLeftUnitRectangles := @exercise_11_6_3_hint

theorem proposition_11_6_4 (h : AntitoneOn f (Ici 0)) (p : ∀ x ∈ Ici (0:ℝ), 0 ≤ f x) :
    SeriesConverges (samples f) ↔ finiteArea f := by
  have z (n : ℕ) : 0 ≤ samples f n := p n (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · rintro ⟨L,t⟩
    refine ⟨L,fun x d => ?_⟩
    obtain ⟨n,k⟩ := exists_nat_gt x
    exact (RI.subinterval (antiArea h n) (antiArea h x) (Icc_subset_Icc le_rfl k.le)
      (fun y m => p y m.1)).trans ((exercise_11_6_3_hint h n).2.trans (prefix_le_limit z t n))
  rintro ⟨M,m⟩
  apply (proposition_7_3_1 z).mpr
  refine ⟨max M 0 + f 0,fun n => ?_⟩
  change (∑ j ∈ Finset.range (n+1), f j) ≤ _
  rw [Finset.sum_range_succ',Nat.cast_zero]
  simp only [Nat.cast_succ]
  apply add_le_add_left
  apply (exercise_11_6_3_hint h n).1.trans
  rcases n.eq_zero_or_pos with rfl|v
  · simpa [areaZero] using (le_max_right M 0)
  exact (m n (by positivity)).trans (le_max_left _ _)
abbrev OrderedIntegralTest := @proposition_11_6_4
abbrev exercise_11_6_3 := @proposition_11_6_4
abbrev IntegralTestProof := @exercise_11_6_3

def spikes (x : ℝ) : ℝ := if ∃ n : ℕ, x = n then 1 else 0
@[simp] theorem spikeNat (n : ℕ) : spikes n = 1 := if_pos ⟨n,rfl⟩
theorem spikeGap (n : ℕ) (x : ℝ) (m : x ∈ Ioo (n:ℝ) (n+1)) : spikes x = 0 := by
  refine if_neg ?_
  rintro ⟨j,rfl⟩
  have l : n < j := by exact_mod_cast m.1
  have u : j < n+1 := by exact_mod_cast m.2
  omega

theorem spikeIntegral (x : ℝ) (d : 0 ≤ x) : RI (Icc 0 x) spikes 0 := by
  have a (n : ℕ) : RI (Icc 0 n) spikes 0 := by
    induction n with
    | zero => simp only [Nat.cast_zero,Icc_self]; exact remark_11_3_8 subsingleton_singleton _
    | succ n ih =>
      rw [Nat.cast_succ]
      have c := Has.zero (positiveId _) boxOO (spikeGap n)
      have k := c.join (remark_11_3_8 (subsingleton_singleton (a := (n:ℝ)+1)) spikes)
        (boxOC (a := n) (b := n+1)) (positiveId _) (by ext; simp <;> grind)
        (by rw [disjoint_left]; simp <;> grind)
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
      simpa using ih.join k (boxCC (a := 0) (b := n+1)) (positiveId _)
        (by ext; simp <;> grind) (by rw [disjoint_left]; simp <;> grind)
  obtain ⟨n,k⟩ := exists_nat_gt x
  have s := Icc_subset_Icc (le_refl (0:ℝ)) k.le
  have b := (a n).restrict boxCC s
  have pos (y : ℝ) : 0 ≤ spikes y := by unfold spikes; split <;> norm_num
  rwa [le_antisymm (RI.subinterval (a n) b s (fun y _ => pos y))
    (b.nonneg (fun y _ => pos y))] at b

theorem exercise_11_6_4_reverse :
    (∀ x ∈ Ici (0:ℝ), 0 ≤ spikes x) ∧ ¬ AntitoneOn spikes (Ici 0) ∧
    (∀ x > 0, RI (Icc 0 x) spikes 0) ∧ finiteArea spikes ∧ ¬ SeriesConverges (samples spikes) := by
  refine ⟨fun x _ => by unfold spikes; split <;> norm_num,?_,fun x h => spikeIntegral x h.le,
    ⟨0,fun x h => (spikeIntegral x h.le).low.le⟩,?_⟩
  · intro h
    have v := h (show (1/2:ℝ) ∈ Ici 0 by norm_num) (show ((1:ℕ):ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    rw [spikeNat,spikeGap 0 _ (by norm_num)] at v; norm_num at v
  intro h
  obtain ⟨M,u⟩ := (proposition_7_3_1 (a := samples spikes) (by simp [samples])).mp h
  obtain ⟨n,e⟩ := exists_nat_gt M
  have v : (∑ j ∈ Finset.range (n+1), spikes j) ≤ M := u n
  simp at v; linarith
abbrev ZeroAreasDivergentSamples := exercise_11_6_4_reverse

def offGrid (x : ℝ) := 1 - spikes x
theorem exercise_11_6_4_forward :
    (∀ x ∈ Ici (0:ℝ), 0 ≤ offGrid x) ∧ ¬ AntitoneOn offGrid (Ici 0) ∧
    (∀ x > 0, RI (Icc 0 x) offGrid x) ∧ SeriesConverges (samples offGrid) ∧ ¬ finiteArea offGrid := by
  have a (x : ℝ) (d : 0 < x) : RI (Icc 0 x) offGrid x := by
    unfold offGrid
    simpa [Pi.sub_def] using (RIcc d.le 1).sub (spikeIntegral x d.le)
  refine ⟨fun x _ => by unfold offGrid spikes; split <;> norm_num,?_,a,?_,?_⟩
  · intro h
    have v := h (show ((0:ℕ):ℝ) ∈ Ici 0 by norm_num) (show (1/2:ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    unfold offGrid at v; rw [spikeNat,spikeGap 0 _ (by norm_num)] at v; norm_num at v
  · apply (proposition_7_3_1 (a := samples offGrid) (by simp [samples,offGrid])).mpr
    refine ⟨0,fun n => ?_⟩
    change (∑ j ∈ Finset.range (n+1), offGrid j) ≤ 0
    simp [offGrid]
  rintro ⟨M,h⟩
  obtain ⟨x,d,v⟩ := exists_gt (max M 0) |>.imp fun x m => And.intro
    ((le_max_right M 0).trans_lt m) ((le_max_left M 0).trans_lt m)
  exact v.not_ge ((a x d).low.symm.trans_le (h x d))
abbrev ZeroSamplesUnboundedAreas := exercise_11_6_4_forward

end Tao.Analysis1.Chapter11
