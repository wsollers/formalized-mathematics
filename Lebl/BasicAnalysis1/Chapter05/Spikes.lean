import Lebl.BasicAnalysis1.Chapter05.Improper

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Real Filter
open scoped Topology

def radius (n : ℕ) : ℝ := 1/(4*2^n*((n:ℝ)+1))
def center (n : ℕ) : ℝ := (n:ℝ)+1/2
def tent (n : ℕ) (x : ℝ) := ((n:ℝ)+1)*max 0 (1-|x-center n|/radius n)
def spikes (x : ℝ) := tent ⌊x⌋₊ x

theorem radiusBounds (n : ℕ) : 0 < radius n ∧ radius n ≤ 1/2 := by
  unfold radius
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  have h : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) (Nat.cast_nonneg (α := ℝ) n)]

theorem tentZero (n : ℕ) {x : ℝ} (h : radius n ≤ |x-center n|) : tent n x = 0 := by
  have i := (one_le_div (radiusBounds n).1).mpr h
  simp [tent,max_eq_left (sub_nonpos.mpr i)]

theorem spikesCell (n : ℕ) : EqOn spikes (tent n) (Icc n ((n:ℝ)+1)) := by
  intro x hx
  unfold spikes
  rcases hx.2.eq_or_lt with e|e
  · subst x
    rw [show ⌊(n:ℝ)+1⌋₊ = n+1 by rw [← Nat.cast_succ,Nat.floor_natCast]]
    rw [tentZero (n+1),tentZero n]
    · unfold center; rw [show (n:ℝ)+1-(n+1/2) = 1/2 by ring,abs_of_pos (by norm_num)]
      exact (radiusBounds n).2
    unfold center; push_cast
    rw [show (n:ℝ)+1-(n+1+1/2) = -(1/2) by ring,abs_neg,abs_of_pos (by norm_num)]
    exact (radiusBounds (n+1)).2
  rw [(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx.1)).mpr ⟨hx.1,e⟩]

theorem spikesContinuous : ContinuousOn spikes (Ici 0) := by
  have h (n : ℕ) : ContinuousOn spikes (Icc 0 (n:ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← Icc_union_Icc_eq_Icc (Nat.cast_nonneg n)
        (show (n:ℝ) ≤ n+1 by linarith)]
      exact ih.union_of_isClosed ((show Continuous (tent n) by unfold tent; fun_prop).continuousOn.congr
        (spikesCell n)) isClosed_Icc isClosed_Icc
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt x
  apply (h n x ⟨hx,hn.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)]
    with y i j using ⟨i,le_of_lt j⟩

theorem p225_l26 (n : ℕ) :
    area spikes n (n+1) ≤ 1/2^n - 1/2^(n+1) ∧ area spikes n (n+1) < 1/2^n := by
  let l := center n-radius n
  let r := center n+radius n
  obtain ⟨u,v⟩ := radiusBounds n
  have i : (n:ℝ) ≤ l := by unfold l center; linarith
  have e : l ≤ r := by unfold l r; linarith
  have j : r ≤ (n:ℝ)+1 := by unfold r center; linarith
  have a := flat (f := spikes) i 0 fun x hx => by
    rw [spikesCell n ⟨hx.1.le,hx.2.le.trans (e.trans j)⟩]
    exact tentZero n ((show radius n ≤ -(x-center n) by unfold l at hx; linarith [hx.2]).trans
      (neg_le_abs _))
  have b := flat (f := spikes) j 0 fun x hx => by
    rw [spikesCell n ⟨i.trans (e.trans hx.1.le),hx.2.le⟩]
    exact tentZero n ((show radius n ≤ x-center n by unfold r at hx; linarith [hx.1]).trans
      (le_abs_self _))
  have k := lemma_5_2_7 e (spikesContinuous.mono fun _ hx =>
    (Nat.cast_nonneg _).trans (i.trans hx.1))
  have m := p185_l74 k (M := (n:ℝ)+1) fun x hx => by
    rw [spikesCell n (Icc_subset_Icc i j hx),tent,abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) u.le))
  have d : ((n:ℝ)+1)*(r-l) = 1/2^n - 1/2^(n+1) := by
    unfold r l radius
    rw [pow_succ]
    field_simp
    ring
  rw [((a.join (show Has spikes l r (area spikes l r) from ⟨k,rfl⟩)).join b).2]
  constructor <;> linarith [(abs_le.mp m).2,show (0:ℝ) < 1/2^(n+1) by positivity]
abbrev SummableUnitCellBudget := p225_l26

theorem exercise_5_5_10 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ f x) ∧
      ¬ BddAbove (f '' Ici 0) ∧ (∃ L, HasTail f 0 L) ∧ ¬ ∃ L, Tendsto f atTop (𝓝 L) := by
  have p : ∀ x ≥ 0, 0 ≤ spikes x := fun x _ => by unfold spikes tent; positivity
  have t : Ray spikes 0 := fun _ e => lemma_5_2_7 e (spikesContinuous.mono Icc_subset_Ici_self)
  have h (n : ℕ) : area spikes 0 n ≤ 1-1/2^n := by
    induction n with
    | zero => simp [(point spikes 0).2]
    | succ n ih =>
      rw [Nat.cast_succ,t.split (Nat.cast_nonneg n) (by linarith)]
      linarith [(p225_l26 n).1]
  have high (K : ℝ) : ∃ x : ℝ, K < x ∧ 0 ≤ x ∧ K < spikes x := by
    obtain ⟨n,i⟩ := exists_nat_gt K
    refine ⟨center n,by unfold center; linarith,by unfold center; positivity,?_⟩
    rw [spikesCell n (by unfold center; constructor <;> linarith)]
    simpa [tent] using (show K < (n:ℝ)+1 by linarith)
  refine ⟨spikes,spikesContinuous,p,?_,positiveConverges t p ⟨1,?_⟩,?_⟩
  · rintro ⟨M,k⟩
    obtain ⟨x,_,i,j⟩ := high M
    exact j.not_ge (k ⟨x,i,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,i⟩ := exists_nat_gt x
    exact (t.increasing p hx (mem_Ici.mpr (Nat.cast_nonneg n)) i.le).trans
      ((h n).trans (sub_le_self _ (by positivity)))
  rintro ⟨L,k⟩
  obtain ⟨M,w⟩ := eventually_atTop.mp (k.eventually (gt_mem_nhds (show L < L+1 by linarith)))
  obtain ⟨x,i,_,j⟩ := high (max M (L+1))
  exact j.not_ge ((w _ ((le_max_left _ _).trans i.le)).le.trans (le_max_right _ _))
abbrev SummableTallTents := exercise_5_5_10

def alternatingWave (x : ℝ) := (2*π)*sin (2*π*x)

theorem p225_l36 (n : ℕ) :
    (∀ x ∈ Ioo (n:ℝ) (n+1/2), 0 < alternatingWave x) ∧
    (∀ x ∈ Ioo ((n:ℝ)+1/2) (n+1), alternatingWave x < 0) := by
  have t (x : ℝ) : sin (2*π*x) = sin (2*π*(x-n)) := by
    rw [← sin_add_nat_mul_two_pi (2*π*(x-n)) n,show 2*π*(x-n)+n*(2*π) = 2*π*x by ring]
  constructor
  · intro x hx
    unfold alternatingWave
    rw [t]
    exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi
      (by nlinarith [mul_pos pi_pos (sub_pos.mpr hx.1)])
      (by nlinarith [mul_pos pi_pos (sub_pos.mpr hx.2)]))
  intro x hx
  unfold alternatingWave
  rw [t,show 2*π*(x-n) = 2*π*(x-n-1/2)+π by ring,sin_add_pi]
  exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi
    (by nlinarith [mul_pos pi_pos (sub_pos.mpr hx.1)])
    (by nlinarith [mul_pos pi_pos (sub_pos.mpr hx.2)])))
abbrev OppositeHalfCellSigns := p225_l36

theorem exercise_5_5_11 :
    ∃ f : ℝ → ℝ, Ray f 0 ∧ Tendsto (fun n : ℕ => area f 0 n) atTop (𝓝 0) ∧
      ¬ ∃ L, HasTail f 0 L := by
  let f := alternatingWave
  have c : Continuous f := by unfold f alternatingWave; fun_prop
  have w (x : ℝ) : area f 0 x = 1-cos (2*π*x) := by
    rw [everywhere c (F := fun t => -cos (2*π*t)) ?_]
    · simp; ring
    intro t
    convert! (((hasDerivAt_id' t).const_mul (2*π)).cos).neg using 1
    unfold f alternatingWave; ring
  have z : Tendsto (fun n : ℕ => area f 0 n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [w,show 2*π*(n:ℝ) = 0+n*(2*π) by ring,cos_add_nat_mul_two_pi,cos_zero,sub_self]
  refine ⟨f,fun _ e => lemma_5_2_7 e c.continuousOn,z,?_⟩
  rintro ⟨L,k⟩
  have l := tendsto_nhds_unique (k.2.comp tendsto_natCast_atTop_atTop) z
  have t := k.2.comp (tendsto_atTop_add_const_right atTop (1/2:ℝ) tendsto_natCast_atTop_atTop)
  have r : Tendsto (fun n : ℕ => area f 0 ((n:ℝ)+1/2)) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [w,show 2*π*((n:ℝ)+1/2) = π+n*(2*π) by ring,cos_add_nat_mul_two_pi,cos_pi]
    norm_num
  linarith [tendsto_nhds_unique t r]
abbrev IntegerCutoffsMissOscillation := exercise_5_5_11

end Lebl.BasicAnalysis1.Chapter05
