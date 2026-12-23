import Kinsey.TopologyOfSurfaces.Chapter08.Coordinates

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter07 Set
open scoped Classical
noncomputable section

namespace Frame
variable {X : Type} [TopologicalSpace X] {K : Frame X}

def weights (K : Frame X) (x : X) (s : K.Tile) : ℝ := s.val.card * gap s x

lemma positive (s : K.Tile) (x : X) : 0 < K.weights x s ↔ 0 < gap s x :=
  mul_pos_iff_of_pos_left (size_pos s)

lemma unitMass (K : Frame X) (x : X) : ∑ s, K.weights x s = 1 := by
  calc
    _ = ∑ s : K.Tile, ∑ v, layer s x v :=
      Finset.sum_congr rfl (fun s _ => (mass _ _).symm)
    _ = 1 := by rw [Finset.sum_comm]; simp_rw [telescope]; exact K.total x

def share (b : K.Tile → ℝ) (s : K.Tile) (v : K.V) :=
  if v ∈ s.val then b s / s.val.card else 0

lemma share_nn {b : K.Tile → ℝ} (hb : ∀ s, 0 ≤ b s) (s : K.Tile) (v : K.V) :
    0 ≤ share b s v := by
  unfold share
  split
  · exact div_nonneg (hb _) (size_pos _).le
  · exact le_rfl

lemma recover (x : X) (v : K.V) : ∑ s, share (K.weights x) s v = K.w x v := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (telescope x v)
  intro s _
  simp [share,layer,weights,mul_div_cancel_left₀ _ (size_pos s).ne']

lemma build {x : X} (b : K.Tile → ℝ) (hb : ∀ s, 0 ≤ b s) (hu : ∑ s, b s = 1)
    (sub : ∀ s, 0 < b s → s.val ⊆ K.active x)
    (chain : ∀ s t, 0 < b s → 0 < b t → s.val ⊆ t.val ∨ t.val ⊆ s.val) :
    ∃ y, K.weights y = b := by
  let a := fun v => ∑ s, share b s v
  have ha : ∑ v, a v = 1 := by
    unfold a
    rw [Finset.sum_comm,← hu]
    apply Finset.sum_congr rfl
    intro s _
    unfold share
    rw [mass,mul_div_cancel₀ _ (size_pos s).ne']
  obtain ⟨y,hy⟩ := K.fill x a (fun v => Finset.sum_nonneg (fun s _ => share_nn hb s v)) ha
    (by
      intro v hv
      by_contra he
      apply hv.ne'
      apply Finset.sum_eq_zero
      intro s _
      by_cases h : 0 < b s
      · have hn : v ∉ s.val := fun hv => he ((K.mem_active _ _).mp (sub s h hv))
        simp [share,hn]
      · simp [share,le_antisymm (le_of_not_gt h) (hb s)])
  have lower (s : K.Tile) : b s ≤ K.weights y s := by
    by_cases hs : 0 < b s
    case neg => exact (le_of_not_gt hs).trans (mul_nonneg (size_pos _).le (gap_nn _ _))
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' (tile_live s) (K.w y)
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup'
      ((tile_live s).mono (Finset.subset_univ _)) (fun v => if v ∈ s.val then 0 else K.w y v)
    change floorIn s y = _ at he
    change ceilOut s y = _ at hj
    unfold weights
    rw [mul_comm,← div_le_iff₀ (size_pos s)]
    apply le_trans _ (le_max_left _ _)
    rw [he,hj,hy]
    split
    · rw [sub_zero,← show share b s i = b s / s.val.card by simp [share,hi]]
      exact Finset.single_le_sum (fun t _ => share_nn hb t i) (Finset.mem_univ s)
    · have hjs : j ∉ s.val := ‹_›
      change b s / _ ≤ (∑ t, share b t i) - ∑ t, share b t j
      rw [← Finset.sum_sub_distrib,← show share b s i - share b s j = b s / s.val.card by
        simp [share,hi,hjs]]
      refine Finset.single_le_sum (f := fun t => share b t i - share b t j) ?_
        (Finset.mem_univ s)
      intro t _
      by_cases ht : 0 < b t
      · rcases chain s t hs ht with h|h
        · by_cases h' : j ∈ t.val
          · simp [share,h hi,h']
          · simpa [share,h'] using share_nn hb t i
        · have h' : j ∉ t.val := fun e => hjs (h e)
          simpa [share,h'] using share_nn hb t i
      · simp [share,le_antisymm (le_of_not_gt ht) (hb t)]
  refine ⟨y,funext fun s => le_antisymm (le_of_not_gt fun h => ?_) (lower _)⟩
  have bad := Finset.sum_lt_sum (s := Finset.univ) (fun t _ => lower t)
    ⟨s,Finset.mem_univ s,h⟩
  rw [hu,unitMass] at bad
  exact lt_irrefl _ bad

def sd (K : Frame X) : Frame X where
  V := K.Tile
  w := K.weights
  cont s := continuous_const.mul (gap_cont s)
  inj := by
    intro x y e
    apply K.inj
    funext v
    rw [← recover x v,← recover y v,e]
  nn x s := mul_nonneg (size_pos _).le (gap_nn _ _)
  total := K.unitMass
  used := by
    intro s
    obtain ⟨x,hx⟩ := s.property
    obtain ⟨y,hy⟩ := build (K := K) (x := x) (fun t => if t = s then 1 else 0)
      (by intro t; split <;> norm_num) (by simp)
      (by
        intro t ht
        by_cases h : t = s
        · rw [h,hx]
        · simp [h] at ht)
      (by
        intro t u ht hu
        have h : t = s := by by_contra he; simp [he] at ht
        have e : u = s := by by_contra he; simp [he] at hu
        rw [h,e]; exact .inl (Finset.Subset.refl _))
    exact ⟨y,by simp [hy]⟩
  fill x b hb hu sub := build (K := K) (x := x) b hb hu
    (fun s hs => included ((positive _ _).mp (sub s hs)))
    (fun s t hs ht => nested ((positive _ _).mp (sub s hs)) ((positive _ _).mp (sub t ht)))

lemma in_sd (s : K.Tile) (x : X) : s ∈ K.sd.active x ↔ 0 < gap s x :=
  (K.sd.mem_active x s).trans (positive s x)

lemma oldFace {x : X} {s : K.Tile} (h : s ∈ K.sd.active x) : s.val ⊆ K.active x :=
  included ((in_sd s x).mp h)

lemma flag {x : X} {s t : K.Tile} (hs : s ∈ K.sd.active x) (ht : t ∈ K.sd.active x) :
    s.val ⊆ t.val ∨ t.val ⊆ s.val :=
  nested ((in_sd _ _).mp hs) ((in_sd _ _).mp ht)

lemma realizeFlag (x : X) (t : Finset K.Tile) (hn : t.Nonempty)
    (sub : ∀ s ∈ t, s.val ⊆ K.active x)
    (chain : ∀ s ∈ t, ∀ u ∈ t, s.val ⊆ u.val ∨ u.val ⊆ s.val) :
    ∃ y, K.sd.active y = t := by
  have hp : 0 < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  let b : K.Tile → ℝ := fun s => if s ∈ t then (t.card : ℝ)⁻¹ else 0
  have positiveWeight (s) : 0 < b s ↔ s ∈ t := by
    by_cases inChain : s ∈ t
    · simp only [b,if_pos inChain]
      exact iff_of_true (inv_pos.mpr hp) inChain
    · simp [b,inChain]
  obtain ⟨y,weightsAtPoint⟩ := build (x := x) b (by intro s; unfold b; split <;> positivity)
    (by unfold b; rw [mass,mul_inv_cancel₀ hp.ne'])
    (fun s hs => sub s ((positiveWeight s).mp hs))
    (fun s u hs hu => chain s ((positiveWeight s).mp hs) u ((positiveWeight u).mp hu))
  refine ⟨y,Finset.ext fun s => ?_⟩
  rw [mem_active]
  change 0 < K.weights y s ↔ s ∈ t
  rw [weightsAtPoint]
  exact positiveWeight s

def select (K : Frame X) (s : K.Tile) := (tile_live s).choose

lemma selects (s : K.Tile) : K.select s ∈ s.val := (tile_live s).choose_spec

lemma projection (K : Frame X) : Approximates K.sd.support K.support id K.select :=
  p184_l22 continuous_id (by
    rintro s _ ⟨x,hx,rfl⟩
    exact oldFace (K := K) (s := s) (x := x) hx (selects s))

end Frame
end
end Kinsey.TopologyOfSurfaces.Chapter08
