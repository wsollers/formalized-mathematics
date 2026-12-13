import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.FixedPoints.Defs
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
§13.9, PDF 881. The solid-ball correction to the aside on Brouwer's theorem.
We use a cubical version of Sperner's argument. Work modulo two, so that no
orientations are needed. A cell is specified by a set of free axes and its
lower vertex. The cochain for a list of labels is built by repeatedly
multiplying by a label at the lower vertex and taking the coboundary.
-/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

namespace Brouwer

open Finset

private abbrev Grid (ι : Type*) := ι → ℕ
private abbrev Cochain (ι : Type*) := Finset ι → Grid ι → ZMod 2

variable {ι : Type*} [DecidableEq ι]

private def move (x : Grid ι) (i : ι) (m : ℕ) : Grid ι :=
  fun j => x j + if j = i then m else 0

private lemma move_comm (x : Grid ι) (i j : ι) (m n : ℕ) :
    move (move x i m) j n = move (move x j n) i m := by
  funext k
  exact add_right_comm (x k) (if k = i then m else 0) (if k = j then n else 0)

private lemma move_add (x : Grid ι) (i : ι) (m n : ℕ) :
    move (move x i m) i n = move x i (m + n) := by
  funext k
  by_cases hk : k = i <;> simp [move, hk, add_assoc]

private lemma move_zero (x : Grid ι) (i : ι) : move x i 0 = x := by
  funext k
  simp [move]

private def cob (c : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (c (s.erase i) (move x i 1) - c (s.erase i) x)

private lemma pairs_cancel (s : Finset ι) (b : ι → ι → ZMod 2)
    (hs : ∀ i j, b i j = b j i) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, b i j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h (i : ι) (hi : i ∈ s) :
        ∑ j ∈ (insert a s).erase i, b i j = b a i + ∑ j ∈ s.erase i, b i j := by
      have hai : a ≠ i := fun he => ha (he.symm ▸ hi)
      have ha' : a ∉ s.erase i := fun h => ha (mem_erase.mp h).2
      rw [erase_insert_of_ne hai, sum_insert ha', hs i a]
    rw [sum_insert ha, erase_insert ha, sum_congr rfl h, sum_add_distrib, ih, add_zero]
    exact add_eq_zero_iff_eq_neg.mpr (ZMod.neg_eq_self_mod_two _).symm

/-- A codimension-two face occurs twice, once for each order of deleting its axes. -/
private lemma cob_cob (c : Cochain ι) (s : Finset ι) (x : Grid ι) :
    cob (cob c) s x = 0 := by
  let b := fun i j : ι =>
    (c ((s.erase i).erase j) (move (move x i 1) j 1) - c ((s.erase i).erase j) (move x i 1)) -
    (c ((s.erase i).erase j) (move x j 1) - c ((s.erase i).erase j) x)
  have hs (i j : ι) : b i j = b j i := by
    dsimp only [b]
    rw [erase_right_comm (a := i) (b := j), move_comm x i j]
    ring
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s.erase i, b i j := by
      unfold cob
      apply sum_congr rfl
      intro i _
      simp only [cob, b, sum_sub_distrib]
    _ = 0 := pairs_cancel s b hs

private def weight (σ : ι → Grid ι → ZMod 2) : List ι → Cochain ι
  | [] => fun _ _ => 1
  | i :: l => cob (fun s x => σ i x * weight σ l s x)

private lemma closed_weight (σ : ι → Grid ι → ZMod 2) (l : List ι) (s : Finset ι)
    (x : Grid ι) : cob (weight σ l) s x = 0 := by
  cases l with
  | nil => simp [cob, weight]
  | cons i l => rw [weight, cob_cob]

private def Corner (s : Finset ι) (x y : Grid ι) : Prop :=
  ∀ j, y j = x j ∨ (j ∈ s ∧ y j = x j + 1)

private lemma lower_corner {s : Finset ι} {x y : Grid ι} {j : ι}
    (h : Corner (s.erase j) x y) : Corner s x y := by
  intro k
  rcases h k with he | ⟨hk, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨(mem_erase.mp hk).2, he⟩

private lemma upper_corner {s : Finset ι} {x y : Grid ι} {j : ι} (hj : j ∈ s)
    (h : Corner (s.erase j) (move x j 1) y) : Corner s x y := by
  intro k
  by_cases hk : k = j
  · subst k
    exact Or.inr ⟨hj, by simpa [move] using h j⟩
  · rcases h k with he | ⟨hm, he⟩
    · exact Or.inl (by simpa [move, hk] using he)
    · exact Or.inr ⟨(mem_erase.mp hm).2, by simpa [move, hk] using he⟩

/-- If one of the listed labels is constant on the cell then its weight vanishes.
For the first label, factor the constant out and use closedness of the tail. -/
private lemma flat_zero (σ : ι → Grid ι → ZMod 2) (l : List ι) (i : ι) (v : ZMod 2)
    (s : Finset ι) (x : Grid ι) (hi : i ∈ l) (h : ∀ y, Corner s x y → σ i y = v) :
    weight σ l s x = 0 := by
  revert s x hi h
  induction l with
  | nil => simp
  | cons a l ih =>
    intro s x hi h
    rw [weight]
    rcases List.mem_cons.mp hi with he | hi
    · subst a
      calc
        _ = v * cob (weight σ l) s x := by
          unfold cob
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          dsimp only
          rw [h (move x j 1) (upper_corner hj (fun _ => Or.inl rfl)),
            h x (fun _ => Or.inl rfl), mul_sub]
        _ = 0 := by rw [closed_weight, mul_zero]
    · unfold cob
      apply sum_eq_zero
      intro j hj
      dsimp only
      rw [ih (s.erase j) (move x j 1) hi (fun y hy => h y (upper_corner hj hy)),
        ih (s.erase j) x hi (fun y hy => h y (lower_corner hy))]
      simp only [mul_zero, sub_self]

/- Sum over translations in each listed direction. Commuting these sums lets
us telescope any particular direction first, i.e. discrete Stokes. -/
private def total (N : ℕ) : List ι → (Grid ι → ZMod 2) → Grid ι → ZMod 2
  | [], f, x => f x
  | i :: t, f, x => ∑ k ∈ range N, total N t f (move x i k)

private lemma total_perm (N : ℕ) {l t : List ι} (h : l.Perm t) (f : Grid ι → ZMod 2)
    (x : Grid ι) : total N l f x = total N t f x := by
  induction h generalizing x with
  | nil => rfl
  | cons a h ih => simp only [total, ih]
  | swap a b l =>
    simp only [total]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [move_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

private lemma total_sum (N : ℕ) (l : List ι) (s : Finset ι) (f : ι → Grid ι → ZMod 2)
    (x : Grid ι) :
    total N l (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, total N l (f i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [total, ih]
    rw [sum_comm]

private lemma total_diff (N : ℕ) (l : List ι) (f : Grid ι → ZMod 2) (i : ι) (x : Grid ι) :
    total N l (fun y => f (move y i 1) - f y) x =
      total N l f (move x i 1) - total N l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [total, ih, sum_sub_distrib]
    apply congrArg (fun z => z - ∑ k ∈ range N, total N l f (move x j k))
    apply sum_congr rfl
    intro k _
    rw [move_comm]

private lemma stokes (N : ℕ) (s : Finset ι) (c : Cochain ι) (x : Grid ι) :
    total N s.toList (cob c s) x =
      ∑ i ∈ s, (total N (s.erase i).toList (c (s.erase i)) (move x i N) -
        total N (s.erase i).toList (c (s.erase i)) x) := by
  unfold cob
  rw [total_sum N s.toList s (fun i y => c (s.erase i) (move y i 1) - c (s.erase i) y)]
  apply sum_congr rfl
  intro i hi
  have hp : s.toList.Perm (i :: (s.erase i).toList) := by
    simpa only [insert_erase hi] using toList_insert (notMem_erase i s)
  rw [total_perm N hp, total]
  let u := fun k => total N (s.erase i).toList (c (s.erase i)) (move x i k)
  calc
    _ = ∑ k ∈ range N, (u (k + 1) - u k) := by
      apply sum_congr rfl
      intro k _
      rw [total_diff N _ (c (s.erase i)) i, move_add]
    _ = _ := by simpa only [u, move_zero] using sum_range_sub u N

private lemma total_face (N : ℕ) (l : List ι) (f g : Grid ι → ZMod 2) (i : ι) (v : ℕ)
    (hi : i ∉ l) (h : ∀ y : Grid ι, y i = v → f y = g y) (x : Grid ι) (hx : x i = v) :
    total N l f x = total N l g x := by
  revert hi x hx
  induction l with
  | nil => exact fun _ x hx => h x hx
  | cons j l ih =>
    intro hi x hx
    have hne : i ≠ j := fun e => hi (List.mem_cons.mpr (Or.inl e))
    simp only [total]
    apply sum_congr rfl
    intro k _
    exact ih (fun hm => hi (List.mem_cons.mpr (Or.inr hm))) (move x j k)
      (by simp [move, hne, hx])

private lemma total_zero (N : ℕ) (l : List ι) (x : Grid ι) :
    total N l (fun _ => 0) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [total, ih]

private lemma total_witness (N : ℕ) (l : List ι) (f : Grid ι → ZMod 2) (x : Grid ι)
    (hd : l.Nodup) (hx : ∀ i, x i ≤ N) (hl : ∀ i ∈ l, x i = 0)
    (h : total N l f x ≠ 0) : ∃ y : Grid ι, (∀ i, y i ≤ N) ∧ f y ≠ 0 := by
  revert x hd hx hl h
  induction l with
  | nil => exact fun x _ hx _ h => ⟨x, hx, h⟩
  | cons i l ih =>
    intro x hd hx hl h
    rw [total] at h
    obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hi, hd'⟩ := List.nodup_cons.mp hd
    refine ih (move x i k) hd' ?_ ?_ hne
    · intro j
      by_cases hj : j = i
      · subst j
        simpa [move, hl i (by simp)] using (mem_range.mp hk).le
      · simpa [move, hj] using hx j
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [move, hji, hl j (List.mem_cons.mpr (Or.inr hj))]

/-- The total weight is one. On inserting axis `a`, only the upper `a`-face
survives Stokes: the lower one has factor zero, and on every other boundary
face a label of the old list is constant. -/
private lemma degree (N : ℕ) (σ : ι → Grid ι → ZMod 2)
    (h₀ : ∀ i (x : Grid ι), x i = 0 → σ i x = 0) (h₁ : ∀ i (x : Grid ι), x i = N → σ i x = 1)
    (s : Finset ι) :
    ∃ l : List ι, (∀ i, i ∈ l ↔ i ∈ s) ∧
      ∀ x : Grid ι, (∀ i ∈ s, x i = 0) → total N s.toList (weight σ l s) x = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [total, weight]⟩
  | @insert a s ha ih =>
    obtain ⟨l, hl, ht⟩ := ih
    refine ⟨a :: l, by simp [hl], ?_⟩
    intro x hx
    have hxa := hx a (mem_insert_self a s)
    have hna : a ∉ s.toList := by simpa using ha
    let c : Cochain ι := fun t y => σ a y * weight σ l t y
    have hz (i : ι) (hi : i ∈ s) (z : Grid ι) (hzi : z i = N ∨ z i = 0) :
        total N ((insert a s).erase i).toList (c ((insert a s).erase i)) z = 0 := by
      let t := (insert a s).erase i
      have hit : i ∉ t := notMem_erase _ _
      have hflat (y : Grid ι) (hy : y i = z i) : c t y = 0 := by
        have he (w : Grid ι) (hw : Corner t y w) : σ i w = σ i z := by
          have hwi : w i = z i := (Or.resolve_right (hw i) (fun h => hit h.1)).trans hy
          rcases hzi with hzi | hzi
          · exact (h₁ i w (hwi.trans hzi)).trans (h₁ i z hzi).symm
          · exact (h₀ i w (hwi.trans hzi)).trans (h₀ i z hzi).symm
        dsimp only [c]
        rw [flat_zero σ l i (σ i z) t y ((hl i).mpr hi) he, mul_zero]
      exact (total_face N t.toList (c t) (fun _ => 0) i (z i)
        (by simpa using hit) hflat z rfl).trans (total_zero N t.toList z)
    change total N (insert a s).toList (cob c (insert a s)) x = 1
    rw [stokes, sum_eq_single_of_mem a (mem_insert_self a s)]
    · rw [erase_insert ha]
      have htop : total N s.toList (c s) (move x a N) = 1 := by
        refine (total_face N s.toList (c s) (weight σ l s) a N hna ?_
          (move x a N) (by simp [move, hxa])).trans (ht _ ?_)
        · intro y hy
          simp only [c, h₁ a y hy, one_mul]
        · intro i hi
          have hia : i ≠ a := fun e => ha (e ▸ hi)
          simp [move, hia, hx i (mem_insert_of_mem hi)]
      have hbot : total N s.toList (c s) x = 0 := by
        refine (total_face N s.toList (c s) (fun _ => 0) a 0 hna ?_ x hxa).trans
          (total_zero N s.toList x)
        intro y hy
        simp only [c, h₀ a y hy, zero_mul]
      rw [htop, hbot, sub_zero]
    · intro i hi hia
      have his := (mem_insert.mp hi).resolve_left hia
      have hxi := hx i hi
      rw [hz i his (move x i N) (Or.inl (by simp [move, hxi])),
        hz i his x (Or.inr hxi), sub_zero]

private lemma cubical [Fintype ι] (N : ℕ) (σ : ι → Grid ι → ZMod 2)
    (h₀ : ∀ i (x : Grid ι), x i = 0 → σ i x = 0) (h₁ : ∀ i (x : Grid ι), x i = N → σ i x = 1) :
    ∃ x : Grid ι, (∀ i, x i ≤ N) ∧ ∀ i, ∃ y : Grid ι,
      (∀ j, y j = x j ∨ y j = x j + 1) ∧ σ i y ≠ σ i x := by
  obtain ⟨l, hl, ht⟩ := degree N σ h₀ h₁ univ
  have h := ht (fun _ => 0) (fun _ _ => rfl)
  obtain ⟨x, hx, hw⟩ := total_witness N (univ : Finset ι).toList (weight σ l univ) (fun _ => 0)
    (nodup_toList _) (fun _ => Nat.zero_le _) (fun _ _ => rfl) (h.trans_ne one_ne_zero)
  refine ⟨x, hx, fun i => ?_⟩
  by_contra hn
  apply hw
  refine flat_zero σ l i (σ i x) univ x ((hl i).mpr (mem_univ i)) ?_
  intro y hy
  by_contra hne
  exact hn ⟨y, fun j => (hy j).imp_right And.right, hne⟩

open Set Metric

/-- A bounded continuous map on coordinate space has a fixed point.
Otherwise the strict positive and negative coordinate displacements form an
open cover. A sufficiently fine cell lies in one member of this cover,
contradicting the change of every sign on the cell furnished by parity. -/
private lemma bounded_fixed {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (hg : Continuous g)
    (R : ℝ) (hR : 0 < R) (hb : ∀ x i, |g x i| < R) : ∃ x, g x = x := by
  by_contra hn
  let U : Fin n ⊕ Fin n → Set (Fin n → ℝ) :=
    Sum.elim (fun i => {x | g x i < x i}) (fun i => {x | x i < g x i})
  have hcoord (i : Fin n) : Continuous (fun x : Fin n → ℝ => x i) := continuous_apply i
  have ho (a) : IsOpen (U a) := by
    cases a with
    | inl i => exact isOpen_lt ((hcoord i).comp hg) (hcoord i)
    | inr i => exact isOpen_lt (hcoord i) ((hcoord i).comp hg)
  have hc : closedBall (0 : Fin n → ℝ) R ⊆ ⋃ a, U a := by
    intro x _
    by_contra h
    apply hn
    refine ⟨x, funext fun i => le_antisymm ?_ ?_⟩
    · exact le_of_not_gt (fun he => h (Set.mem_iUnion.mpr ⟨Sum.inr i, he⟩))
    · exact le_of_not_gt (fun he => h (Set.mem_iUnion.mpr ⟨Sum.inl i, he⟩))
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric
    (isCompact_closedBall (0 : Fin n → ℝ) R) ho hc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
  have hN' : 0 < (N : ℝ) := lt_trans (div_pos (mul_pos zero_lt_two hR) hδ) hN
  let w := 2 * R / (N : ℝ)
  have hw : 0 < w := div_pos (mul_pos zero_lt_two hR) hN'
  have hwδ : w < δ := by
    apply (div_lt_iff₀ hN').mpr
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hN
  have hwN : (N : ℝ) * w = 2 * R := mul_div_cancel₀ _ hN'.ne'
  let P : Grid (Fin n) → Fin n → ℝ := fun x i => (x i : ℝ) * w - R
  let σ : Fin n → Grid (Fin n) → ZMod 2 := fun i x => if g (P x) i < P x i then 1 else 0
  have h₀ (i : Fin n) (x : Grid (Fin n)) (hi : x i = 0) : σ i x = 0 := by
    have he : P x i = -R := by simp [P, hi]
    exact if_neg (not_lt.mpr (he.trans_le (abs_lt.mp (hb (P x) i)).1.le))
  have h₁ (i : Fin n) (x : Grid (Fin n)) (hi : x i = N) : σ i x = 1 := by
    have he : P x i = R := by
      dsimp only [P]
      rw [hi, hwN]
      ring
    exact if_pos ((abs_lt.mp (hb (P x) i)).2.trans_eq he.symm)
  obtain ⟨x, hx, hflip⟩ := cubical N σ h₀ h₁
  have hxR : P x ∈ closedBall (0 : Fin n → ℝ) R := by
    apply mem_closedBall.mpr
    apply (dist_pi_le_iff hR.le).mpr
    intro j
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hx j) : (x j : ℝ) ≤ N) hw.le
    have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) (x j)) hw.le
    dsimp only [P]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hclose (y : Grid (Fin n)) (hy : ∀ j, y j = x j ∨ y j = x j + 1) :
      P y ∈ ball (P x) δ := by
    apply mem_ball.mpr
    apply (dist_pi_lt_iff hδ).mpr
    intro j
    rw [Real.dist_eq]
    dsimp only [P]
    rcases hy j with he | he
    · simpa [he] using hδ
    · rw [he, Nat.cast_add, Nat.cast_one]
      rw [show ((x j : ℝ) + 1) * w - R - ((x j : ℝ) * w - R) = w by ring]
      rwa [abs_of_pos hw]
  obtain ⟨a, ha⟩ := hcover (P x) hxR
  have hcenter := ha (mem_ball_self hδ)
  cases a with
  | inl i =>
    obtain ⟨y, hy, hne⟩ := hflip i
    have hy' : g (P y) i < P y i := ha (hclose y hy)
    have hx' : g (P x) i < P x i := hcenter
    exact hne (by simp only [σ, if_pos hy', if_pos hx'])
  | inr i =>
    obtain ⟨y, hy, hne⟩ := hflip i
    have hy' : P y i < g (P y) i := ha (hclose y hy)
    have hx' : P x i < g (P x) i := hcenter
    exact hne (by simp only [σ, if_neg hy'.not_gt, if_neg hx'.not_gt])

end Brouwer

open Function Metric

/-- PDF 881, lines 4–8, corrected: the *solid* closed Euclidean ball,
not the boundary sphere, has the fixed-point property. The radius may
vanish, and the dimension is arbitrary, including zero. -/
theorem p881_l06_corrected {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r)
    (f : closedBall c r → closedBall c r) (hf : Continuous f) : ∃ x, IsFixedPt f x := by
  rcases hr.eq_or_lt with he | hr
  · subst r
    let x : closedBall c 0 := ⟨c, mem_closedBall_self le_rfl⟩
    refine ⟨x, Subtype.ext ?_⟩
    change (f x).val = c
    simpa using (f x).property
  let E := EuclideanSpace ℝ (Fin n)
  let p : E → E := fun y => (r / max r ‖y - c‖) • (y - c) + c
  have hd (y : E) : 0 < max r ‖y - c‖ := hr.trans_le (le_max_left _ _)
  have hp : Continuous p := by
    have hsub : Continuous (fun y : E => y - c) := continuous_id.sub continuous_const
    have hscale : Continuous (fun y : E => r / max r ‖y - c‖) :=
      continuous_const.div (continuous_const.max hsub.norm) (fun y => (hd y).ne')
    exact (hscale.smul hsub).add continuous_const
  have hp_mem (y : E) : p y ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    dsimp only [p]
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (div_pos hr (hd y)).le,
      div_mul_eq_mul_div₀, div_le_iff₀ (hd y)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hp_id (y : E) (hy : y ∈ closedBall c r) : p y = y := by
    rw [mem_closedBall, dist_eq_norm] at hy
    dsimp only [p]
    rw [max_eq_left hy, div_self hr.ne', one_smul, sub_add_cancel]
  let T : (Fin n → ℝ) → E := WithLp.toLp 2
  let q : (Fin n → ℝ) → closedBall c r := fun x => ⟨p (T x), hp_mem _⟩
  have hT : Continuous T := PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)
  have hq : Continuous q := (hp.comp hT).subtype_mk (fun x => hp_mem (T x))
  let g : (Fin n → ℝ) → Fin n → ℝ := fun x => WithLp.ofLp (f (q x)).val
  have hg : Continuous g := (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_subtype_val.comp (hf.comp hq))
  have hb (x : Fin n → ℝ) (i : Fin n) : |g x i| < r + ‖c‖ + 1 := by
    let y := (f (q x)).val
    have hy : ‖y - c‖ ≤ r := by
      rw [← dist_eq_norm]
      exact mem_closedBall.mp (f (q x)).property
    calc
      |g x i| = ‖y i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y‖ := PiLp.norm_apply_le y i
      _ ≤ ‖y - c‖ + ‖c‖ := norm_le_norm_sub_add _ _
      _ < r + ‖c‖ + 1 := by linarith
  obtain ⟨x, hx⟩ := Brouwer.bounded_fixed g hg (r + ‖c‖ + 1)
    (by linarith [norm_nonneg c]) hb
  have he : (f (q x)).val = T x := congrArg T hx
  have hxmem : T x ∈ closedBall c r := he ▸ (f (q x)).property
  exact ⟨q x, Subtype.ext (he.trans (hp_id (T x) hxmem).symm)⟩

abbrev BrouwerFixedPointForSolidEuclideanBalls := @p881_l06_corrected

end Bruckner.ElementaryRealAnalysis.Chapter13
