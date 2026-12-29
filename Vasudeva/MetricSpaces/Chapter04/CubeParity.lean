import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Vasudeva.MetricSpaces.Chapter04.CubeParity

variable {ι : Type} [DecidableEq ι]

private def move (i : ι) (k : ℕ) (x : ι → ℕ) (j : ι) : ℕ :=
  x j + if j = i then k else 0

private lemma move_zero (i : ι) (x : ι → ℕ) : move i 0 x = x := by
  funext j
  simp [move]

private lemma move_succ (i : ι) (k : ℕ) (x : ι → ℕ) :
    move i 1 (move i k x) = move i (k + 1) x := by
  funext j
  by_cases h : j = i <;> simp [move, h, Nat.add_assoc]

private lemma move_comm (i j : ι) (k m : ℕ) (x : ι → ℕ) :
    move i k (move j m x) = move j m (move i k x) := by
  funext a
  exact Nat.add_right_comm _ _ _

-- Each codimension-two face occurs twice, once for each order of its two normals.
private lemma pairs_cancel (s : Finset ι) (f : ι → ι → ZMod 2)
    (symmetric : ∀ i j, f i j = f j i) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, f i j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have splitSum : (∑ i ∈ s, ∑ j ∈ (insert a s : Finset ι).erase i, f i j) =
        ∑ i ∈ s, (f a i + ∑ j ∈ s.erase i, f i j) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have different : a ≠ i := fun e => ha (e.symm ▸ hi)
      rw [Finset.erase_insert_of_ne different,
        Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h)), symmetric i a]
    rw [splitSum, Finset.sum_add_distrib, ih, add_zero, CharTwo.add_self_eq_zero]

private def boundary (F : (ι → ℕ) → Finset ι → ZMod 2) (x : ι → ℕ) (s : Finset ι) :=
  ∑ i ∈ s, (F (move i 1 x) (s.erase i) - F x (s.erase i))

private lemma boundary_twice (F : (ι → ℕ) → Finset ι → ZMod 2) (x : ι → ℕ)
    (s : Finset ι) : boundary (boundary F) x s = 0 := by
  unfold boundary
  simp_rw [← Finset.sum_sub_distrib]
  apply pairs_cancel
  intro i j
  rw [Finset.erase_right_comm (a := i) (b := j), move_comm j i, sub_sub_sub_comm]

-- Prepend a coordinate by weighting each face by its label, then taking differences.
private def weight (g : ι → (ι → ℕ) → ZMod 2) :
    List ι → (ι → ℕ) → Finset ι → ZMod 2
  | [] => fun _ _ => 1
  | i :: l => boundary (fun x s => g i x * weight g l x s)

private lemma closed_weight (g : ι → (ι → ℕ) → ZMod 2) (l : List ι) (x : ι → ℕ)
    (s : Finset ι) : boundary (weight g l) x s = 0 := by
  cases l with
  | nil => simp [boundary, weight]
  | cons i l => rw [weight, boundary_twice]

private def Corner (x : ι → ℕ) (s : Finset ι) (y : ι → ℕ) : Prop :=
  ∀ i, x i ≤ y i ∧ y i ≤ x i + 1 ∧ (i ∉ s → y i = x i)

private lemma face_corner {x y : ι → ℕ} {s : Finset ι} {i : ι} (hi : i ∈ s)
    {k : ℕ} (hk : k ≤ 1) (h : Corner (move i k x) (s.erase i) y) : Corner x s y := by
  intro j
  by_cases same : j = i
  · subst j
    have e := (h i).2.2 (Finset.notMem_erase _ _)
    rw [e]
    simp [move, hi, hk]
  · have bounds := h j
    simpa [move, same] using bounds

private lemma zero_of_constant (g : ι → (ι → ℕ) → ZMod 2) (l : List ι) (i : ι)
    (hi : i ∈ l) (x : ι → ℕ) (s : Finset ι) (c : ZMod 2)
    (constant : ∀ y, Corner x s y → g i y = c) : weight g l x s = 0 := by
  induction l generalizing x s with
  | nil => simp at hi
  | cons a l ih =>
    have upper (j) (hj : j ∈ s) {y} (hy : Corner (move j 1 x) (s.erase j) y) :
        Corner x s y := face_corner hj (k := 1) le_rfl hy
    have lower (j) (hj : j ∈ s) (y) (hy : Corner x (s.erase j) y) : Corner x s y :=
      face_corner hj (k := 0) (Nat.zero_le _) (by rwa [move_zero])
    rw [weight]
    rcases List.mem_cons.mp hi with rfl | tail
    · calc
        _ = c * boundary (weight g l) x s := by
          unfold boundary
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only
          rw [constant (move j 1 x) (upper j hj (by intro b; simp)),
            constant x (by intro b; simp), mul_sub]
        _ = 0 := by rw [closed_weight, mul_zero]
    · unfold boundary
      apply Finset.sum_eq_zero
      intro j hj
      dsimp only
      rw [ih tail (move j 1 x) (s.erase j) (fun y h => constant y (upper j hj h)),
        ih tail x (s.erase j) (fun y h => constant y (lower j hj y h)), mul_zero, mul_zero,
        sub_self]

private def grid (N : ℕ) : List ι → (ι → ℕ) → ((ι → ℕ) → ZMod 2) → ZMod 2
  | [], x, F => F x
  | i :: l, x, F => ∑ k ∈ Finset.range N, grid N l (move i k x) F

variable (N : ℕ)

private lemma grid_sum (l : List ι) (x : ι → ℕ) (s : Finset ι)
    (F : ι → (ι → ℕ) → ZMod 2) :
    grid N l x (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, grid N l x (F i) := by
  induction l generalizing x with
  | nil => simp [grid]
  | cons i l ih =>
    simp only [grid, ih]
    exact Finset.sum_comm

private lemma grid_sub (l : List ι) (x : ι → ℕ) (F G : (ι → ℕ) → ZMod 2) :
    grid N l x (fun y => F y - G y) = grid N l x F - grid N l x G := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [grid, ih, Finset.sum_sub_distrib]

private lemma grid_move (l : List ι) (x : ι → ℕ) (F : (ι → ℕ) → ZMod 2) (i : ι) :
    grid N l x (fun y => F (move i 1 y)) = grid N l (move i 1 x) F := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [grid, grid]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih, move_comm i j]

private lemma telescope (i : ι) (l : List ι) (x : ι → ℕ) (F : (ι → ℕ) → ZMod 2) :
    grid N (i :: l) x (fun y => F (move i 1 y) - F y) =
      grid N l (move i N x) F - grid N l x F := by
  rw [grid]
  simp_rw [grid_sub, grid_move, move_succ]
  simpa only [move_zero] using Finset.sum_range_sub (fun k => grid N l (move i k x) F) N

private lemma on_face (l : List ι) (x : ι → ℕ) (F G : (ι → ℕ) → ZMod 2)
    (i : ι) (hi : i ∉ l) (same : ∀ y : ι → ℕ, y i = x i → F y = G y) :
    grid N l x F = grid N l x G := by
  induction l generalizing x with
  | nil => exact same x rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [grid, grid]
    refine Finset.sum_congr rfl fun k _ => ih _ hi.2 fun y hy => same y ?_
    simpa [move, hi.1] using hy

private lemma grid_zero (l : List ι) (x : ι → ℕ) : grid N l x (fun _ => 0) = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp [grid, ih]

private lemma no_flux (l : List ι) (distinct : l.Nodup) (x : ι → ℕ)
    (F : (ι → ℕ) → ZMod 2) (i : ι) (hi : i ∈ l) (start : x i = 0)
    (vanish : ∀ y : ι → ℕ, y i = 0 ∨ y i = N → F y = 0) :
    grid N l x (fun y => F (move i 1 y) - F y) = 0 := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp hi with same | tail
    · subst i
      rw [telescope, on_face N l (move j N x) F (fun _ => 0) j fresh
        (fun y hy => vanish y (.inr (by simpa [move, start] using hy))),
        on_face N l x F (fun _ => 0) _ fresh (fun y hy => vanish y (.inl (hy.trans start))),
        grid_zero, grid_zero, sub_self]
    · have different : i ≠ j := fun e => fresh (e ▸ tail)
      rw [grid]
      exact Finset.sum_eq_zero fun k _ => ih rest _ tail (by simp [move, different, start])

-- Opposite internal faces telescope. All outer faces except the top face
-- in the first direction have either zero label or a constant remaining label.
private lemma total (g : ι → (ι → ℕ) → ZMod 2)
    (lo : ∀ i (x : ι → ℕ), x i = 0 → g i x = 0) (hi : ∀ i (x : ι → ℕ), x i = N → g i x = 1)
    (l : List ι) (distinct : l.Nodup) (x : ι → ℕ) (start : ∀ i ∈ l, x i = 0) :
    grid N l x (fun y => weight g l y l.toFinset) = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have base := start i (by simp)
    have absent : i ∉ l.toFinset := by simpa using fresh
    let s := insert i l.toFinset
    let F (j : ι) (y : ι → ℕ) := g i y * weight g l y (s.erase j)
    rw [List.toFinset_cons, weight]
    change grid N (i :: l) x (fun y => ∑ j ∈ s, (F j (move j 1 y) - F j y)) = 1
    rw [grid_sum N _ _ s (fun j y => F j (move j 1 y) - F j y), Finset.sum_eq_single i]
    · rw [telescope N i l x (F i)]
      have low : grid N l x (F i) = 0 := by
        rw [on_face N l x (F i) (fun _ => 0) i fresh (fun y hy => by
          simp only [F, lo i y (hy.trans base), zero_mul]), grid_zero]
      rw [low, sub_zero]
      refine (on_face N l (move i N x) (F i) (fun y => weight g l y l.toFinset)
        i fresh ?_).trans (ih rest _ ?_)
      · intro y hy
        have endPoint : y i = N := by simpa [move, base] using hy
        simp only [F, s, hi i y endPoint, one_mul, Finset.erase_insert absent]
      · intro j hj
        have different : j ≠ i := fun e => fresh (e ▸ hj)
        simpa [move, different] using start j (List.mem_cons_of_mem _ hj)
    · intro j hj different
      have tail : j ∈ l := List.mem_toFinset.mp ((Finset.mem_insert.mp hj).resolve_left different)
      refine no_flux N _ distinct x (F j) j (List.mem_cons_of_mem _ tail)
        (start j (List.mem_cons_of_mem _ tail)) ?_
      intro y endPoint
      have fixed (z) (hz : Corner y (s.erase j) z) := (hz j).2.2 (Finset.notMem_erase _ _)
      unfold F
      rcases endPoint with left | right
      · rw [zero_of_constant g l j tail y (s.erase j) 0
          (fun z hz => lo j z ((fixed z hz).trans left)), mul_zero]
      · rw [zero_of_constant g l j tail y (s.erase j) 1
          (fun z hz => hi j z ((fixed z hz).trans right)), mul_zero]
    · simp [s]

private lemma grid_vanish (l : List ι) (distinct : l.Nodup) (x : ι → ℕ)
    (start : ∀ i ∈ l, x i = 0) (outside : ∀ i ∉ l, x i < N)
    (F : (ι → ℕ) → ZMod 2) (vanish : ∀ y : ι → ℕ, (∀ i, y i < N) → F y = 0) :
    grid N l x F = 0 := by
  induction l generalizing x with
  | nil => exact vanish x fun i => outside i (by simp)
  | cons i l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rw [grid]
    refine Finset.sum_eq_zero fun k hk => ih rest _ ?_ ?_
    · intro j hj
      have different : j ≠ i := fun e => fresh (e ▸ hj)
      simpa [move, different] using start j (List.mem_cons_of_mem _ hj)
    · intro j hj
      by_cases same : j = i
      · subst j
        simpa [move, start i (by simp)] using Finset.mem_range.mp hk
      · simpa [move, same] using outside j (by simp [same, hj])

theorem mixed_cell [Fintype ι] (g : ι → (ι → ℕ) → ZMod 2)
    (lo : ∀ i (x : ι → ℕ), x i = 0 → g i x = 0) (hi : ∀ i (x : ι → ℕ), x i = N → g i x = 1) :
    ∃ x : ι → ℕ, (∀ i, x i < N) ∧ ∀ i (c : ZMod 2),
      ¬ ∀ y : ι → ℕ, (∀ j, x j ≤ y j ∧ y j ≤ x j + 1) → g i y = c := by
  let l := (Finset.univ : Finset ι).toList
  have all (i : ι) : i ∈ l := by simp [l]
  have distinct : l.Nodup := Finset.nodup_toList _
  have one := total N g lo hi l distinct 0 (fun _ _ => rfl)
  by_contra missing
  apply (one_ne_zero : (1 : ZMod 2) ≠ 0)
  rw [← one]
  refine grid_vanish N l distinct 0 (fun _ _ => rfl) (fun i h => (h (all i)).elim) _ ?_
  intro x bounds
  by_contra nonzero
  exact missing ⟨x, bounds, fun i c constant => nonzero
    (zero_of_constant g l i (all i) x l.toFinset c fun y hy =>
      constant y fun j => ⟨(hy j).1, (hy j).2.1⟩)⟩

end Vasudeva.MetricSpaces.Chapter04.CubeParity
