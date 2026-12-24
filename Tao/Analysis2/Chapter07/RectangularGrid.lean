import Tao.Analysis2.Chapter07.OpenBoxes
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exercises 7.2.4–5, PDF 168. Closed grid cells cover the
rectangle. Their open interiors form a disjoint packing.
The two properties are used in opposite directions. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function

variable {n : ℕ} {r : ℝ}

abbrev GridIndex (w : Fin n → ℕ) := ∀ i, Fin (w i)

def grid (w : Fin n → ℕ) (hr : 0 < r) : BoxData n :=
  ⟨0,fun i => w i * r,fun _ => mul_nonneg (Nat.cast_nonneg _) hr.le⟩

def cube (n : ℕ) (hr : 0 < r) : BoxData n := ⟨0,fun _ => r,fun _ => hr.le⟩

def corner {w : Fin n → ℕ} (r : ℝ) (j : GridIndex w) : Coordinates n :=
  fun i => (j i).val * r

theorem gridIndexCard (w : Fin n → ℕ) : Fintype.card (GridIndex w) = ∏ i, w i := by
  simp [GridIndex,Fintype.card_pi]

theorem cellExists {k : ℕ} (hk : 0 < k) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ k * r) : ∃ j : Fin k, j.val * r ≤ x ∧ x ≤ j.val * r + r := by
  rcases hu.eq_or_lt with he | h
  · have hv : ((k-1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk,Nat.cast_one]
    refine ⟨⟨k-1,by omega⟩,?_⟩
    dsimp only
    rw [hv]
    constructor <;> linarith
  · have ht := (div_lt_iff₀ hr).mpr h
    have hn := Nat.floor_le (div_nonneg hx hr.le)
    have hi : ⌊x / r⌋₊ < k := by exact_mod_cast hn.trans_lt ht
    refine ⟨⟨⌊x / r⌋₊,hi⟩,(le_div_iff₀ hr).mp hn,?_⟩
    simpa [add_mul] using ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (x / r))).le

theorem closedGridCover {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (hr : 0 < r) :
    closedBox (grid w hr) ⊆ ⋃ j : GridIndex w, translate (corner r j) (closedBox (cube n hr)) := by
  intro x hx
  choose j hj using fun i => cellExists (hw i) hr (hx.1 i) (hx.2 i)
  refine mem_iUnion.mpr ⟨j,x - corner r j,⟨fun i => sub_nonneg.mpr (hj i).1,?_⟩,
    add_sub_cancel _ _⟩
  intro i
  exact sub_le_iff_le_add'.mpr (hj i).2

theorem openGridPacking (w : Fin n → ℕ) (hr : 0 < r) :
    (⋃ j : GridIndex w, translate (corner r j) (inside (cube n hr))) ⊆ inside (grid w hr) := by
  intro x hx
  obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
  intro i
  have hb : (((j i).val : ℝ) + 1) * r ≤ w i * r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (j i).isLt) hr.le
  have he : (j i).val * r + r ≤ (w i : ℝ) * r := by simpa [add_mul] using hb
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hr.le) (hy i).1,
    (add_lt_add_right (hy i).2 _).trans_le he⟩

theorem openGridDisjoint (w : Fin n → ℕ) (hr : 0 < r) :
    Pairwise (Disjoint on fun j : GridIndex w => translate (corner r j) (inside (cube n hr))) := by
  intro j k h
  apply disjoint_left.mpr
  rintro x ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
  apply h
  funext i
  have eq : (k i).val * r + z i = (j i).val * r + y i := congrFun he i
  have h1 : 0 < y i ∧ y i < r := hy i
  have h2 : 0 < z i ∧ z i < r := hz i
  rcases lt_trichotomy (j i) (k i) with h|h|h
  · have le : ((j i).val : ℝ) + 1 ≤ (k i).val := by exact_mod_cast (show (j i).val+1 ≤ (k i).val from h)
    linarith [mul_le_mul_of_nonneg_right le hr.le]
  · exact h
  · have le : ((k i).val : ℝ) + 1 ≤ (j i).val := by exact_mod_cast (show (k i).val+1 ≤ (j i).val from h)
    linarith [mul_le_mul_of_nonneg_right le hr.le]

end

end Tao.Analysis2.Chapter07
