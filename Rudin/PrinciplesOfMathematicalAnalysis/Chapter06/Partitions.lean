import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

-- Endpoints are implicit. Extraneous cuts have no effect, as do repeated vertices.
def definition_6_1 (a b : ℝ) (P : List ℝ) : Set ℝ :=
  insert a (insert b {t | t ∈ P ∧ t ∈ Ioo a b})
noncomputable abbrev PartitionVertices := @definition_6_1

def helper_split (c : ℝ) (W : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x < c ∧ c < y then W x c + W c y else W x y
noncomputable abbrev SplitCell := @helper_split

def helper_sum (P : List ℝ) (W : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  P.foldr helper_split W
noncomputable abbrev CellSum := @helper_sum

theorem helper_cons (c : ℝ) (P : List ℝ) (W : ℝ → ℝ → ℝ) (x y : ℝ) :
    CellSum (c::P) W x y =
      if x < c ∧ c < y then CellSum P W x c + CellSum P W c y else CellSum P W x y := rfl
noncomputable abbrev CellSumRecursion := @helper_cons


theorem helper_compare (P : List ℝ) (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → W x y ≤ V x y) :
    CellSum P W a b ≤ CellSum P V a b := by
  induction P generalizing a b with
  | nil => exact h _ _ le_rfl hab le_rfl
  | cons t P ih =>
    rw [helper_cons,helper_cons]
    split
    next ht =>
      exact add_le_add (ih ht.1.le (fun x y hx hxy hy => h x y hx hxy (hy.trans ht.2.le)))
        (ih ht.2.le (fun x y hx hxy hy => h x y (ht.1.le.trans hx) hxy hy))
    exact ih hab h
noncomputable abbrev CompareCellSums := @helper_compare

theorem helper_linear (P : List ℝ) (W V : ℝ → ℝ → ℝ) (m M a b : ℝ) :
    CellSum P (fun x y => m * W x y + M * V x y) a b =
      m * CellSum P W a b + M * CellSum P V a b := by
  induction P generalizing a b with
  | nil => rfl
  | cons t P ih =>
    simp only [helper_cons]
    split <;> simp only [ih] <;> ring
noncomputable abbrev CellSumLinearity := @helper_linear

theorem helper_telescoping (P : List ℝ) (α : ℝ → ℝ) (m a b : ℝ) :
    CellSum P (fun x y => m * (α y-α x)) a b = m*(α b-α a) := by
  induction P generalizing a b with
  | nil => rfl
  | cons t P ih =>
    rw [helper_cons]
    split <;> simp only [ih] <;> ring
noncomputable abbrev TelescopingIncrements := @helper_telescoping

def helper_bounded (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ∈ Icc a b, |f t| ≤ M
noncomputable abbrev BoundedOnInterval := @helper_bounded

def definition_6_1_sup (f : ℝ → ℝ) (x y : ℝ) : ℝ := sSup (f '' Icc x y)
noncomputable abbrev CellSup := @definition_6_1_sup

def definition_6_1_inf (f : ℝ → ℝ) (x y : ℝ) : ℝ := sInf (f '' Icc x y)
noncomputable abbrev CellInf := @definition_6_1_inf

def definition_6_2_increment (α : ℝ → ℝ) (x y : ℝ) := α y - α x
noncomputable abbrev Increment := @definition_6_2_increment

def definition_6_2_upper (f α : ℝ → ℝ) (P : List ℝ) (a b : ℝ) :=
  CellSum P (fun x y => CellSup f x y * (α y - α x)) a b
noncomputable abbrev UpperSum := @definition_6_2_upper

def definition_6_2_lower (f α : ℝ → ℝ) (P : List ℝ) (a b : ℝ) :=
  CellSum P (fun x y => CellInf f x y * (α y - α x)) a b
noncomputable abbrev LowerSum := @definition_6_2_lower

def definition_6_2_upperIntegral (f α : ℝ → ℝ) (a b : ℝ) :=
  ⨅ P : List ℝ, UpperSum f α P a b
noncomputable abbrev UpperIntegral := @definition_6_2_upperIntegral

def definition_6_2_lowerIntegral (f α : ℝ → ℝ) (a b : ℝ) :=
  ⨆ P : List ℝ, LowerSum f α P a b
noncomputable abbrev LowerIntegral := @definition_6_2_lowerIntegral

def definition_6_2 (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ MonotoneOn α (Icc a b) ∧ BoundedOnInterval f a b ∧
    LowerIntegral f α a b = UpperIntegral f α a b
noncomputable abbrev RSIntegrable := @definition_6_2

def definition_6_2_value (f α : ℝ → ℝ) (a b : ℝ) := LowerIntegral f α a b
noncomputable abbrev RSIntegral := @definition_6_2_value

def definition_6_1_ordinary (f : ℝ → ℝ) (a b : ℝ) := RSIntegrable f id a b
noncomputable abbrev RiemannIntegrable := @definition_6_1_ordinary

def definition_6_1_value (f : ℝ → ℝ) (a b : ℝ) := RSIntegral f id a b
noncomputable abbrev RiemannIntegral := @definition_6_1_value

theorem definition_6_2_bounds (h : MonotoneOn α (Icc a b)) (hx : a ≤ x)
    (hxy : x ≤ y) (hy : y ≤ b) :
    α a ≤ α x ∧ 0 ≤ Increment α x y ∧ α y ≤ α b := by
  have X : x ∈ Icc a b := ⟨hx,hxy.trans hy⟩
  have Y : y ∈ Icc a b := ⟨hx.trans hxy,hy⟩
  exact ⟨h (left_mem_Icc.mpr (hx.trans X.2)) X hx,sub_nonneg.mpr (h X Y hxy),
    h Y (right_mem_Icc.mpr (Y.1.trans hy)) hy⟩
noncomputable abbrev IntegratorBoundsAndNonnegativeIncrements := @definition_6_2_bounds

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
