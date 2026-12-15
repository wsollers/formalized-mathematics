import Bridger.RealAnalysisConstructive.Chapter04.Amalgamation

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set

def PieceData (x y : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) :=
  ∀ i < n, x i < x (i+1) ∧ UC (f i) (Icc (x i) (x (i+1))) ∧
    f i (x i) = y i ∧ f i (x (i+1)) = y (i+1)

theorem p170_l11 (x y : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) (h : PieceData x y f n) :
    ∃ F, UC F (Icc (x 0) (x n)) ∧
      (∀ i < n, EqOn F (f i) (Icc (x i) (x (i+1)))) ∧ ∀ i ≤ n, F (x i) = y i := by
  have m (i j : ℕ) (o : i ≤ j) (s : j ≤ n) : x i ≤ x j := by
    induction j, o using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (h j (by omega)).1.le
  induction n with
  | zero =>
    exact ⟨_,constantUC (y 0) _,fun _ t => by omega,fun i t => by
      obtain rfl : i = 0 := by omega
      rfl⟩
  | succ n ih =>
    obtain ⟨F,u,k,l⟩ := ih (fun i t => h i (by omega)) (fun i j o s => m i j o (by omega))
    obtain ⟨a,b,c,d⟩ := h n (by omega)
    obtain ⟨G,v,r,s,_⟩ := proposition_4_2_21 (m 0 n (by omega) (by omega)) a.le u b
      ((l n le_rfl).trans c.symm)
    refine ⟨G,v,?_,?_⟩
    · intro i t
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with z|z
      · subst i; exact s
      · exact (r.mono (Icc_subset_Icc (m 0 i (by omega) (by omega))
          (m (i+1) n (by omega) (by omega)))).trans (k i z)
    · intro i t
      rcases Nat.eq_or_lt_of_le t with z|z
      · subst i; exact (s ⟨a.le,le_rfl⟩).trans d
      · exact (r ⟨m 0 i (by omega) t,m i n (by omega) (by omega)⟩).trans (l i (by omega))

def p170_l33 (a b x : ℝ) := a*x+b
def line (a b u v : ℝ) := p170_l33 ((v-u)/(b-a)) (u-((v-u)/(b-a))*a)

theorem p170_l34 {a b : ℝ} (p : 0 < |a-b|) (u v : ℝ) :
    line a b u v a = u ∧ line a b u v b = v ∧ UC (line a b u v) univ := by
  have k := sub_ne_zero.mpr (sub_ne_zero.mp (abs_pos.mp p)).symm
  unfold line p170_l33
  refine ⟨by ring,by field_simp; ring,proposition_4_1_11_1
    (proposition_4_1_11_2 (example_4_1_10_id _) _) (constantUC _ _)⟩

theorem corollary_4_2_23 (x y : ℕ → ℝ) (n : ℕ) (o : ∀ i < n, x i < x (i+1)) :
    ∃ F, UC F (Icc (x 0) (x n)) ∧
      (∀ i < n, EqOn F (line (x i) (x (i+1)) (y i) (y (i+1))) (Icc (x i) (x (i+1)))) ∧
      ∀ i ≤ n, F (x i) = y i := by
  apply p170_l11 x y (fun i => line (x i) (x (i+1)) (y i) (y (i+1))) n
  intro i t
  obtain ⟨h,k,u⟩ := p170_l34 (abs_pos.mpr (sub_ne_zero.mpr (o i t).ne)) (y i) (y (i+1))
  exact ⟨o i t,restrictUC u (subset_univ _),h,k⟩

theorem corollary_4_2_23_1 (x y : ℕ → ℝ) (n : ℕ) (o : ∀ i < n, x i < x (i+1))
    (i : ℕ) (h : i < n) :
    EqOn (corollary_4_2_23 x y n o).choose (line (x i) (x (i+1)) (y i) (y (i+1)))
      (Icc (x i) (x (i+1))) :=
  (corollary_4_2_23 x y n o).choose_spec.2.1 i h

theorem corollary_4_2_23_2 (x y : ℕ → ℝ) (n : ℕ) (o : ∀ i < n, x i < x (i+1))
    (i : ℕ) (h : i ≤ n) : (corollary_4_2_23 x y n o).choose (x i) = y i :=
  (corollary_4_2_23 x y n o).choose_spec.2.2 i h

theorem p170_l38 {x : ℕ → ℝ} {i : ℕ} (o : x i < x (i+1)) :
    Icc (x (i+1)) (x i) = ∅ := Icc_eq_empty_of_lt o

abbrev GlueFiniteChain := @p170_l11
abbrev AffineFunction := @p170_l33
abbrev TwoPointLine := @p170_l34
abbrev PolygonalInterpolant := @corollary_4_2_23
abbrev AffineOnEachPiece := @corollary_4_2_23_1
abbrev InterpolateEveryNode := @corollary_4_2_23_2
abbrev ReversedPanelEmpty := @p170_l38
end
end Bridger.RealAnalysisConstructive.Chapter04
