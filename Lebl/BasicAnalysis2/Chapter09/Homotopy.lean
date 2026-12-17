import Lebl.BasicAnalysis2.Chapter09.Star
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Metric Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped unitInterval
variable {n : ℕ} {U : Set (E n)} {ω : Form n} {γ : ℝ → E n}

abbrev p086_l31 (U : Set (E n)) := IsSimplyConnected U
abbrev TrivialLoopHomotopy := @p086_l31 -- 86:30-32 In a simply connected domain all paths between fixed endpoints are homotopic relative to those endpoints.

private def edge (ω : Form n) (x y : E n) := Work ω (chord x y) 0 1

private theorem edgeSelf (x : E n) : edge ω x x = 0 := by
  have e : chord x x = fun _ => x := by
    funext t; rw [chord,← add_smul,sub_add_cancel,one_smul]
  rw [edge,e]; exact (p078_l03 zero_le_one x ω).2.1

private theorem localEdge {x y p : E n} {r : ℝ} {f : E n → ℝ}
    (h : PotentialOn (ball p r) ω f) (u : x ∈ ball p r) (v : y ∈ ball p r) :
    edge ω x y = f y-f x := by
  by_cases e : x = y
  · subst y; rw [edgeSelf,sub_self]
  have k := (convex_ball p r).segment_subset u v
  rw [← (example_9_2_18 x y).1] at k
  simpa [edge,chord] using exercise_9_3_3 isOpen_ball h (chordRegular e).pieces
    (mapsTo_iff_image_subset.mpr k)

private theorem mesh {δ : ℝ} (d : 0 < δ) :
    ∃ (N : ℕ) (t : ℕ → I), 0 < N ∧ t 0 = 0 ∧ t N = 1 ∧
      ∀ i < N, (t i : ℝ) < t (i+1) ∧ dist (t (i+1)) (t i) < δ := by
  obtain ⟨N,h⟩ := exists_nat_gt (1/δ)
  have p := (one_div_pos.mpr d).trans h
  let t := fun i : ℕ => projIcc (0:ℝ) 1 zero_le_one ((i:ℝ)/N)
  have v (i : ℕ) (hi : i ≤ N) : (t i : ℝ) = (i:ℝ)/N := by
    have q : (i:ℝ)/N ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one p).mpr (by exact_mod_cast hi)⟩
    unfold t; rw [projIcc_of_mem _ q]
  refine ⟨N,t,by exact_mod_cast p,Subtype.ext (by rw [v 0 (Nat.zero_le _)]; simp),
    Subtype.ext (by rw [v N le_rfl,div_self p.ne']; rfl),?_⟩
  intro i hi
  have e : (t (i+1) : ℝ)-t i = 1/N := by
    rw [v (i+1) hi,v i hi.le,Nat.cast_add,Nat.cast_one,← sub_div]; ring
  refine ⟨sub_pos.mp (by rw [e]; exact one_div_pos.mpr p),?_⟩
  change dist (t (i+1) : ℝ) (t i) < δ
  rw [Real.dist_eq,e,abs_of_pos (one_div_pos.mpr p),div_lt_iff₀ p,mul_comm]
  exact (div_lt_iff₀ d).mp h

private theorem gridCancellation {N : ℕ} (A B : ℕ → ℕ → ℝ)
    (cell : ∀ i < N, ∀ j < N, A i j+B i (j+1) = B i j+A (i+1) j)
    (side : ∀ i, B i 0 = B i N) (top : ∀ j, A N j = 0) :
    ∑ j ∈ Finset.range N, A 0 j = 0 := by
  let row := fun i => ∑ j ∈ Finset.range N, A i j
  have step (i : ℕ) (h : i < N) : row (i+1)-row i = 0 := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j ∈ Finset.range N, (B i (j+1)-B i j) := by
        apply Finset.sum_congr rfl
        intro j hj; linarith [cell i h j (Finset.mem_range.mp hj)]
      _ = 0 := by rw [Finset.sum_range_sub,side,sub_self]
  have z : row N-row 0 = 0 := by
    rw [← Finset.sum_range_sub row]
    exact Finset.sum_eq_zero fun i hi => step i (Finset.mem_range.mp hi)
  have u : row N = 0 := Finset.sum_eq_zero fun j _ => top j
  exact (sub_eq_zero.mp z).symm.trans u

private theorem contractibleWork (o : IsOpen U) (h : ClosedForm ω U) (s : IsSimplyConnected U)
    (k : Pieces γ 0 1) (m : MapsTo γ (Icc 0 1) U) (e : γ 0 = γ 1) : Work ω γ 0 1 = 0 := by
  let P : Path (γ 0) (γ 0) := {
    toFun := fun t => γ t
    continuous_toFun := (exercise_9_2_1 k).restrict
    source' := rfl
    target' := e.symm }
  obtain ⟨F,M⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp s).2
    _ P (fun t => m t.property)
  choose r R S f C D using fun z : I × I => p086_l35 o h (M z)
  let B := fun z : I × I => ball (F z) (r z)
  have H (z) : PotentialOn (B z) ω (f z) := ⟨(C z).of_le (by norm_num),D z⟩
  obtain ⟨δ,d,L⟩ := lebesgue_number_lemma_of_metric (c := fun z => F ⁻¹' B z)
    isCompact_univ (fun z => isOpen_ball.preimage F.continuous)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (R z)⟩)
  obtain ⟨N,t,p,l,u,T⟩ := mesh d
  let X := fun i j => F (t i,t j)
  let A := fun i j => edge ω (X i j) (X i (j+1))
  let V := fun i j => edge ω (X i j) (X (i+1) j)
  have close (i j : ℕ) : ∃ z, ∀ a b : I, dist a (t i) < δ → dist b (t j) < δ →
      F (a,b) ∈ B z := by
    obtain ⟨z,w⟩ := L (t i,t j) (mem_univ _)
    exact ⟨z,fun a b ha hb => w (mem_ball.mpr (max_lt ha hb))⟩
  have cell (i) (hi : i < N) (j) (hj : j < N) : A i j+V i (j+1) = V i j+A (i+1) j := by
    obtain ⟨z,w⟩ := close i j
    have a : X i j ∈ B z := w _ _ (by simpa using d) (by simpa using d)
    have b : X i (j+1) ∈ B z := w _ _ (by simpa using d) (T j hj).2
    have c : X (i+1) j ∈ B z := w _ _ (T i hi).2 (by simpa using d)
    have q : X (i+1) (j+1) ∈ B z := w _ _ (T i hi).2 (T j hj).2
    unfold A V
    rw [localEdge (H z) a b,localEdge (H z) b q,localEdge (H z) a c,localEdge (H z) c q]
    ring
  have sides (i) : V i 0 = V i N := by simp [V,X,l,u]
  have top (j) : A N j = 0 := by simp [A,X,u,edgeSelf]
  have first (j) : X 0 j = γ (t j) := by simp [X,l,P]
  have Iγ := p074_l73 k (workOn (show OneFormOn ω U from fun i => (h.1 i).continuousOn)) m
  let W := fun j => Work ω γ 0 (t j)
  have bottom (j) (hj : j < N) : A 0 j = W (j+1)-W j := by
    obtain ⟨z,w⟩ := close 0 j
    have E : MapsTo γ (Icc (t j : ℝ) (t (j+1))) (B z) := by
      intro x hx
      have q : x ∈ Icc (0:ℝ) 1 := Icc_subset_Icc (t j).property.1 (t (j+1)).property.2 hx
      have b : dist (⟨x,q⟩ : I) (t j) < δ := by
        have g := (T j hj).2
        change dist (t (j+1) : ℝ) (t j) < δ at g
        change dist x (t j : ℝ) < δ
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        rw [Real.dist_eq] at g
        linarith [hx.2,le_abs_self ((t (j+1):ℝ)-t j)]
      simpa [l,P] using w (t 0) ⟨x,q⟩ (by simpa using d) b
    have G := k.restrict (t j).property.1 (T j hj).1 (t (j+1)).property.2
    have J : W (j+1) = W j+Work ω γ (t j) (t (j+1)) :=
      exercise_5_2_8 Iγ (left_mem_Icc.mpr zero_le_one) (t j).property (t (j+1)).property
    unfold A
    rw [first,first,localEdge (H z) (E (left_mem_Icc.mpr G.1.le)) (E (right_mem_Icc.mpr G.1.le)),
      J,exercise_9_3_3 isOpen_ball (H z) G E]
    ring
  have Z := gridCancellation A V cell sides top
  have sum : ∑ j ∈ Finset.range N, A 0 j = ∑ j ∈ Finset.range N, (W (j+1)-W j) :=
    Finset.sum_congr rfl (fun j hj => bottom j (Finset.mem_range.mp hj))
  rw [sum,Finset.sum_range_sub] at Z
  have h₀ : Work ω γ 0 0 = 0 := (p188_l49 _ 0 0).2
  simpa [W,l,u,h₀] using Z

theorem p086_l30 (o : IsOpen U) (s : IsSimplyConnected U) (h : ClosedForm ω U) :
    ∃ f, ContDiffOn ℝ 2 f U ∧ EqOn (Differential f) ω U := by
  have w : OneFormOn ω U := fun i => (h.1 i).continuousOn
  have j := exercise_9_3_8_a o s.isPathConnected.isConnected.isPreconnected
  have z : ∀ x r, Trip ω U x x r → r = 0 := by
    rintro x _ ⟨γ,a,b,k,m,L,R,rfl⟩
    obtain ⟨⟨v,bj⟩,inc,_⟩ := clockChange k.1
    have c : Change (clock a b) 0 1 a b := ⟨v.pieces,bj⟩
    rw [← (proposition_9_2_12 k c (onImage w m)).1 inc]
    exact contractibleWork o h s (proposition_9_2_6 k c) (m.comp bj.mapsTo) (by simp [clock,L,R])
  obtain ⟨f,C,D⟩ := (proposition_9_3_4 o j w).mpr z
  refine ⟨f,?_,D⟩
  have G : CoordinateSmooth U 2 f := by
    intro i
    refine ⟨((scalarCriterion o).mp C i).1,(p060_l51 o 1).mpr ?_⟩
    simpa using (h.1 i).congr (f₁ := fun y => part f y i) (fun y hy => congrFun (D hy) i)
  simpa using (p060_l51 o 2).mp G
abbrev SimplyConnectedPoincare := @p086_l30 -- 86:26-35 Tile a continuous loop contraction by small squares in potential charts. Chord costs cancel internally, and the initial boundary recovers the original work.

end Lebl.BasicAnalysis2.Chapter09
