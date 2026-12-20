import Kinsey.TopologyOfSurfaces.Chapter02.Compactness
import Kinsey.TopologyOfSurfaces.Chapter02.Connectedness

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric Filter Bornology
open scoped Topology
noncomputable section

variable {n : ℕ}

def box (a b : Fin n → ℝ) : Set (Point n) := {x | ∀ i, x i ∈ Icc (a i) (b i)}

private def lower (a b : Fin n → ℝ) (σ : Fin n → Bool) (i : Fin n) :=
  if σ i then (a i + b i)/2 else a i

private def upper (a b : Fin n → ℝ) (σ : Fin n → Bool) (i : Fin n) :=
  if σ i then b i else (a i + b i)/2

theorem p033_l34 (u : ℕ → Point n) (hu : ∀ j, u j ∈ cube n) :
    ∃ a b : ℕ → Fin n → ℝ, box (a 0) (b 0) = cube n ∧
      (∀ k, ∃ᶠ j in atTop, u j ∈ box (a k) (b k)) ∧
      (∀ i, Monotone (fun k => a k i) ∧ Antitone (fun k => b k i)) ∧
      ∀ k i, b k i - a k i = 2 * (1/2:ℝ)^k := by
  let State := {p : (Fin n → ℝ) × (Fin n → ℝ) // ∃ᶠ j in atTop, u j ∈ box p.1 p.2}
  have child (p : State) : ∃ σ, ∃ᶠ j in atTop,
      u j ∈ box (lower p.val.1 p.val.2 σ) (upper p.val.1 p.val.2 σ) := by
    apply frequently_exists.mp
    refine p.property.mono fun j hj => ⟨fun i => decide ((p.val.1 i + p.val.2 i)/2 ≤ u j i),?_⟩
    intro i
    have h := hj i
    simp only [lower,upper,decide_eq_true_eq,mem_Icc]
    split <;> constructor <;> linarith [h.1,h.2]
  choose σ hσ using child
  let step (p : State) : State :=
    ⟨(lower p.val.1 p.val.2 (σ p),upper p.val.1 p.val.2 (σ p)),hσ p⟩
  let init : State := ⟨(fun _ => -1,fun _ => 1),(Eventually.of_forall hu).frequently⟩
  let s : ℕ → State := Nat.rec (motive := fun _ => State) init (fun _ p => step p)
  let a (k : ℕ) := (s k).val.1
  let b (k : ℕ) := (s k).val.2
  have halves (k : ℕ) (i : Fin n) :
      a k i ≤ a (k+1) i ∧ b (k+1) i ≤ b k i ∧
      b (k+1) i - a (k+1) i = (b k i - a k i)/2 := by
    obtain ⟨j,hj⟩ := (s k).property.exists
    have h : u j i ∈ Icc (a k i) (b k i) := hj i
    change a k i ≤ lower (a k) (b k) (σ (s k)) i ∧
      upper (a k) (b k) (σ (s k)) i ≤ b k i ∧
      upper (a k) (b k) (σ (s k)) i - lower (a k) (b k) (σ (s k)) i = _
    unfold lower upper
    split <;> refine ⟨?_,?_,?_⟩ <;> linarith [h.1,h.2]
  refine ⟨a,b,rfl,fun k => (s k).property,fun i =>
    ⟨monotone_nat_of_le_succ fun k => (halves k i).1,
      antitone_nat_of_succ_le fun k => (halves k i).2.1⟩,?_⟩
  intro k i
  induction k with
  | zero => change (1:ℝ) - -1 = _; norm_num
  | succ k ih => rw [(halves k i).2.2,ih,pow_succ]; ring
abbrev InfinitelyVisitedCubes := @p033_l34

theorem p034_l06 (u : ℕ → Point n) (a b : ℕ → Fin n → ℝ)
    (hit : ∀ k, ∃ᶠ j in atTop, u j ∈ box (a k) (b k))
    (hab : ∀ i, Monotone (fun k => a k i) ∧ Antitone (fun k => b k i))
    (width : ∀ k i, b k i - a k i = 2 * (1/2:ℝ)^k) :
    ∃ x, (⋂ k, box (a k) (b k)) = {x} ∧ MapClusterPt x atTop u := by
  choose x hl hr hi using fun i => p033_l41 (fun k => a k i) (fun k => b k i)
    (hab i).1 (hab i).2 (fun k => width k i)
  let z : Point n := WithLp.toLp 2 x
  refine ⟨z,?_,?_⟩
  · ext y
    rw [mem_iInter,mem_singleton_iff]
    constructor
    · intro hy
      ext i
      have h : y i ∈ ⋂ k, Icc (a k i) (b k i) := mem_iInter.mpr fun k => hy k i
      rw [hi i] at h
      exact h
    · rintro rfl k i
      exact mem_iInter.mp ((hi i).symm.subset (mem_singleton (x i))) k
  · choose j hj hu using fun k => frequently_atTop.mp (hit k) k
    have ht : Tendsto (u ∘ j) atTop (𝓝 z) := by
      rw [(PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.tendsto_nhds_iff,tendsto_pi_nhds]
      intro i
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hl i) (hr i)
        (fun k => (hu k i).1) (fun k => (hu k i).2)
    exact MapClusterPt.of_comp (φ := j) (tendsto_atTop_mono hj tendsto_id) ht.mapClusterPt
abbrev NestedCubeCluster := @p034_l06

theorem p034_l15 {A : Set (Point n)} (h : IsBounded A) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ A, R⁻¹ • x ∈ ball 0 1 ∧ R⁻¹ • x ∈ cube n := by
  obtain ⟨R,hr,hs⟩ := h.subset_ball_lt 0 0
  refine ⟨R,hr,fun x hx => ?_⟩
  have ht : ‖R⁻¹ • x‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one]
    simpa [mem_ball] using hs hx
  refine ⟨by simpa [mem_ball] using ht,fun i => ?_⟩
  have he := (PiLp.norm_apply_le (R⁻¹ • x) i).trans ht.le
  rw [Real.norm_eq_abs] at he
  exact abs_le.mp he
abbrev ScaleIntoCube := @p034_l15

theorem p036_l13 {A B : Set ℝ} (hd : division (Icc 0 1) A B) (ha : 0 ∈ A)
    {b : ℝ} (hb : b ∈ B) :
    ∃ x y : ℕ → ℝ, x 0 = 0 ∧ y 0 = b ∧ (∀ k, x k ∈ A ∧ y k ∈ B ∧
      dist (x k) (y k) = b / 2^k) ∧ ∃ t, Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 t) := by
  classical
  have hb' : b ∈ Icc (0:ℝ) 1 := hd.1.symm.subset (Or.inr hb)
  let S := {p : ℝ × ℝ // p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ p.2}
  have splitPair (p : S) : ∃ q : S, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧
      q.val.2 - q.val.1 = (p.val.2 - p.val.1)/2 := by
    obtain ⟨a,c,d⟩ := p.property
    have h₁ : p.val.1 ∈ Icc (0:ℝ) 1 := hd.1.symm.subset (Or.inl a)
    have h₂ : p.val.2 ∈ Icc (0:ℝ) 1 := hd.1.symm.subset (Or.inr c)
    let m := (p.val.1 + p.val.2)/2
    have hm : p.val.1 ≤ m ∧ m ≤ p.val.2 := by unfold m; constructor <;> linarith
    rcases hd.1.subset (show m ∈ Icc (0:ℝ) 1 from ⟨h₁.1.trans hm.1,hm.2.trans h₂.2⟩) with l | r
    · exact ⟨⟨(m,p.val.2),l,c,hm.2⟩,hm.1,le_rfl,by dsimp [m]; ring⟩
    · exact ⟨⟨(p.val.1,m),a,r,hm.1⟩,le_rfl,hm.2,by dsimp [m]; ring⟩
  choose advance h using splitPair
  let s : ℕ → S := Nat.rec (motive := fun _ => S) ⟨(0,b),ha,hb,hb'.1⟩ (fun _ => advance)
  let x (k : ℕ) := (s k).val.1
  let y (k : ℕ) := (s k).val.2
  have hx : Monotone x := monotone_nat_of_le_succ fun k => (h (s k)).1
  have hy : Antitone y := antitone_nat_of_succ_le fun k => (h (s k)).2.1
  have w (k : ℕ) : y k - x k = b / 2^k := by
    induction k with
    | zero => change b - 0 = _; simp
    | succ k ih =>
      have e : y (k+1) - x (k+1) = (y k - x k)/2 := (h (s k)).2.2
      rw [e,ih,pow_succ,div_div]
  have ht := tendsto_atTop_ciSup hx (show BddAbove (range x) from
    ⟨y 0,by rintro _ ⟨k,rfl⟩; exact (s k).property.2.2.trans (hy (Nat.zero_le k))⟩)
  refine ⟨x,y,rfl,rfl,fun k => ⟨(s k).property.1,(s k).property.2.1,?_⟩,_,ht,?_⟩
  · rw [dist_comm,Real.dist_eq,w,abs_of_nonneg (by have := hb'.1; positivity)]
  · have hdif : Tendsto (fun k => y k - x k) atTop (𝓝 0) := by
      simp only [w,div_eq_mul_inv,← inv_pow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (by norm_num : (2:ℝ)⁻¹ < 1)).const_mul b
    simpa using hdif.add ht
abbrev OppositeEndpointsConverge := @p036_l13

end
end Kinsey.TopologyOfSurfaces.Chapter02
