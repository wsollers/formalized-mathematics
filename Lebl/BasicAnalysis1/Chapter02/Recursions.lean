import Lebl.BasicAnalysis1.Chapter02.LimitLaws

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x : Sequence} {a r : ℝ}

def p066_l92 (x : Sequence) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ F : (Fin d → ℝ) → ℝ, ∀ n, x (n+d) = F (fun j => x (n+j.val))
abbrev FixedMemoryRecurrence := p066_l92

def orbit (F : ℝ → ℝ) (a : ℝ) : Sequence
  | 0 => a
  | n+1 => F (orbit F a n)
theorem orbitRecurrence (F : ℝ → ℝ) (a : ℝ) : FixedMemoryRecurrence (orbit F a) :=
  ⟨1,by decide,fun v => F (v 0),fun _ => rfl⟩
def newton (r a : ℝ) := a - (a^2-r)/(2*a)

theorem newtonError (p : 0 < r) (h : 0 < a) :
    newton r a - √r = (a-√r)^2 / (2*a) := by
  unfold newton; field_simp; nlinarith [Real.sq_sqrt p.le]

theorem newtonPositive (p : 0 < r) (h : 0 < x 0) (s : ∀ i, x (i+1) = newton r (x i)) :
    (∀ i, 0 < x i) ∧ (∀ i, √r ≤ x (i+1)) ∧ Antitone (Tail x 1) ∧ Lim x (√r) := by
  have hp (i) : 0 < x i := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [s]
      exact (Real.sqrt_pos.mpr p).trans_le (sub_nonneg.mp
        ((newtonError p ih).symm ▸ (show 0 ≤ (x i-√r)^2/(2*x i) by positivity)))
  have l (i) : √r ≤ x (i+1) := by
    rw [s,← sub_nonneg,newtonError p (hp i)]
    exact div_nonneg (sq_nonneg _) (by have := hp i; positivity)
  have m : Antitone (Tail x 1) := by
    apply antitone_nat_of_succ_le
    intro i
    change x (i+1+1) ≤ x (i+1)
    rw [s (i+1),newton]
    exact sub_le_self _ (div_nonneg (by nlinarith [l i,Real.sq_sqrt p.le,Real.sqrt_nonneg r])
      (by have := hp (i+1); positivity))
  let L := ⨅ i, x (i+1)
  have t : Lim x L := (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_atTop_ciInf m ⟨√r,by rintro _ ⟨i,rfl⟩; exact l i⟩)
  have u : Lim (fun i => x (i+1)) L := (tendsto_add_atTop_iff_nat 1).mpr t
  have e : 2*L*L = L^2+r := tendsto_nhds_unique ((t.const_mul 2).mul u)
    (((t.pow 2).add_const r).congr' (Eventually.of_forall fun i => by
      have := hp i; dsimp only; rw [s,newton]; field_simp; ring))
  have g : 0 ≤ L := (corollary_2_2_4 t).1 fun i => (hp i).le
  have eq : L = √r := by nlinarith [Real.sqrt_nonneg r,Real.sq_sqrt p.le]
  exact ⟨hp,l,m,eq ▸ t⟩

theorem example_2_2_8 :
    let u := orbit (newton 2) 2
    (∀ i, 0 < u i ∧ 2 ≤ u i ^ 2) ∧ Antitone u ∧ Lim u (√2) := by
  intro u
  obtain ⟨hp,l,m,t⟩ := newtonPositive (x := u) (by norm_num : (0:ℝ) < 2)
    (by norm_num [u,orbit]) (fun i => rfl)
  refine ⟨fun i => ⟨hp i,?_⟩,antitone_nat_of_succ_le ?_,t⟩
  · cases i with
    | zero => norm_num [u,orbit]
    | succ i => nlinarith [l i,Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · rintro (_|i)
    · norm_num [u,orbit,newton]
    · exact m (Nat.le_succ i)
abbrev NewtonTwo := example_2_2_8

theorem p067_l45 (p : 0 < r) (h : 0 < a) :
    newton r a - √r = (a-√r)^2 / (2*a) ∧
    newton r a ^ 2 - r = (a^2-r)^2 / (4*a^2) := by
  refine ⟨newtonError p h,?_⟩
  unfold newton; field_simp; ring
abbrev NewtonSquaredErrors := @p067_l45

theorem exercise_2_2_11 (p : 0 < r) (h : a ≠ 0) :
    let u := orbit (newton r) a
    (∀ i, u i ≠ 0) ∧ Lim u (if 0 < a then √r else -√r) := by
  intro u
  rcases lt_or_gt_of_ne h with n|n
  · have g := newtonPositive (x := fun i => -u i) p (neg_pos.mpr n) (fun i => by
      change -newton r (u i) = newton r (-u i)
      simp [newton,div_neg,neg_sub]; ring)
    rw [if_neg (not_lt.mpr n.le)]
    exact ⟨fun i => (neg_pos.mp (g.1 i)).ne,by simpa using g.2.2.2.neg⟩
  · have g := newtonPositive (x := u) p n (fun i => rfl)
    rw [if_pos n]
    exact ⟨fun i => (g.1 i).ne',g.2.2.2⟩
abbrev SignedNewtonLimit := @exercise_2_2_11

theorem exercise_2_2_4 : Lim (orbit (fun y => y^2) (1/2)) 0 := by
  let u := orbit (fun y => y^2) (1/2)
  have b (i) : u i ∈ Icc (0:ℝ) (1/2) := by
    induction i with
    | zero => norm_num [u,orbit]
    | succ i ih =>
      change u i ^ 2 ∈ Icc (0:ℝ) (1/2)
      exact ⟨sq_nonneg _,by nlinarith [ih.1,ih.2]⟩
  have m : Antitone u := antitone_nat_of_succ_le fun i => by
    change u i ^ 2 ≤ u i; nlinarith [(b i).1,(b i).2]
  have t := tendsto_atTop_ciInf m ⟨0,by rintro _ ⟨i,rfl⟩; exact (b i).1⟩
  have e := tendsto_nhds_unique (t.pow 2) ((tendsto_add_atTop_iff_nat 1).mpr t)
  have z : (⨅ i, u i) = 0 := by nlinarith [((corollary_2_2_4 t).2 _ _ b).2]
  rwa [z] at t
abbrev RepeatedSquaring := exercise_2_2_4

abbrev quadraticOrbit := orbit (fun y => y^2+y)
theorem exercise_2_2_14 (a : ℝ) :
    (conv (quadraticOrbit a) ↔ a ∈ Icc (-1:ℝ) 0) ∧
    ∀ b, Lim (quadraticOrbit a) b → b = 0 := by
  let u := quadraticOrbit a
  have m : Monotone u := monotone_nat_of_le_succ fun i => le_add_of_nonneg_left (sq_nonneg (u i))
  have onlyZero (b) (h : Lim u b) : b = 0 := by
    have e := tendsto_nhds_unique ((h.pow 2).add h) ((tendsto_add_atTop_iff_nat 1).mpr h)
    nlinarith
  refine ⟨⟨?_,?_⟩,onlyZero⟩
  · rintro ⟨b,h⟩
    have hb := onlyZero b h
    have bound (n : ℕ) : u n ≤ b :=
      ge_of_tendsto h ((eventually_ge_atTop n).mono fun i hi => m hi)
    have h0 : a ≤ b := bound 0
    have h1 : a^2+a ≤ b := bound 1
    constructor <;> nlinarith
  · intro ha
    have b (n) : u n ∈ Icc (-1:ℝ) 0 := by
      induction n with
      | zero => exact ha
      | succ i ih =>
        change u i ^ 2 + u i ∈ Icc (-1:ℝ) 0
        constructor <;> nlinarith [ih.1,ih.2]
    exact ⟨_,tendsto_atTop_ciSup m ⟨0,by rintro _ ⟨i,rfl⟩; exact (b i).2⟩⟩
abbrev QuadraticBasin := exercise_2_2_14

theorem example_2_2_9 : ¬bounded (quadraticOrbit 1) ∧ ¬conv (quadraticOrbit 1) ∧
    Lim (quadraticOrbit 0) 0 ∧ (∀ b, Lim (quadraticOrbit 1) b → b = 0) := by
  have d : ¬conv (quadraticOrbit 1) := by rw [(exercise_2_2_14 1).1]; norm_num
  have m : Monotone (quadraticOrbit 1) := monotone_nat_of_le_succ fun i =>
    le_add_of_nonneg_left (sq_nonneg (quadraticOrbit 1 i))
  obtain ⟨b,t⟩ := (exercise_2_2_14 0).1.mpr (by norm_num)
  exact ⟨mt (theorem_2_1_10 (.inl m)).1.mp d,d,(exercise_2_2_14 0).2 b t ▸ t,
    (exercise_2_2_14 1).2⟩
abbrev SpuriousFixedPoint := example_2_2_9

end Lebl.BasicAnalysis1.Chapter02
