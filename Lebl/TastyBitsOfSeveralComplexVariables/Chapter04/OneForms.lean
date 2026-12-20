import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Forms
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Products

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Filter Complex Metric
open scoped ContDiff Topology Real
variable {n : ℕ} {U : Set (Space n)} {q : ℕ}

abbrev p141_l04 := @Chapter01.p022_l06
abbrev ProductOfDiscsAndPlanes := @p141_l04

theorem p141_l06 (a : Space n) : Chapter01.p022_l06 a univ := by
  exact ⟨fun _ => univ, by ext; simp [Set.pi], fun _ => Or.inl rfl⟩
abbrev WholeSpaceBox := @p141_l06

def firstExact (U : Set (Space n)) : Prop :=
  ∀ g : FormOne n, (∀ i, ContDiffOn ℝ ∞ (g i) U) → Compatible U g → ∃ u, Solves U g u

lemma db_single (a : Column n) (i : Fin n) (x) : db a {i} x = B i (a ∅) x := by
  simp [db,p138_l30,signAt,Finset.filter_singleton]

lemma db_pair (a : Column n) {i j : Fin n} (h : i < j) (x) :
    db a {i,j} x = B i (a {j}) x - B j (a {i}) x := by
  simp [db,p138_l30,signAt,h,h.ne,h.ne',not_lt.mpr h.le,sub_eq_add_neg,Finset.filter_insert,Finset.filter_singleton,Finset.erase_insert_of_ne h.ne']
  rw [show Finset.erase {i,j} j = {i} by ext k; simp; grind]

theorem p139_l13 (o : IsOpen U) {a : Column n} (h : degree U 0 a) :
    Cycle U 0 a ↔ DifferentiableOn ℂ (a ∅) U := by
  rw [p132_l43 o ((h.1 _).of_le (by simp))]
  constructor
  · intro d z hz i
    rw [← db_single]
    exact d.2 _ hz
  intro d
  refine ⟨h,fun S x hx => ?_⟩
  by_cases e : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
    rw [db_single]
    exact d x hx i
  exact (p138_l40 o h).2 S e hx
abbrev HolomorphicColumnsInDegreeZero := @p139_l13

lemma cycle_one (o : IsOpen U) {a : Column n} (h : degree U 1 a) :
    Cycle U 1 a ↔ Compatible U (fun i => a {i}) := by
  constructor
  · intro d i j x hx
    have e (i j) (s : i < j) : B i (a {j}) x = B j (a {i}) x :=
      sub_eq_zero.mp ((db_pair a s x).symm.trans (d.2 _ hx))
    rcases lt_trichotomy i j with t|t|t
    · exact e i j t
    · rw [t]
    exact (e j i t).symm
  intro d
  refine ⟨h,fun S x hx => ?_⟩
  by_cases e : S.card = 2
  · obtain ⟨i,j,t,rfl⟩ := Finset.card_eq_two.mp e
    rcases lt_or_gt_of_ne t with r|r
    · exact (db_pair a r x).trans (sub_eq_zero.mpr (d i j hx))
    rw [Finset.pair_comm]
    exact (db_pair a r x).trans (sub_eq_zero.mpr (d j i hx))
  exact (p138_l40 o h).2 S e hx

lemma one_column {g : FormOne n} (h : ∀ i, ContDiffOn ℝ ∞ (g i) U) :
    ∃ a : Column n, degree U 1 a ∧ ∀ i, a {i} = g i := by
  let a (S : Block n) := if S.card = 1 then ∑ i ∈ S, g i else 0
  refine ⟨a,⟨fun S => ?_,fun S e => by simp [a,e,EqOn]⟩,fun i => by simp [a]⟩
  unfold a; split
  · change ContDiffOn ℝ ∞ (fun x => (∑ i ∈ S, g i) x) U
    simp_rw [Finset.sum_apply]
    exact ContDiffOn.sum fun i _ => h i
  exact contDiffOn_const

lemma first_iff (o : IsOpen U) : Subsingleton (Dolbeault o 0 1) ↔ firstExact U := by
  rw [p139_l07]
  constructor
  · intro h g d c
    obtain ⟨a,m,e⟩ := one_column d
    obtain ⟨b,t,r⟩ := h a ((cycle_one o m).mpr (by simp_rw [e]; exact c))
    exact ⟨b ∅,t.1 _,fun i x hx => by simpa [db_single,e] using r {i} hx⟩
  intro h a d
  obtain ⟨u,t,r⟩ := h (fun i => a {i}) (fun i => d.1.1 _)
    ((cycle_one o d.1).mp d)
  let b : Column n := fun S => if S = ∅ then u else 0
  have m : degree U 0 b := by
    constructor
    · intro S; unfold b; split; exact t; exact contDiffOn_const
    intro S e
    simp [b,show S ≠ ∅ from fun z => e (by rw [z]; rfl),EqOn]
  refine ⟨b,m,fun S x hx => ?_⟩
  by_cases e : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
    rw [db_single]; simp [b,r i hx]
  exact ((p138_l40 o m).2 S e hx).trans (d.1.2 S e hx).symm

theorem p141_l35 (g : FormOne 1) (U : Set (Space 1)) : Compatible U g := by
  intro i j
  rw [Subsingleton.elim i j]
  exact fun _ _ => rfl
abbrev PlaneAutomaticCompatibility := p141_l35

theorem exercise_4_4_15 {g : FormOne n} (i : Fin n)
    (h : ∀ j, ContDiff ℝ ∞ (g j)) (k : ∀ j, HasCompactSupport (g j))
    (c : Compatible univ g) {u} (s : Solves univ g u) (t : HasCompactSupport u)
    {R : ℝ} (r : ∀ z, R ≤ ‖z i‖ → g i z = 0) (x : Space n) :
    areaTerm (ball 0 R) (slice (g i) x i) (x i) = u x := by
  have d := contDiffOn_univ.mp s.1
  have e : g i = B i u := funext fun z => (s.2 i (mem_univ z)).symm
  have q : potential (axis i) (g i) x = u x := by
    rw [e]
    exact p133_l63 (axis_norm i) (d.of_le (by simp)) t x
  rw [← q,p133_l16]
  unfold areaTerm slice
  congr 1
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  rw [r _ (by simpa [mem_ball_zero_iff] using hw), zero_div]
abbrev LastCoordinateRecoversCompactSolution := @exercise_4_4_15

theorem p145_l03 {a b : Space n → ℂ} {g : FormOne n}
    (o : IsOpen U) (d : Solves U g a) (h : Solves U g b) :
    DifferentiableOn ℂ (fun z => a z - b z) U :=
  holomorphic_difference o d.1 h.1 fun i => (d.2 i).trans (h.2 i).symm
abbrev DifferenceOfLocalPrimitives := @p145_l03

theorem p145_l08 {a b P : Space n → ℂ} {g : FormOne n} {K : Set (Space n)} (o : IsOpen U)
    (d : Solves U g a) (h : DifferentiableOn ℂ P U) {ε : ℝ}
    (t : ∀ z ∈ K, ‖(a z - b z) - P z‖ < ε) :
    Solves U g (fun z => a z - P z) ∧ ∀ z ∈ K, ‖(a z - P z) - b z‖ < ε := by
  have c := holo_smooth o h
  refine ⟨⟨d.1.sub c,fun i x hx => ?_⟩,fun z hz => by rw [sub_right_comm]; exact t z hz⟩
  rw [bar_sub ((d.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
    ((c.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)),d.2 i hx,
    (p132_l43 o (c.of_le (by simp))).mp h x hx i,sub_zero]
abbrev HolomorphicErrorCorrection := @p145_l08

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
