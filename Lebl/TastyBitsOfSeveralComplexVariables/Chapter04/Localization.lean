import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.PuncturedProducts
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Obstruction

/-!
# A counterexample to Exercise 4.4.21

In ℂ³ remove the part of the t-axis for which |t−3| ≥ 1. The unit
polydisc at the origin sees a full codimension-two puncture, but the
ambient domain contains the complete fibres over the disc |t−3| < 1.
We compare local primitives by taking the regular Laurent parts of
their holomorphic differences. Thus the local first group at the
unit polydisc can be nonzero even when the global first group vanishes.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Filter Function Metric
open scoped Topology ContDiff

namespace LocalizationCounterexample
open Laurent

-- Write z, w, t for coordinates 0, 1, 2. We use three patches:
-- z ≠ 0, w ≠ 0, and the tube |t−3| < 1.
def off (i : Fin 3) := {x : Space 3 | x i ≠ 0}
def tube := {x : Space 3 | x 2 ∈ ball (3 : ℂ) 1}
def side := off 1 ∪ tube
def domain := off 0 ∪ side

lemma off_open (i) : IsOpen (off i) := isOpen_ne_fun (continuous_apply i) continuous_const

lemma tube_open : IsOpen tube := isOpen_ball.preimage (continuous_apply 2)

lemma side_open : IsOpen side := (off_open 1).union tube_open

lemma domain_open : IsOpen domain := (off_open 0).union side_open

def witness : Space 3 := fun _ => 3
lemma witness_off (i) : witness ∈ off i := by norm_num [witness,off]
lemma witness_tube : witness ∈ tube := mem_ball_self one_pos

lemma remove (i : Fin 3) {V : Set (Space 3)} (d : Chapter00.p006_l08 V) (w : witness ∈ V) :
    Chapter00.p006_l08 (off i ∩ V) := by
  refine ⟨(off_open i).inter d.1,⟨witness,witness_off i,w⟩,?_⟩
  rw [inter_comm]
  exact exercise_1_6_5 d (of_joint d.1 (show DifferentiableOn ℂ (fun x => x i) V by fun_prop))

lemma off_connected (i) : IsConnected (off i) := by
  simpa using (remove i ⟨isOpen_univ,isConnected_univ⟩ (mem_univ _)).2

lemma side_domain : Chapter00.p006_l08 side := by
  have convex : Convex ℝ tube := by
    intro x hx y hy a b ha hb hab
    exact convex_ball _ _ hx hy ha hb hab
  exact ⟨side_open,(off_connected 1).union ⟨witness,witness_off 1,witness_tube⟩
    (convex.isConnected ⟨witness,witness_tube⟩)⟩

lemma connected : Chapter00.p006_l08 domain :=
  ⟨domain_open,(off_connected 0).union ⟨witness,witness_off 0,Or.inr witness_tube⟩
    side_domain.2⟩

lemma off_exact (i : Fin 3) : firstExact (off i) := by
  let D : Fin 3 → Set ℂ := fun _ => univ
  have shapeD : shape D := fun _ => Or.inl rfl
  have eq : {x | x - 0 ∈ region D {i}} = off i := by
    ext x; simp [region,D,off]
  obtain ⟨o,h⟩ := exercise_4_4_18 0 D {i} shapeD 0 (le_refl 1)
  rw [← eq]
  exact (first_iff o).mp h

lemma tube_exact : firstExact tube := by
  let D : Fin 3 → Set ℂ := fun i => if i = 2 then ball 3 1 else univ
  apply theorem_4_4_5_one (a := witness)
  refine ⟨D,?_,?_⟩
  · ext x
    simp [Set.pi,D,tube]
  intro i
  by_cases e : i = 2
  · exact Or.inr ⟨1,one_pos,by simp [D,witness,e]⟩
  exact Or.inl (by simp [D,e])

variable {S T : Set (Space 3)} {g : FormOne 3} {u v : Space 3 → ℂ}

lemma difference (s : IsOpen S) (t : IsOpen T) (a : Solves S g u) (b : Solves T g v) :
    DifferentiableOn ℂ (u-v) (S ∩ T) :=
  p145_l03 (s.inter t) (solve_restrict a inter_subset_left) (solve_restrict b inter_subset_right)

lemma correct (s : IsOpen S) (a : Solves S g u) (b : DifferentiableOn ℂ v S) :
    Solves S g (u-v) := (p145_l08 (b := u) (K := ∅) (ε := 1) s a b (by simp)).1

lemma join (s : IsOpen S) (t : IsOpen T) (a : Solves S g u) (b : Solves T g v)
    (agree : EqOn u v (S ∩ T)) : ∃ F, Solves (S ∪ T) g F := by
  classical
  let F := S.piecewise u v
  have near (x) (hx : x ∈ S ∪ T) :
      ∃ D ∈ 𝓝 x, ∃ f, Solves D g f ∧ F =ᶠ[𝓝 x] f := by
    rcases hx with h|h
    · exact ⟨S,s.mem_nhds h,u,a,(piecewise_eqOn _ _ _).eventuallyEq_of_mem (s.mem_nhds h)⟩
    refine ⟨T,t.mem_nhds h,v,b,?_⟩
    filter_upwards [t.mem_nhds h] with y hy
    by_cases e : y ∈ S
    · simp [F,e,agree ⟨e,hy⟩]
    simp [F,e]
  refine ⟨F,fun x hx => ?_,fun i x hx => ?_⟩
  · obtain ⟨D,nd,f,sol,eq⟩ := near x hx
    exact ((sol.1.contDiffAt nd).congr_of_eventuallyEq eq).contDiffWithinAt
  obtain ⟨D,nd,f,sol,eq⟩ := near x hx
  rw [bar_local eq i]
  exact sol.2 i (mem_of_mem_nhds nd)

-- Let a, b and c be the three primitives. On the overlap of the
-- second and third patches, (b−a)−(c−a) is holomorphic across z=0.
-- Their regular Laurent parts therefore have difference b−c.
lemma join_side {a b c : Space 3 → ℂ} (ha : Solves (off 0) g a)
    (hb : Solves (off 1) g b) (hc : Solves tube g c) : ∃ F, Solves side g F := by
  have ba := difference (off_open 1) (off_open 0) hb ha
  have ca := difference tube_open (off_open 0) hc ha
  have bc := difference (off_open 1) tube_open hb hc
  have staysB (x : Space 3) (hx : x ∈ off 1) (t : ℂ) : update x 0 t ∈ off 1 := by
    simpa [off,update_of_ne] using hx
  have staysC (x : Space 3) (hx : x ∈ tube) (t : ℂ) : update x 0 t ∈ tube := by
    simpa [tube,update_of_ne] using hx
  have puncture (x : Space 3) (t : ℂ) (ht : t ≠ 0) : update x 0 t ∈ off 0 := by
    simpa [off] using ht
  have regularB := regularPart_hol 0 ((off_open 1).inter (off_open 0)) (off_open 1) ba
    (fun x hx t ht => ⟨staysB x hx t,puncture x t ht⟩)
  have regularC := regularPart_hol 0 (tube_open.inter (off_open 0)) tube_open ca
    (fun x hx t ht => ⟨staysC x hx t,puncture x t ht⟩)
  apply join (off_open 1) tube_open
    (correct (off_open 1) hb regularB) (correct tube_open hc regularC)
  intro x hx
  have entire : Differentiable ℂ (slice (b-c) x 0) :=
    fun t => slice_at (of_joint ((off_open 1).inter tube_open) bc)
      ⟨staysB x hx.1 t,staysC x hx.2 t⟩
  have eq := regularPart_sub 0 ((off_open 1).inter (off_open 0))
    (tube_open.inter (off_open 0)) ba ca
    (fun t ht => ⟨⟨staysB x hx.1 t,puncture x t ht⟩,staysC x hx.2 t,puncture x t ht⟩)
    entire (by intro t _; simp [sub_sub_sub_cancel_right])
  simp only [Pi.sub_apply] at eq ⊢
  linear_combination -eq

-- The remaining discrepancy on the overlap has a regular part in w.
-- The two agree over the tube, and hence throughout the connected
-- overlap by the identity theorem.
lemma join_main (a : Solves (off 0) g u) (b : Solves side g v) :
    ∃ F, Solves domain g F := by
  have hol := difference (off_open 0) side_open a b
  have overlap := remove 0 side_domain (Or.inr witness_tube)
  have staysA (x : Space 3) (hx : x ∈ off 0) (t : ℂ) : update x 1 t ∈ off 0 := by
    simpa [off,update_of_ne] using hx
  have reg := regularPart_hol 1 overlap.1 (off_open 0) hol (by
    intro x hx t ht
    exact ⟨staysA x hx t,Or.inl (by simpa [off] using ht)⟩)
  have eq : EqOn (regularPart 1 (u-v)) (u-v) (off 0 ∩ side) := by
    apply p025_l23 overlap (of_joint overlap.1 (reg.mono inter_subset_left))
      (of_joint overlap.1 hol) (show witness ∈ off 0 ∩ side from
        ⟨witness_off 0,Or.inr witness_tube⟩)
    filter_upwards [(off_open 0).mem_nhds (witness_off 0),tube_open.mem_nhds witness_tube]
      with x hx ht
    exact regularPart_eq 1 overlap.1 hol fun t =>
      ⟨staysA x hx t,Or.inr (by simpa [tube,update_of_ne] using ht)⟩
  apply join (off_open 0) side_open (correct (off_open 0) a reg) b
  intro x hx
  rw [Pi.sub_apply,eq hx,Pi.sub_apply,sub_sub_cancel]

lemma global_vanishing : Subsingleton (Dolbeault domain_open 0 1) := by
  apply (first_iff domain_open).mpr
  intro g smooth compatible
  have restrict {V : Set (Space 3)} (sub : V ⊆ domain) (exactOn : firstExact V) :
      ∃ f, Solves V g f :=
    exactOn g (fun i => (smooth i).mono sub) (fun i j => (compatible i j).mono sub)
  obtain ⟨a,ha⟩ := restrict subset_union_left (off_exact 0)
  obtain ⟨b,hb⟩ := restrict (fun _ hx => Or.inr (Or.inl hx)) (off_exact 1)
  obtain ⟨c,hc⟩ := restrict (fun _ hx => Or.inr (Or.inr hx)) tube_exact
  obtain ⟨v,hv⟩ := join_side ha hb hc
  exact join_main ha hv

-- The origin lies on the removed part of the axis. Every
-- neighborhood of it meets the nonzero locus of the first coordinate.
lemma zero_frontier : (0 : Space 3) ∈ frontier domain := by
  have dense := (p041_l37 (U := (univ : Set (Space 3))) (g := fun x => x 0)
    ⟨isOpen_univ,isConnected_univ⟩ (of_joint isOpen_univ (by fun_prop))
    (fun e => witness_off 0 (e (mem_univ witness)))).2
  have near : (0 : Space 3) ∈ closure domain :=
    closure_mono (fun _ hx => Or.inl hx.2) (dense (mem_univ 0))
  refine ⟨near,?_⟩
  rw [domain_open.interior_eq]
  norm_num [domain,side,off,tube,mem_ball,dist_eq_norm]

def small := ball (0 : Space 3) (1/4)
def localSet := domain ∩ UnitPolydisc 3
lemma local_open : IsOpen localSet := domain_open.inter isOpen_ball

lemma misses (x : Space 3) (hx : x ∈ localSet) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  rcases hx.1 with a|b|c
  · exact Or.inl a
  · exact Or.inr b
  have bound := dist_triangle (0 : ℂ) (x 2) 3
  rw [dist_zero_left,dist_zero_left] at bound
  norm_num at bound
  linarith [p013_l32.mp hx.2 2,mem_ball.mp c]

-- Move a circle of radius 1/2 in the first coordinate. Its rim
-- misses the axis for all centers in the smaller polydisc. Where
-- the second coordinate is nonzero the full disc misses the axis.
def shift (t : ℂ) : Space 3 := ![t/2,0,0]

lemma shift_hol : Differentiable ℂ shift := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [shift]

lemma stays_small {x : Space 3} (hx : x ∈ small) {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) 1) :
    x + shift t ∈ UnitPolydisc 3 := by
  have bound : ‖shift t‖ ≤ 1/2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num [shift,norm_div]
    linarith [mem_closedBall_zero_iff.mp ht]
  apply mem_ball_zero_iff.mpr
  linarith [norm_add_le x (shift t),mem_ball_zero_iff.mp hx]

lemma extension : patch localSet small (small ∩ off 1) := by
  have pos : (0 : ℝ) < 1/4 := by norm_num
  have test : (fun _ => (1/8 : ℂ)) ∈ small ∩ off 1 := by
    refine ⟨mem_ball_zero_iff.mpr ?_,by norm_num [off]⟩
    rw [pi_norm_lt_iff pos]
    intro i
    norm_num [norm_div]
  have sub : small ⊆ UnitPolydisc 3 := ball_subset_ball (by norm_num)
  refine ⟨isOpen_ball.inter (off_open 1),⟨_,test⟩,
    fun _ hx => ⟨⟨Or.inr (Or.inl hx.2),sub hx.1⟩,hx.1⟩,
    ⟨isOpen_ball,isConnected_ball pos⟩,fun f hol => ?_⟩
  refine ⟨average f shift,fun x hx => ?_,fun x hx => ?_⟩
  · apply DifferentiableAt.differentiableWithinAt
    apply average_diff local_open hol (fun _ _ => Eventually.of_forall shift_hol)
    intro t ht
    refine ⟨Or.inl ?_,stays_small hx (sphere_subset_closedBall ht)⟩
    have norm : ‖t‖ = 1 := by simpa [mem_sphere] using ht
    have size : ‖x 0‖ < 1/4 := (norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)
    change x 0 + t/2 ≠ 0
    intro e
    rw [eq_neg_of_add_eq_zero_left e,norm_neg,norm_div,norm] at size
    norm_num at size
  apply average_eq local_open hol (fun t _ => shift_hol t)
  · funext i; fin_cases i <;> simp [shift]
  intro t ht
  refine ⟨Or.inr (Or.inl ?_),stays_small hx.1 ht⟩
  change x 1 + 0 ≠ 0
  rw [add_zero]
  exact hx.2

lemma local_nonvanishing : ¬ Subsingleton (Dolbeault local_open 0 1) :=
  exercise_4_4_11_patch local_open extension (mem_ball_self (by norm_num : (0 : ℝ) < 1/4))
    0 1 misses

end LocalizationCounterexample

open LocalizationCounterexample in
theorem exercise_4_4_21_counterexample :
    ∃ (U : Set (Space 3)) (d : Chapter00.p006_l08 U) (p : Space 3) (r : Radius 3),
      p ∈ frontier U ∧
      (¬ Subsingleton (Dolbeault (d.1.inter (box_open p r)) 0 1)) ∧
      Subsingleton (Dolbeault d.1 0 1) := by
  refine ⟨domain,connected,0,⟨fun _ => 1,fun _ => one_pos⟩,zero_frontier,?_,global_vanishing⟩
  exact fun h => local_nonvanishing
    (Adapted.vanishing_congr (congrArg (domain ∩ ·) (p013_l21 0 one_pos)) h)

abbrev LocalNonvanishingNeedNotPersist := exercise_4_4_21_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
