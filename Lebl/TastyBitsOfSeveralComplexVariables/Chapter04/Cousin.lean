import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Dolbeault
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Filter Metric
open scoped ContDiff Topology Manifold
variable {n : ℕ} {U : Set (Space n)} {ι : Type*}

structure Cover (U : Set (Space n)) (ι : Type*) where
  W : ι → Set (Space n)
  op : ∀ i, IsOpen (W i)
  sub : ∀ i, W i ⊆ U
  hit : ∀ x ∈ U, ∃ i, x ∈ W i

variable {A : Cover U ι} {h : ι → ι → Space n → ℂ}

def additive (A : Cover U ι) (h : ι → ι → Space n → ℂ) :=
  (∀ i j x, x ∈ A.W i → x ∈ A.W j → h i j x + h j i x = 0) ∧
  ∀ i j k x, x ∈ A.W i → x ∈ A.W j → x ∈ A.W k → h i j x + h j k x + h k i x = 0

def definition_4_6_1 (A : Cover U ι) (h : ι → ι → Space n → ℂ) :=
  (∀ i j, DifferentiableOn ℂ (h i j) (A.W i ∩ A.W j)) ∧ additive A h
abbrev CousinIData := @definition_4_6_1

def p151_l34 (A : Cover U ι) (h : ι → ι → Space n → ℂ) :=
  ∃ f : ι → Space n → ℂ, (∀ i, DifferentiableOn ℂ (f i) (A.W i)) ∧
    ∀ i j, EqOn (fun x => f i x - f j x) (h i j) (A.W i ∩ A.W j)
abbrev CousinISolution := @p151_l34

theorem p152_l03 (A : Cover U ι) (f : ι → Space n → ℂ) :
    additive A (fun i j x => f i x - f j x) :=
  ⟨fun _ _ _ _ _ => by ring, fun _ _ _ _ _ _ _ => by ring⟩
abbrev DifferencesAreCocycles := @p152_l03

theorem p152_l05 (d : additive A h) (i) (x) (hx : x ∈ A.W i) : h i i x = 0 := by
  linear_combination d.1 i i x hx hx / 2
abbrev DiagonalVanishes := @p152_l05

theorem exercise_4_6_1_a :
    ∃ g : Fin 3 → Fin 3 → Space 1 → ℂ, (∀ i j, Differentiable ℂ (g i j)) ∧
      (∀ i j x, g i j x + g j i x = 0) ∧ g 0 1 0 + g 1 2 0 + g 2 0 0 ≠ 0 := by
  let u (i j : Fin 3) : ℂ := if i = 0 ∧ j = 1 then 1 else 0
  exact ⟨fun i j _ => u i j - u j i,fun _ _ => differentiable_const _,fun _ _ _ => by ring,
    by norm_num [u,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]⟩
abbrev SkewDataNeedNotBeCyclic := exercise_4_6_1_a

lemma subtract_edges (d : additive A h) {i j k x}
    (a : x ∈ A.W i) (b : x ∈ A.W j) (c : x ∈ A.W k) :
    h i k x - h j k x = h i j x := by
  linear_combination d.1 i k x a c - d.2 i j k x a b c

theorem exercise_4_6_1_b (d : additive A h) (x) (f : ℕ → ι) (m : ℕ)
    (t : ∀ k ≤ m, x ∈ A.W (f k)) (e : f m = f 0) :
    ∑ j ∈ Finset.range m, h (f j) (f (j+1)) x = 0 := by
  have r (k) (hk : k ≤ m) :
      ∑ j ∈ Finset.range k, h (f j) (f (j+1)) x = h (f 0) (f k) x := by
    induction k with
    | zero => simp [p152_l05 d _ _ (t 0 (Nat.zero_le _))]
    | succ k ih =>
      have w := (Nat.le_succ k).trans hk
      rw [Finset.sum_range_succ,ih w]
      linear_combination -(subtract_edges d (t 0 (Nat.zero_le _)) (t k w) (t (k+1) hk))
  rw [r m le_rfl,e,p152_l05 d _ _ (t 0 (Nat.zero_le _))]
abbrev AdditivePolygonIdentity := @exercise_4_6_1_b

-- Realize an open domain as a closed graph in one more real dimension.
-- The weights then need no uniform control at the domain boundary.
theorem lemma_4_6_4 (A : Cover U ι) (d : additive A h)
    (r : ∀ i j, ContDiffOn ℝ ∞ (h i j) (A.W i ∩ A.W j)) :
    ∃ f : ι → Space n → ℂ, (∀ i, ContDiffOn ℝ ∞ (f i) (A.W i)) ∧
      ∀ i j, EqOn (fun x => f i x - f j x) (h i j) (A.W i ∩ A.W j) := by
  have o : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨i,t⟩ := A.hit x hx
    exact mem_of_superset ((A.op i).mem_nhds t) (A.sub i)
  obtain ⟨u,e,du,_⟩ := o.exists_contDiff_support_eq (n := ⊤)
  let G := {p : Space n × ℝ | u p.1 * p.2 = 1}
  let X (x : Space n) := (x,(u x)⁻¹)
  have k : IsClosed G := isClosed_eq ((du.continuous.comp continuous_fst).mul continuous_snd)
    continuous_const
  have ne {x} (hx : x ∈ U) : u x ≠ 0 := show x ∈ support u by rwa [e]
  have hit : G ⊆ ⋃ i, Prod.fst ⁻¹' A.W i := by
    intro p hp
    have z : u p.1 ≠ 0 := fun t => by
      change u p.1 * p.2 = 1 at hp
      simp [t] at hp
    exact mem_iUnion.mpr (A.hit p.1 (by rw [← e]; exact z))
  obtain ⟨ρ,s⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space n × ℝ) k
    (fun i => Prod.fst ⁻¹' A.W i) (fun i => (A.op i).preimage continuous_fst) hit
  let v (i j : ι) (p : Space n × ℝ) := h i j p.1
  let f (i : ι) (x : Space n) := ∑ᶠ j, ρ j (X x) • v i j (X x)
  refine ⟨f,fun i x hx => ?_,fun i j x hx => ?_⟩
  · have a : ContDiffAt ℝ ∞ X x := contDiffAt_id.prodMk (du.contDiffAt.inv (ne (A.sub i hx)))
    have b : ContDiffAt ℝ ∞ (fun z => ∑ᶠ j, ρ j z • v i j z) (X x) := by
      apply ρ.contDiffAt_finsum
      intro j hj
      have t : x ∈ A.W j := s j hj
      exact ((r i j).contDiffAt (((A.op i).inter (A.op j)).mem_nhds
        ⟨hx,t⟩)).comp (X x) contDiffAt_fst
    exact (b.comp x a).contDiffWithinAt
  have y : X x ∈ G := mul_inv_cancel₀ (ne (A.sub i hx.1))
  unfold f
  dsimp only
  rw [← ρ.sum_finsupport_smul_eq_finsum _ (v i),← ρ.sum_finsupport_smul_eq_finsum _ (v j),
    ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ ρ.finsupport (X x), ρ k (X x) • h i j x := by
      apply Finset.sum_congr rfl
      intro k hk
      have t : X x ∈ support (ρ k) := (ρ.mem_finsupport _).mp hk
      rw [← smul_sub,← subtract_edges d hx.1 hx.2 (show x ∈ A.W k from s k (subset_closure t))]
    _ = _ := by rw [← Finset.sum_smul,ρ.sum_finsupport _ y,one_smul]
abbrev SmoothCousinByPartition := @lemma_4_6_4

lemma local_bar_agrees {W : Set (Space n)} {u v : Space n → ℂ} (o : IsOpen W)
    (a : ContDiffOn ℝ ∞ u W) (b : ContDiffOn ℝ ∞ v W)
    (d : DifferentiableOn ℂ (fun z => u z - v z) W) (i) :
    EqOn (B i u) (B i v) W := by
  intro x hx
  have t := (p132_l43 o ((a.sub b).of_le (by simp))).mp d x hx i
  rw [bar_sub ((a.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
    ((b.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))] at t
  exact sub_eq_zero.mp t

theorem p154_l06 (A : Cover U ι) {v : ι → Space n → ℂ}
    (s : ∀ i, ContDiffOn ℝ ∞ (v i) (A.W i))
    (e : ∀ i j, DifferentiableOn ℂ (fun z => v i z - v j z) (A.W i ∩ A.W j)) :
    ∃ g : FormOne n, (∀ l, ContDiffOn ℝ ∞ (g l) U) ∧ Compatible U g ∧
      ∀ i, Solves (A.W i) g (v i) := by
  choose g t using fun l : Fin n => glue A.W (fun i => B l (v i)) fun i j =>
    local_bar_agrees ((A.op i).inter (A.op j)) ((s i).mono inter_subset_left)
      ((s j).mono inter_subset_right) (e i j) l
  have r (i) : Solves (A.W i) g (v i) := ⟨s i,fun l => (t l i).symm⟩
  refine ⟨g,fun l x hx => ?_,fun i j x hx => ?_,r⟩
  · obtain ⟨k,hk⟩ := A.hit _ hx
    have a := (A.op k).mem_nhds hk
    exact (((smooth_bar (A.op k) (s k) l).contDiffAt a).congr_of_eventuallyEq
      ((t l k).eventuallyEq_of_mem a)).contDiffWithinAt
  obtain ⟨k,hk⟩ := A.hit _ hx
  exact p132_l50 (A.op k) (r k) i j hk
abbrev GlobalClosedFormFromLocalPotentials := @p154_l06

theorem theorem_4_6_5 (o : IsOpen U) (b : Subsingleton (Dolbeault o 0 1))
    (d : definition_4_6_1 A h) : p151_l34 A h := by
  obtain ⟨v,s,e⟩ := lemma_4_6_4 A d.2 fun i j => holo_smooth
    ((A.op i).inter (A.op j)) (d.1 i j)
  obtain ⟨g,r,t,q⟩ := p154_l06 A s fun i j => (d.1 i j).congr (e i j)
  obtain ⟨u,y⟩ := (first_iff o).mp b g r t
  exact ⟨fun i z => v i z - u z,fun i => p145_l03 (A.op i) (q i)
    (solve_restrict y (A.sub i)),fun i j z hz => by dsimp only; rw [sub_sub_sub_cancel_right]; exact e i j hz⟩
abbrev CousinIFromFirstVanishing := @theorem_4_6_5

theorem corollary_4_6_6 (a : Space n) (p : p022_l06 a U) (d : definition_4_6_1 A h) :
    p151_l34 A h := by
  obtain ⟨o,b⟩ := theorem_4_4_5 p 0 (q := 1) le_rfl
  exact theorem_4_6_5 o b d
abbrev CousinIOnPolydiscs := @corollary_4_6_6

theorem exercise_4_6_2 (o : IsOpen U)
    (sp : ∀ (A : Cover U U) h, definition_4_6_1 A h → p151_l34 A h) :
    Subsingleton (Dolbeault o 0 1) := by
  apply (first_iff o).mpr
  intro g d t
  have localSol (x : U) : ∃ W, IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧ ∃ f, Solves W g f := by
    obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o x.val x.property
    let R : Radius n := ⟨fun _ => r,fun _ => p⟩
    let T : Radius n := ⟨fun _ => r/2,fun _ => half_pos p⟩
    have sub : definition_1_1_1 x.val R ⊆ U := by
      intro y hy
      exact s (mem_ball.mpr ((dist_pi_lt_iff p).mpr fun i => hy i))
    exact ⟨_,box_open x.val T,fun i => mem_ball_self (T.property i),
      (subset_closure.trans (inside_box x.val (s := T) (r := R) (fun _ => half_lt_self p))).trans sub,
      primitive_one (s := T) (r := R) (fun _ => half_lt_self p) (fun i => (d i).mono sub)
        (fun i j => (t i j).mono sub)⟩
  choose W w m s f r using localSol
  let A : Cover U U := ⟨W,w,s,fun x hx => ⟨⟨x,hx⟩,m _⟩⟩
  obtain ⟨v,a,e⟩ := sp A (fun i j z => f i z - f j z) ⟨fun i j =>
    p145_l03 ((w i).inter (w j)) (solve_restrict (r i) inter_subset_left)
      (solve_restrict (r j) inter_subset_right),p152_l03 A f⟩
  obtain ⟨F,h⟩ := glue W (fun i z => f i z - v i z) (by
    intro i j x hx
    linear_combination -(e i j hx))
  have p (i) := (p145_l08 (b := f i) (K := ∅) (ε := 1) (w i) (r i) (a i) (by simp)).1
  refine ⟨F,fun x hx => ?_,fun l x hx => ?_⟩
  · let i : U := ⟨x,hx⟩
    have u := (w i).mem_nhds (m i)
    exact (((p i).1.contDiffAt u).congr_of_eventuallyEq
      ((h i).eventuallyEq_of_mem u)).contDiffWithinAt
  let i : U := ⟨x,hx⟩
  rw [bar_local ((h i).eventuallyEq_of_mem ((w i).mem_nhds (m i)))]
  exact (p i).2 l (m i)
abbrev FirstVanishingFromCousinI := @exercise_4_6_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
