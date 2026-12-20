import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Reinhardt
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.CartanThullen
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Consequences
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Products

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter
open scoped Topology
variable {n : ℕ} {U K : Set (Space n)}

-- A slightly larger positive corner is available even on a coordinate stratum.
lemma larger_corner (h : p025_l06 U) {z} (hz : z ∈ U) :
    ∃ w ∈ U, ∀ i, ‖z i‖ < ‖w i‖ := by
  rw [p025_l08 h] at hz
  obtain ⟨r,hr⟩ := mem_iUnion.mp hz
  obtain ⟨s,hs⟩ := mem_iUnion.mp hr
  let w : Space n := fun i => ((‖z i‖ + r.val i) / 2 : ℝ)
  have e (i) : ‖w i‖ = (‖z i‖ + r.val i) / 2 := by
    have := r.property i
    simp only [w,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity :
      0 < (‖z i‖ + r.val i) / 2)]
  have l (i) : ‖z i‖ < r.val i := mem_ball_zero_iff.mp (hs i)
  exact ⟨w,s (fun i => mem_ball_zero_iff.mpr (by rw [e]; linarith [l i])),
    fun i => by rw [e]; linarith [l i]⟩

private lemma corner_box (h : p025_l06 U) {z} (hz : z ∈ U) :
    ∃ r, z ∈ definition_1_1_1 0 r ∧ closure (definition_1_1_1 0 r) ⊆ U := by
  obtain ⟨w,hw,l⟩ := larger_corner h hz
  let r : Radius n := ⟨fun i => ‖w i‖,fun i => (norm_nonneg _).trans_lt (l i)⟩
  refine ⟨r,fun i => mem_ball_zero_iff.mpr (l i),?_⟩
  rw [closed_box]
  intro y hy
  exact h.2 w hw y fun i => by simpa [r] using hy i

-- Compact induction combines finitely many positive majorants. Translating
-- the polynomial tests by the same small vector at every point of K gives
-- interior convergence at the hull, not merely convergence at one point.
private lemma series_on_hull {ι : Type*} (h : p025_l06 U) (k : p090_l48 K U)
    {x} (hx : x ∈ closure (definition_2_6_1 U K))
    (a : ι → ℂ) (m : ι → MultiIndex n)
    (s : ∀ z ∈ U, Summable fun j => ‖a j * p018_l35 z (m j)‖) :
    x ∈ interior {z | Summable fun j => ‖a j * p018_l35 z (m j)‖} := by
  let T (j) (z) := a j * p018_l35 z (m j)
  let P (A : Set (Space n)) := ∃ b : ι → ℝ, Summable b ∧ (∀ j, 0 ≤ b j) ∧
    ∀ᶠ v in 𝓝 (0 : Space n), ∀ z ∈ A, ∀ j, ‖T j (z+v)‖ ≤ b j
  have q : P (closure K) := by
    apply k.1.induction_on (p := P)
    · exact ⟨fun _ => 0,summable_zero,fun _ => le_rfl,by simp⟩
    · rintro A B sub ⟨b,hb,nb,bd⟩
      exact ⟨b,hb,nb,bd.mono fun _ l y hy => l y (sub hy)⟩
    · rintro A B ⟨b,hb,nb,bd⟩ ⟨c,hc,nc,cd⟩
      refine ⟨_,hb.add hc,fun j => add_nonneg (nb j) (nc j),?_⟩
      filter_upwards [bd,cd] with v u w
      rintro z (hz|hz) j
      · exact (u z hz j).trans (le_add_of_nonneg_right (nc j))
      · exact (w z hz j).trans (le_add_of_nonneg_left (nb j))
    · intro z hz
      obtain ⟨w,hw,l⟩ := larger_corner h (k.2 hz)
      let B := definition_1_1_1 0
        (⟨fun i => ‖w i‖,fun i => (norm_nonneg _).trans_lt (l i)⟩ : Radius n)
      have bz : z ∈ B := fun i => mem_ball_zero_iff.mpr (l i)
      obtain ⟨δ,hd,inc⟩ := Metric.isOpen_iff.mp (box_open _ _) z bz
      refine ⟨ball z (δ/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hd)),
        _,s w hw,fun _ => norm_nonneg _,?_⟩
      filter_upwards [ball_mem_nhds 0 (half_pos hd)] with v hv
      intro y hy j
      have yv : y+v ∈ B := inc (mem_ball.mpr (by
        have t := dist_triangle (y+v) y z
        rw [show dist (y+v) y = ‖v‖ by rw [dist_eq_norm,add_sub_cancel_left]] at t
        linarith [mem_ball_zero_iff.mp hv,mem_ball.mp hy]))
      unfold T; rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (dominates _ w
        (fun i => (mem_ball_zero_iff.mp (yv i)).le) (m j)) (norm_nonneg _)
  obtain ⟨b,hb,_,bd⟩ := q
  apply mem_interior_iff_mem_nhds.mpr
  have lim : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun y => y-x) x by fun_prop).tendsto
  filter_upwards [lim.eventually bd] with y hy
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
  intro j
  let g (z : Space n) := T j (z + (y-x))
  have d : Differentiable ℂ g := by unfold g T p018_l35; fun_prop
  have t : definition_2_6_1 U K ⊆ {z | ‖g z‖ ≤ b j} := fun _ hz =>
    hz.2 g d.differentiableOn _ (fun z h => hy z (subset_closure h) j)
  have u : ‖g x‖ ≤ b j := closure_minimal t (isClosed_le d.continuous.norm continuous_const) hx
  simpa [g,T,add_comm] using u

private lemma convergence_hull (h : p025_l06 U) {a : MultiIndex n → ℂ}
    (e : U = p023_l105 a) : p098_l96 U := by
  refine ⟨h.1,fun K k => ⟨hull_bound_norm k,fun x hx => ?_⟩⟩
  have s (z) (hz : z ∈ U) : Summable fun j => ‖a j * p018_l35 z j‖ :=
    interior_subset (s := {z | Summable fun j => ‖a j * p018_l35 z j‖}) (show z ∈ p023_l105 a by rwa [← e])
  rw [e]
  exact series_on_hull h k hx a id s

theorem exercise_2_6_21 (h : p025_l06 U) :
    definition_2_1_1 U ↔ ∃ a : MultiIndex n → ℂ, U = p023_l105 a := by
  refine ⟨fun d => ?_,fun ⟨_,e⟩ => theorem_2_6_3_iii_i (convergence_hull h e)⟩
  have hol : p098_l96 U := by
    by_cases p : U = univ
    · subst U; exact (p100_l03 n).1
    exact (theorem_2_6_3 h.1 p).2.mp ((theorem_2_6_3 h.1 p).1.mp d)
  obtain ⟨f,df,block⟩ := exercise_2_6_15 hol
  let a := p022_l31 f 0
  let V := p023_l105 a
  let g (z : Space n) := ∑' j, p019_l30 a 0 z j
  have t (z) (hz : z ∈ U) : p019_l57 a 0 z (f z) := by
    obtain ⟨r,hr,s⟩ := corner_box h hz
    exact (theorem_1_2_1 (df.continuousOn.mono s)
      (of_joint (box_open _ _) (df.mono (subset_closure.trans s)))).1 z hr
  have sub : U ⊆ V := interior_maximal (fun z hz => by
    simpa [p019_l30] using (t z hz).summable.norm) h.1.1
  obtain ⟨z,hz⟩ := h.1.2.nonempty
  have q := proposition_1_2_6 a ⟨z,sub hz⟩
  have dg : DifferentiableOn ℂ g V := by
    intro w hw
    obtain ⟨r,hr,s⟩ := corner_box q hw
    have v : ∀ y ∈ definition_1_1_1 0 r, p019_l57 a 0 y (g y) := by
      intro y hy
      have c : Summable fun j => ‖a j * p018_l35 y j‖ := interior_subset (s := {z | Summable fun j => ‖a j * p018_l35 z j‖}) (s (subset_closure hy))
      exact (show Summable (p019_l30 a 0 y) by
        rw [← summable_norm_iff]; simpa [p019_l30] using c).hasSum
    have b := box_open (0 : Space n) r
    exact ((joint b (exercise_1_2_2 v)).differentiableAt (b.mem_nhds hr)).differentiableWithinAt
  exact ⟨a,Subset.antisymm sub (block V q.1 z ⟨hz,sub hz⟩ g dg
    ((eventually_mem_set.mpr (h.1.1.mem_nhds hz)).mono fun y hy => (t y hy).tsum_eq))⟩
abbrev SingleSeriesCharacterization := @exercise_2_6_21

lemma weighted_hull (h : p025_l06 U) (k : p090_l48 K U)
    {x} (hx : x ∈ closure (definition_2_6_1 U K))
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) {β : ℝ} (s : U ⊆ p102_l25 a β) :
    x ∈ p102_l25 a β := by
  rw [← (exercise_2_6_19 a ha β).2]
  exact series_on_hull h k hx (fun j : ℕ => (Real.exp (-((j:ℝ)*β)) : ℂ))
    (fun j i => ⌈(j:ℝ) * a i⌉₊) (fun z hz =>
      ((exercise_2_6_19 a ha β).1 z |>.mpr (s hz)).norm)

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
