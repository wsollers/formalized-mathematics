import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ArcTest

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Metric
open scoped Topology

namespace DiscChains
variable {n : ℕ} {U X : Set (Space n)} {P : Space n → Prop} {x : Space n}

/-- Test a property on discs at every point of an analytic set.
The test makes the property locally constant in the relative topology. -/
lemma relative (a : EquationsAt x X) (m : x ∈ X)
    (h : ∀ z, ArcTest X P z) (p : P x) : ∀ᶠ z in 𝓝 x, z ∈ X → P z := by
  let T (z : Space n) := z + x
  have d : Differentiable ℂ T := by unfold T; fun_prop
  have zero : T 0 = x := zero_add _
  have valid := criterion n (T ⁻¹' X) (P ∘ T)
    (pull (by rwa [zero]) (.of_forall d)) (show T 0 ∈ X by rwa [zero])
    (.of_forall fun z => reparametrize T d (h _)) (by simpa [zero] using p)
  have back : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := x))).tendsto x
  filter_upwards [back.eventually valid] with z e
  simpa [T] using e

lemma piece (a : Subvariety U X) (h : ∀ z, ArcTest X P z) :
    Subvariety U {z ∈ X | P z} := by
  refine ⟨a.1,fun _ i => a.2.1 i.1,fun x u => ?_⟩
  by_cases m : x ∈ X
  · have eq := a.2.2 x u
    by_cases p : P x
    · exact LocalElimination.changeSet eq ((relative eq m h p).mono
        fun _ e => ⟨fun i => ⟨i,e i⟩,fun i => i.1⟩)
    have opp : ∀ z, ArcTest X (fun w => ¬ P w) z :=
      fun z γ e d => (h z γ e d).mono fun _ iff => not_congr iff
    apply LocalElimination.changeSet LocalElimination.empty
    filter_upwards [relative eq m opp p] with z f
    exact iff_of_false (notMem_empty _) (fun i => f i.1 i.2)
  have out : x ∈ (closure X)ᶜ := fun t => m (p183_l15 a ⟨u,t⟩)
  apply LocalElimination.changeSet LocalElimination.empty
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem out] with z hz
  exact iff_of_false (notMem_empty _) (fun i => hz (subset_closure i.1))

lemma propagate (a : Subvariety U X) (ir : ¬ p193_l15 U X)
    (h : ∀ z, ArcTest X P z) (m : x ∈ X) (p : P x) : ∀ y ∈ X, P y := by
  intro y hy
  by_contra f
  have opp : ∀ z, ArcTest X (fun w => ¬ P w) z :=
    fun z γ e d => (h z γ e d).mono fun _ iff => not_congr iff
  apply ir
  refine ⟨a,_,_,piece a h,piece a opp,?_,fun sub => (sub ⟨m,p⟩).2 p,fun sub => f (sub ⟨hy,f⟩).2⟩
  ext z
  simp only [mem_union,mem_setOf_eq]
  tauto


/-- One link uses a nonconstant disc, with both endpoints in its open image. -/
def Link (X : Set (Space n)) (x y : Space n) :=
  ∃ γ : ℂ → Space n, AnalyticDisc γ ∧ MapsTo γ (ball 0 1) X ∧
    x ∈ γ '' ball 0 1 ∧ y ∈ γ '' ball 0 1

lemma reverse {y : Space n} (h : Link X x y) : Link X y x := by
  obtain ⟨f,d,m,a,b⟩ := h
  exact ⟨f,d,m,b,a⟩

lemma reachable (p : Space n) (x : Space n) : ArcTest X (Relation.ReflTransGen (Link X) p) x := by
  rintro γ rfl h
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  let f (z : ℂ) := γ (r*z)
  have scale (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : (r:ℂ)*z ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg pos.le]
    exact mul_lt_of_lt_one_right pos (mem_ball_zero_iff.mp hz)
  have d : DifferentiableOn ℂ f (ball 0 1) := fun z hz =>
    ((sub (scale z hz)).1.comp z (show DifferentiableAt ℂ (fun w => (r:ℂ)*w) z by fun_prop)).differentiableWithinAt
  have maps : MapsTo f (ball 0 1) X := fun z hz => (sub (scale z hz)).2
  filter_upwards [ball_mem_nhds (0:ℂ) pos] with u hu
  by_cases eq : γ 0 = γ u
  · rw [eq]
  have nz : (r:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have a : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have b : u / (r:ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le,div_lt_one pos]
    exact mem_ball_zero_iff.mp hu
  have q : f (u / r) = γ u := by simp [f,mul_div_cancel₀ _ nz]
  have e : f 0 = γ 0 := by simp [f]
  have link : Link X (γ 0) (γ u) :=
    ⟨f,⟨d,0,a,_,b,by rwa [e,q]⟩,maps,⟨_,a,e⟩,⟨_,b,q⟩⟩
  exact ⟨fun path => path.tail (reverse link),fun path => path.tail link⟩

end DiscChains

/-- The forward implication. Reflexive transitive closure records a finite
chain, allowing the empty chain when the endpoints agree. -/
theorem exercise_6_7_9_forward {n : ℕ} {U X : Set (Space n)} (a : Subvariety U X)
    (ir : ¬ p193_l15 U X) {p q : Space n} (hp : p ∈ X) (hq : q ∈ X) :
    Relation.ReflTransGen (DiscChains.Link X) p q :=
  DiscChains.propagate a ir (DiscChains.reachable p) hp .refl q hq

abbrev IrreducibleDiscChains := @exercise_6_7_9_forward


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
