import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Square
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Connectivity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter OnePoint Chapter01
open scoped Polynomial Topology

variable {X : Type*} {K : Set X} {A B : (X → ℂ) → Prop} {f g : X → ℂ}

def p210_l149 (K : Set X) (A : (X → ℂ) → Prop) (f : X → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ g, A g ∧ ∀ z ∈ K, dist (f z) (g z) < ε
abbrev Near := @p210_l149

structure LinearClass (A : (X → ℂ) → Prop) : Prop where
  zero : A (fun _ => 0)
  add : ∀ {f g}, A f → A g → A (fun z => f z + g z)
  scale : ∀ c : ℂ, ∀ {f}, A f → A (fun z => c * f z)

def boundedClass (K : Set X) (A : (X → ℂ) → Prop) :=
  ∀ f, A f → ∃ M : ℝ, ∀ z ∈ K, ‖f z‖ ≤ M

lemma nearSelf (h : A f) : p210_l149 K A f :=
  fun _ e => ⟨f,h,fun _ _ => by simpa using e⟩

lemma nearEq (h : p210_l149 K A f) (e : EqOn f g K) : p210_l149 K A g := by
  intro ε u
  obtain ⟨a,m,b⟩ := h ε u
  exact ⟨a,m,fun z hz => by rw [← e hz]; exact b z hz⟩

theorem exercise_9_2_1_c (h : p210_l149 K B f) (b : ∀ g, B g → p210_l149 K A g) :
    p210_l149 K A f := by
  intro ε e
  obtain ⟨g,hg,u⟩ := h _ (half_pos e)
  obtain ⟨a,m,v⟩ := b g hg _ (half_pos e)
  exact ⟨a,m,fun z hz => by linarith [dist_triangle (f z) (g z) (a z),u z hz,v z hz]⟩
abbrev ApproximationTransitivity := @exercise_9_2_1_c

lemma nearLimit {F : ℕ → X → ℂ} (h : ∀ n, p210_l149 K A (F n))
    (t : TendstoUniformlyOn F f atTop K) : p210_l149 K A f := by
  apply exercise_9_2_1_c (B := fun g => g ∈ range F)
  · intro ε e
    obtain ⟨i,b⟩ := (Metric.tendstoUniformlyOn_iff.mp t ε e).exists
    exact ⟨_,mem_range_self i,b⟩
  rintro _ ⟨n,rfl⟩; exact h n

lemma nearLinear (l : LinearClass A) : LinearClass (p210_l149 K A) := by
  refine ⟨nearSelf l.zero,?_,?_⟩
  · intro f g h j ε e
    obtain ⟨a,m,u⟩ := h _ (half_pos e)
    obtain ⟨b,n,v⟩ := j _ (half_pos e)
    exact ⟨_,l.add m n,fun z hz => by
      exact lt_of_le_of_lt (dist_add_add_le _ _ _ _) ((add_lt_add (u z hz) (v z hz)).trans_eq (add_halves ε))⟩
  intro c f h ε e
  obtain ⟨a,m,u⟩ := h (ε/(‖c‖+1)) (by positivity)
  refine ⟨_,l.scale c m,fun z hz => ?_⟩
  rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
  nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖c‖+1)).mp (u z hz),dist_nonneg (x := f z) (y := a z)]

lemma linearSum {ι : Type*} (l : LinearClass A) (s : Finset ι)
    (u : ι → X → ℂ) (m : ∀ i ∈ s, A (u i)) : A (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact l.add (m i (Finset.mem_insert_self ..)) (ih fun j hj => m j (Finset.mem_insert_of_mem hj))

theorem exercise_9_2_1_b {n : ℕ} (l : LinearClass A) (u : Fin n → X → ℂ)
    (m : ∀ i, p210_l149 K A (u i)) (c : Fin n → ℂ) :
    p210_l149 K A (fun z => ∑ i, c i * u i z) :=
  linearSum (nearLinear l) _ (fun i z => c i * u i z) fun i _ => (nearLinear l).scale _ (m i)
abbrev ApproximateLinearCombinations := @exercise_9_2_1_b

lemma nearBound (b : boundedClass K A) (h : p210_l149 K A f) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ K, ‖f z‖ ≤ M := by
  obtain ⟨a,m,t⟩ := h 1 one_pos
  obtain ⟨B,v⟩ := b a m
  refine ⟨|B|+1,by positivity,fun z hz => ?_⟩
  have j := t z hz
  rw [dist_eq_norm] at j
  linarith [norm_sub_norm_le (f z) (a z),v z hz,le_abs_self B]

lemma nearMul (b : boundedClass K A)
    (mul : ∀ a d, A a → A d → p210_l149 K A (fun z => a z*d z))
    (h : p210_l149 K A f) (j : p210_l149 K A g) : p210_l149 K A (fun z => f z*g z) := by
  apply exercise_9_2_1_c (B := p210_l149 K A)
  · intro ε e
    obtain ⟨M,v,w⟩ := nearBound b j
    obtain ⟨a,m,t⟩ := h (ε/2/M) (by positivity)
    obtain ⟨N,r,s⟩ := nearBound b (nearSelf m)
    obtain ⟨d,n,u⟩ := j (ε/2/N) (by positivity)
    refine ⟨_,mul a d m n,fun z hz => ?_⟩
    refine lt_of_le_of_lt (dist_triangle _ (a z*g z) _) ?_
    rw [dist_eq_norm,dist_eq_norm,← sub_mul,← mul_sub,norm_mul,norm_mul,
      ← dist_eq_norm,← dist_eq_norm]
    nlinarith [(lt_div_iff₀ v).mp (t z hz),(lt_div_iff₀ r).mp (u z hz),
      mul_le_mul_of_nonneg_left (w z hz) (dist_nonneg (x := f z) (y := a z)),
      mul_le_mul_of_nonneg_right (s z hz) (dist_nonneg (x := g z) (y := d z))]
  exact fun _ k => k

theorem exercise_9_2_1_a (b : boundedClass K A)
    (m : ∀ a d, A a → A d → A (fun z => a z*d z)) (h : p210_l149 K A f) (n : ℕ) :
    p210_l149 K A (fun z => f z^(n+1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ _ (n+1)]
    exact nearMul b (fun _ _ a d => nearSelf (m _ _ a d)) ih h
abbrev ApproximatePositivePowers := @exercise_9_2_1_a

def kernel (p z : ℂ) := (z-p)⁻¹

inductive p209_l22 (S : Set RiemannSphere) : (ℂ → ℂ) → Prop
  | const (c : ℂ) : p209_l22 S (fun _ => c)
  | coord : ∞ ∈ S → p209_l22 S id
  | pole (p : ℂ) : finPt p ∈ S → p209_l22 S (kernel p)
  | add {f g : ℂ → ℂ} : p209_l22 S f → p209_l22 S g → p209_l22 S (fun z => f z+g z)
  | mul {f g : ℂ → ℂ} : p209_l22 S f → p209_l22 S g → p209_l22 S (fun z => f z*g z)
abbrev Rat := p209_l22
variable {S T : Set RiemannSphere} {U : Set ℂ} {F : ℂ → ℂ}

lemma ratLinear (S) : LinearClass (Rat S) :=
  ⟨.const _,.add,fun c _ h => .mul (.const c) h⟩

lemma ratMono (s : S ⊆ T) (m : Rat S F) : Rat T F := by
  induction m with
  | const => exact .const _
  | coord h => exact .coord (s h)
  | pole p h => exact .pole p (s h)
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

lemma ratDiff (s : S ⊆ (finPt '' U)ᶜ) (m : Rat S F) : DifferentiableOn ℂ F U := by
  induction m with
  | const => exact differentiableOn_const _
  | coord => exact differentiableOn_id
  | pole p h =>
    exact (differentiableOn_id.sub_const p).inv fun z hz =>
      sub_ne_zero.mpr fun e => s h (mem_image_of_mem _ (e ▸ hz))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma ratBound (k : IsCompact U) (s : S ⊆ (finPt '' U)ᶜ) : boundedClass U (Rat S) :=
  fun _ h => k.exists_bound_of_continuousOn (ratDiff s h).continuousOn

lemma polyCompose {g : ℂ → ℂ} (h : Rat S g) (P : ℂ[X]) :
    Rat S (fun z => P.eval (g z)) := by
  induction P using Polynomial.induction_on' with
  | add p q a b => simp only [Polynomial.eval_add]; exact .add a b
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    apply p209_l22.mul (.const c)
    induction n with
    | zero => simp only [pow_zero]; exact .const _
    | succ n ih => simp only [pow_succ]; exact .mul ih h

theorem p209_l23 : Rat {∞} F ↔ ∃ P : ℂ[X], F = fun z => P.eval z := by
  refine ⟨fun m => ?_,?_⟩
  · induction m with
    | const c => exact ⟨.C c,by simp⟩
    | coord => exact ⟨.X,by ext; simp⟩
    | pole p h => simp [finPt] at h
    | add _ _ a b =>
      obtain ⟨P,rfl⟩ := a; obtain ⟨Q,rfl⟩ := b; exact ⟨P+Q,by simp⟩
    | mul _ _ a b =>
      obtain ⟨P,rfl⟩ := a; obtain ⟨Q,rfl⟩ := b; exact ⟨P*Q,by simp⟩
  rintro ⟨P,rfl⟩; exact polyCompose (S := {∞}) (.coord rfl) P
abbrev InfinityOnlyPolynomials := @p209_l23

theorem p211_l49 (p : ℂ) : Rat {finPt p} F ↔ ∃ P : ℂ[X], F = fun z => P.eval (kernel p z) := by
  refine ⟨fun m => ?_,?_⟩
  · induction m with
    | const c => exact ⟨.C c,by simp⟩
    | coord h => simp [finPt] at h
    | pole q h =>
      have e : q = p := OnePoint.coe_injective h
      exact ⟨.X,by simp [e]⟩
    | add _ _ a b =>
      obtain ⟨P,rfl⟩ := a; obtain ⟨Q,rfl⟩ := b; exact ⟨P+Q,by simp⟩
    | mul _ _ a b =>
      obtain ⟨P,rfl⟩ := a; obtain ⟨Q,rfl⟩ := b; exact ⟨P*Q,by simp⟩
  rintro ⟨P,rfl⟩; exact polyCompose (S := {finPt p}) (.pole p rfl) P
abbrev SinglePoleForm := @p211_l49

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
