import Tao.Analysis1.Chapter11.Sums
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical
variable {I J K : Set ℝ} {P : Finset (Set ℝ)} {α f g l r : ℝ → ℝ} {t u c : ℝ}

theorem Has.add (h : Has α I f t) (k : Has α I g u) : Has α I (f+g) (t+u) := by
  apply byApprox h.pos
  intro ε e
  obtain ⟨a,b,s,x,y⟩ := h.approx (half_pos e)
  obtain ⟨d,q,v,m,n⟩ := k.approx (half_pos e)
  refine ⟨a+d,b+q,⟨s.left.op v.left (·+·),s.right.op v.right (·+·),
    fun z j => add_le_add (s.lo z j) (v.lo z j),fun z j => add_le_add (s.hi z j) (v.hi z j)⟩,?_,?_⟩
  · rw [pc_add s.left v.left]; linarith
  rw [pc_add s.right v.right]; linarith

theorem exercise_11_4_1_hint_pos (h : Has α I f t) (d : 0 < c) :
    Has α I (fun x => c*f x) (c*t) := by
  apply byApprox h.pos
  intro ε e
  obtain ⟨l,r,s,a,b⟩ := h.approx (div_pos e d)
  refine ⟨fun x => c*l x,fun x => c*r x,⟨s.left.op s.left (fun x _ => c*x),
    s.right.op s.right (fun x _ => c*x),fun x m => mul_le_mul_of_nonneg_left (s.lo x m) d.le,
    fun x m => mul_le_mul_of_nonneg_left (s.hi x m) d.le⟩,?_,?_⟩
  · rw [pc_scale s.left]; have := mul_lt_mul_of_pos_left a d
    rwa [mul_sub,mul_div_cancel₀ _ d.ne'] at this
  rw [pc_scale s.right]; have := mul_lt_mul_of_pos_left b d
  rwa [mul_add,mul_div_cancel₀ _ d.ne'] at this
abbrev PositiveIntegralFactor := @exercise_11_4_1_hint_pos

theorem Has.neg (h : Has α I f t) : Has α I (-f) (-t) := by
  apply byApprox h.pos
  intro ε e
  obtain ⟨l,r,s,a,b⟩ := h.approx e
  have negPC (g : ℝ → ℝ) (k : PC I g) : pc α I (-g) = -pc α I g := by
    simpa only [neg_one_mul,Pi.neg_def] using pc_scale k α (-1)
  refine ⟨-r,-l,⟨s.right.op s.right (fun x _ => -x),s.left.op s.left (fun x _ => -x),
    fun z m => neg_le_neg (s.hi z m),fun z m => neg_le_neg (s.lo z m)⟩,?_,?_⟩
  · rw [negPC _ s.right]; linarith
  rw [negPC _ s.left]; linarith

theorem exercise_11_4_1_hint_special (h : Has α I f t) :
    Has α I (fun x => -1*f x) (-1*t) ∧ Has α I (fun x => 0*f x) (0*t) := by
  constructor
  · simpa [Pi.neg_def] using h.neg
  rw [zero_mul]
  exact Has.zero h.pos h.box (by simp)
abbrev MinusOneAndZeroFactors := @exercise_11_4_1_hint_special

theorem Has.scale (h : Has α I f t) (c : ℝ) : Has α I (fun x => c*f x) (c*t) := by
  rcases lt_trichotomy 0 c with d|rfl|d
  · exact exercise_11_4_1_hint_pos h d
  · exact (exercise_11_4_1_hint_special h).2
  simpa [Pi.neg_def] using (exercise_11_4_1_hint_pos h (neg_pos.mpr d)).neg

theorem Has.sub (h : Has α I f t) (k : Has α I g u) : Has α I (f-g) (t-u) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Has.nonneg (h : Has α I f t) (e : ∀ x ∈ I, 0 ≤ f x) : 0 ≤ t :=
  (Has.zero h.pos h.box (f := fun _ => 0) (by simp)).mono h e

theorem Has.extend (h : Has α I f t) (j : Box J) (s : I ⊆ J) (w : PositiveOn α J) :
    Has α J (I.indicator f) t := by
  apply byApprox w
  intro ε e
  obtain ⟨l,r,k,a,b⟩ := h.approx e
  obtain ⟨u,x⟩ := pc_extend k.left j s α
  obtain ⟨v,y⟩ := pc_extend k.right j s α
  refine ⟨_,_,⟨u,v,?_,?_⟩,a.trans_eq x.symm,y.trans_lt b⟩
  · intro z m; by_cases p : z ∈ I <;> simp [indicator,p]; exact k.lo z p
  intro z m; by_cases p : z ∈ I <;> simp [indicator,p]; exact k.hi z p

theorem Has.restrict (h : Has α I f t) (j : Box J) (s : J ⊆ I) :
    Has α J f (lower α J f) := by
  apply byGap (h.pos.sub s)
  intro ε e
  obtain ⟨l,r,k,a⟩ := h.gap e
  have u := k.left.restrict j s
  have v := k.right.restrict j s
  refine ⟨l,r,⟨u,v,fun x m => k.lo x (s m),fun x m => k.hi x (s m)⟩,?_⟩
  obtain ⟨p,q⟩ := pc_extend (show PC J (r-l) from v.op u (·-·)) h.box s α
  have b := pc_mono h.pos p (show PC I (r-l) from k.right.op k.left (·-·)) (by
    intro x m; by_cases n : x ∈ J
    · simp [n]
    simp [n]; exact (k.lo x m).trans (k.hi x m))
  rw [q,pc_sub v u,pc_sub k.right k.left] at b
  exact b.trans_lt a

theorem Has.sum (h : Has α I f t) (p : Part I P) : t = ∑ J ∈ P, lower α J f := by
  have aux (l r) (k : Sandwich I f l r) :
      pc α I l ≤ ∑ J ∈ P, lower α J f ∧ ∑ J ∈ P, lower α J f ≤ pc α I r := by
    rw [pc_sum p k.left,pc_sum p k.right]
    constructor <;> apply Finset.sum_le_sum <;> intro J j
    · exact (Has.step (h.pos.sub (p.sub J j)) (k.left.restrict (p.cell J j) (p.sub J j))).mono
        (h.restrict (p.cell J j) (p.sub J j)) (fun x m => k.lo x (p.sub J j m))
    exact (h.restrict (p.cell J j) (p.sub J j)).mono
      (Has.step (h.pos.sub (p.sub J j)) (k.right.restrict (p.cell J j) (p.sub J j)))
      (fun x m => k.hi x (p.sub J j m))
  apply le_antisymm <;> apply closeOrder <;> intro ε e <;>
    obtain ⟨l,r,s,a,b⟩ := h.approx e <;> linarith [(aux l r s).1,(aux l r s).2]

theorem Has.pair (h : Has α I f t) (p : Part I {J,K}) (d : Disjoint J K)
    (l : Has α J f u) (r : Has α K f c) : t = u+c := by
  by_cases a : J = K
  · subst K; rw [disjoint_self] at d; subst J
    have z := l.unique (Has.small l.pos subsingleton_empty f)
    rw [z, zero_add, ← r.low]
    simpa using h.sum p
  simpa [a,l.low,r.low] using h.sum p

theorem Has.join (h : Has α J f t) (k : Has α K f u) (i : Box I) (w : PositiveOn α I)
    (s : J ∪ K = I) (d : Disjoint J K) : Has α I f (t+u) := by
  subst I
  apply ((h.extend i subset_union_left w).add (k.extend i subset_union_right w)).congr
  intro x m
  rcases m with m|m
  · simp [m,show x ∉ K from fun u => disjoint_left.mp d m u]
  simp [m,show x ∉ J from fun u => disjoint_left.mp d u m]

theorem theorem_11_4_1_a (h : RI I f t) (k : RI I g u) : RI I (f+g) (t+u) := h.add k
abbrev RiemannAdd := @theorem_11_4_1_a
theorem theorem_11_4_1_b (h : RI I f t) (c : ℝ) : RI I (fun x => c*f x) (c*t) := h.scale c
abbrev RiemannScale := @theorem_11_4_1_b
theorem theorem_11_4_1_c (h : RI I f t) (k : RI I g u) : RI I (f-g) (t-u) := h.sub k
abbrev RiemannSubtract := @theorem_11_4_1_c
theorem theorem_11_4_1_d (h : RI I f t) (e : ∀ x ∈ I, 0 ≤ f x) : 0 ≤ t := h.nonneg e
abbrev RiemannNonnegative := @theorem_11_4_1_d
theorem theorem_11_4_1_e (h : RI I f t) (k : RI I g u) (e : Below I g f) : u ≤ t := k.mono h e
abbrev RiemannCompare := @theorem_11_4_1_e
theorem theorem_11_4_1_f (i : Box I) (e : ∀ x ∈ I, f x = c) : RI I f (c * width I) :=
  Has.const (positiveId I) i e
abbrev RiemannConstant := @theorem_11_4_1_f
theorem theorem_11_4_1_g (h : RI I f t) (j : Box J) (s : I ⊆ J) : RI J (I.indicator f) t :=
  h.extend j s (positiveId J)
abbrev RiemannZeroExtension := @theorem_11_4_1_g
theorem theorem_11_4_1_h (h : RI I f t) (p : Part I {J,K}) (d : Disjoint J K) :
    ∃ x y, RI J f x ∧ RI K f y ∧ t = x+y := by
  have l := h.restrict (p.cell J (by simp)) (p.sub J (by simp))
  have r := h.restrict (p.cell K (by simp)) (p.sub K (by simp))
  exact ⟨_,_,l,r,h.pair p d l r⟩
abbrev RiemannSplit := @theorem_11_4_1_h

theorem exercise_11_4_1 (h : RI I f t) (k : RI I g u) :
    RI I (f+g) (t+u) ∧ (∀ c : ℝ, RI I (fun x => c*f x) (c*t)) ∧ RI I (f-g) (t-u) ∧
    ((∀ x ∈ I, 0 ≤ f x) → 0 ≤ t) ∧ (Below I g f → u ≤ t) ∧
    (∀ c, (∀ x ∈ I, f x = c) → t = c * width I) ∧
    (∀ J, Box J → I ⊆ J → RI J (I.indicator f) t) ∧
    (∀ J K, Part I {J,K} → Disjoint J K → ∃ x y, RI J f x ∧ RI K f y ∧ t = x+y) :=
  ⟨h.add k,h.scale,h.sub k,h.nonneg,k.mono h,fun _ e => h.unique (theorem_11_4_1_f h.box e),
    fun _ => theorem_11_4_1_g h,fun _ _ => theorem_11_4_1_h h⟩
abbrev RiemannLawsTogether := @exercise_11_4_1

theorem exercise_11_4_3 (h : RI I f t) (p : Part I P) :
    (∀ J ∈ P, RI J f (lower id J f)) ∧ t = ∑ J ∈ P, lower id J f :=
  ⟨fun J j => h.restrict (p.cell J j) (p.sub J j),h.sum p⟩
abbrev IntegrateFinitePartition := @exercise_11_4_3

end Tao.Analysis1.Chapter11
