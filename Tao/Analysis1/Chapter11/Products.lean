import Tao.Analysis1.Chapter11.IntegralLaws
import Tao.Analysis1.Chapter09.Uniform

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
variable {I : Set ℝ} {α f g l r a b : ℝ → ℝ} {t u M ε : ℝ}

theorem p299_l25 (s : Sandwich I f l r) (k : Sandwich I g a b) :
    Sandwich I (fun x => max (f x) (g x)) (fun x => max (l x) (a x)) (fun x => max (r x) (b x)) ∧
    ∀ x ∈ I, max (r x) (b x) - max (l x) (a x) ≤ (r x-l x)+(b x-a x) := by
  refine ⟨⟨s.left.op k.left max,s.right.op k.right max,
    fun x m => max_le_max (s.lo x m) (k.lo x m),fun x m => max_le_max (s.hi x m) (k.hi x m)⟩,?_⟩
  intro x m
  have v := (s.lo x m).trans (s.hi x m)
  have w := (k.lo x m).trans (k.hi x m)
  rw [max_def,max_def]; split_ifs <;> linarith
abbrev MaximumGapBySum := @p299_l25

theorem Has.max (h : Has α I f t) (k : Has α I g u) :
    StieltjesIntegrable α I (fun x => max (f x) (g x)) := by
  refine ⟨_,byGap h.pos ?_⟩
  intro ε d
  obtain ⟨l,r,s,e⟩ := h.gap (half_pos d)
  obtain ⟨a,b,v,z⟩ := k.gap (half_pos d)
  obtain ⟨q,w⟩ := p299_l25 s v
  refine ⟨_,_,q,?_⟩
  have A : PC I (r-l) := s.right.op s.left (·-·)
  have B : PC I (b-a) := v.right.op v.left (·-·)
  have C : PC I ((r-l)+(b-a)) := A.op B (·+·)
  rw [← pc_sub q.right q.left]
  refine lt_of_le_of_lt (pc_mono h.pos (q.right.op q.left (·-·)) C w) ?_
  rw [pc_add A B,pc_sub s.right s.left,pc_sub v.right v.left]; linarith

theorem exercise_11_4_4_hint (h : Has α I f t) : Has α I (-f) (-t) := h.neg
abbrev NegateToTransferCases := @exercise_11_4_4_hint

theorem Has.min (h : Has α I f t) (k : Has α I g u) :
    StieltjesIntegrable α I (fun x => min (f x) (g x)) := by
  obtain ⟨_,v⟩ := h.neg.max k.neg
  refine ⟨_,v.neg.congr ?_⟩
  intro x m; simp [Pi.neg_apply,max_neg_neg]

theorem theorem_11_4_3 (h : RI I f t) (k : RI I g u) :
    RiemannIntegrable I (fun x => max (f x) (g x)) ∧ RiemannIntegrable I (fun x => min (f x) (g x)) :=
  ⟨h.max k,h.min k⟩
abbrev IntegrableExtrema := @theorem_11_4_3

def plus (f : ℝ → ℝ) := fun x => max (f x) 0
def minus (f : ℝ → ℝ) := fun x => min (f x) 0
theorem Has.parts (h : Has α I f t) :
    StieltjesIntegrable α I (plus f) ∧ StieltjesIntegrable α I (minus f) ∧
    StieltjesIntegrable α I (fun x => |f x|) := by
  have z := Has.zero h.pos h.box (f := fun _ => 0) (by simp)
  obtain ⟨x,a⟩ := h.max z
  obtain ⟨y,b⟩ := h.min z
  refine ⟨⟨_,a⟩,⟨_,b⟩,_,(a.sub b).congr ?_⟩
  intro w _
  simp only [Pi.sub_apply,max_def,min_def,abs_eq_max_neg]; split_ifs <;> linarith

theorem corollary_11_4_4 (h : RI I f t) :
    RiemannIntegrable I (plus f) ∧ RiemannIntegrable I (minus f) ∧
    RiemannIntegrable I (fun x => |f x|) := h.parts
abbrev SignedPartsAndMagnitude := @corollary_11_4_4

theorem p301_l11 (h : Has α I f t) (d : 0 < ε) (v : ∀ x ∈ I, 0 ≤ f x ∧ f x ≤ M) :
    ∃ l r, Sandwich I f l r ∧ (∀ x ∈ I, 0 ≤ l x ∧ r x ≤ M) ∧ pc α I r - pc α I l < ε := by
  obtain ⟨l,r,s,k⟩ := h.gap d
  have a := s.left.op (pcC h.box 0) max
  have b := s.right.op (pcC h.box M) min
  refine ⟨_,_,⟨a,b,fun x m => max_le (s.lo x m) (v x m).1,
    fun x m => le_min (s.hi x m) (v x m).2⟩,fun _ _ => ⟨le_max_right _ _,min_le_right _ _⟩,?_⟩
  exact lt_of_le_of_lt (sub_le_sub (pc_mono h.pos b s.right fun _ _ => min_le_left _ _)
    (pc_mono h.pos s.left a fun _ _ => le_max_left _ _)) k
abbrev ClipStepSandwich := @p301_l11

theorem Has.mulPositive (h : Has α I f t) (k : Has α I g u)
    (v : ∀ x ∈ I, 0 ≤ f x) (w : ∀ x ∈ I, 0 ≤ g x) : StieltjesIntegrable α I (f*g) := by
  obtain ⟨M,m,A⟩ := h.bound.pos
  obtain ⟨N,n,B⟩ := k.bound.pos
  refine ⟨_,byGap h.pos ?_⟩
  intro ε d
  obtain ⟨l,r,s,e,x⟩ := p301_l11 h (div_pos (half_pos d) n)
    (fun z j => ⟨v z j,(abs_le.mp (A z j)).2⟩)
  obtain ⟨a,b,q,o,y⟩ := p301_l11 k (div_pos (half_pos d) m)
    (fun z j => ⟨w z j,(abs_le.mp (B z j)).2⟩)
  have L : PC I (l*a) := s.left.op q.left (·*·)
  have R : PC I (r*b) := s.right.op q.right (·*·)
  refine ⟨_,_,⟨L,R,fun z j => mul_le_mul (s.lo z j) (q.lo z j) (o z j).1 (v z j),
    fun z j => mul_le_mul (s.hi z j) (q.hi z j) (w z j) ((v z j).trans (s.hi z j))⟩,?_⟩
  have F : PC I (r-l) := s.right.op s.left (·-·)
  have G : PC I (b-a) := q.right.op q.left (·-·)
  have U := G.op G (fun z _ => M*z)
  have V := F.op F (fun z _ => N*z)
  rw [← pc_sub R L]
  refine lt_of_le_of_lt (pc_mono h.pos (show PC I (r*b-l*a) from R.op L (·-·))
    (U.op V (·+·)) ?_) ?_
  · intro z j
    simp only [Pi.sub_apply,Pi.mul_apply]
    have i := (q.lo z j).trans (q.hi z j)
    have p := (s.lo z j).trans (s.hi z j)
    nlinarith [mul_le_mul_of_nonneg_right (e z j).2 (sub_nonneg.mpr i),
      mul_le_mul_of_nonneg_right (i.trans (o z j).2) (sub_nonneg.mpr p)]
  change pc α I ((fun z => M*(b-a) z) + (fun z => N*(r-l) z)) < ε
  rw [pc_add U V,pc_scale G,pc_scale F,pc_sub q.right q.left,pc_sub s.right s.left]
  linarith [(lt_div_iff₀ n).mp x,(lt_div_iff₀ m).mp y]

theorem exercise_11_4_4 (h : Has α I f t) (k : Has α I g u) :
    StieltjesIntegrable α I (fun x => min (f x) (g x)) ∧
    StieltjesIntegrable α I (plus f * minus g) ∧ StieltjesIntegrable α I (minus f * plus g) ∧
    StieltjesIntegrable α I (minus f * minus g) := by
  obtain ⟨⟨_,p⟩,⟨_,r⟩,_⟩ := h.parts
  obtain ⟨⟨_,q⟩,⟨_,s⟩,_⟩ := k.parts
  have pos (f : ℝ → ℝ) (x : ℝ) (_ : x ∈ I) : 0 ≤ plus f x := le_max_right _ _
  have neg (f : ℝ → ℝ) (x : ℝ) (_ : x ∈ I) : 0 ≤ (-minus f) x := neg_nonneg.mpr (min_le_right _ _)
  obtain ⟨_,a⟩ := p.mulPositive s.neg (pos f) (neg g)
  obtain ⟨_,b⟩ := r.neg.mulPositive q (neg f) (pos g)
  obtain ⟨_,c⟩ := r.neg.mulPositive s.neg (neg f) (neg g)
  exact ⟨h.min k,⟨_,by simpa using a.neg⟩,⟨_,by simpa using b.neg⟩,⟨_,by simpa using c⟩⟩
abbrev MixedProductsBySign := @exercise_11_4_4

theorem Has.mul (h : Has α I f t) (k : Has α I g u) : StieltjesIntegrable α I (f*g) := by
  obtain ⟨_,p⟩ := h.parts.1
  obtain ⟨_,q⟩ := k.parts.1
  obtain ⟨_,a⟩ := p.mulPositive q (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _)
  obtain ⟨_,⟨_,b⟩,⟨_,d⟩,⟨_,e⟩⟩ := exercise_11_4_4 h k
  refine ⟨_,(((a.add b).add d).add e).congr ?_⟩
  intro x _
  have part (f : ℝ → ℝ) : plus f x + minus f x = f x := by
    simp [plus,minus,max_def,min_def]; split_ifs <;> linarith
  simp only [Pi.add_apply,Pi.mul_apply]
  conv_rhs => rw [← part f,← part g]
  ring

theorem theorem_11_4_5 (h : RI I f t) (k : RI I g u) : RiemannIntegrable I (f*g) := h.mul k
abbrev IntegrableProducts := @theorem_11_4_5

theorem exercise_11_4_2_hint {x y z : ℝ} (p : x < y) (h : ContinuousOn f (Icc x y))
    (k : ∀ w ∈ Icc x y, 0 ≤ f w) (v : RI (Icc x y) f t) (m : z ∈ Icc x y) (d : 0 < f z) :
    0 < t := by
  obtain ⟨δ,e,q⟩ := Chapter09.p260_l43 m (h z m) _ (half_pos d)
  let A := max x (z-δ/2)
  let B := min y (z+δ/2)
  have u : A < B := by
    simp only [A,B,max_lt_iff,lt_min_iff]; exact ⟨⟨p,by linarith [m.2]⟩,
      ⟨by linarith [m.1],by linarith⟩⟩
  have s : Icc A B ⊆ Icc x y := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have w := theorem_11_4_1_g (theorem_11_4_1_f (boxCC (a := A) (b := B))
    (f := fun _ => f z/2) (c := f z/2) (by simp)) boxCC s
  have l : width (Icc A B) = B-A := (edgeCC u.le).value id
  refine lt_of_lt_of_le (show 0 < f z/2 * width (Icc A B) by
    rw [l]; exact mul_pos (half_pos d) (sub_pos.mpr u)) (w.mono v ?_)
  intro a j
  by_cases b : a ∈ Icc A B
  · rw [indicator_of_mem b]
    have g := q a ⟨j,by linarith [(le_max_right x (z-δ/2)).trans b.1],
      by linarith [b.2.trans (min_le_right y (z+δ/2))]⟩
    linarith [(abs_le.mp g).1]
  rw [indicator_of_notMem b]; exact k a j
abbrev PositivePatchPositiveIntegral := @exercise_11_4_2_hint

theorem exercise_11_4_2 {x y : ℝ} (p : x < y) (h : ContinuousOn f (Icc x y))
    (k : ∀ w ∈ Icc x y, 0 ≤ f w) (v : RI (Icc x y) f 0) : ∀ z ∈ Icc x y, f z = 0 := by
  intro z m
  exact ((k z m).eq_or_lt.resolve_right (fun d => lt_irrefl _ (exercise_11_4_2_hint p h k v m d))).symm
abbrev VanishingNonnegativeContinuous := @exercise_11_4_2

end Tao.Analysis1.Chapter11
