import Zorich.MathematicalAnalysis1.Chapter01.Classification
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.Basic

/-! §1.3.5, Exercises 9–10. Invariance concerns one transformation, not its closure. -/

namespace Zorich.MathematicalAnalysis1.Chapter01

open Set Function
open scoped NNReal

variable {X : Type*}

theorem p046_l15 (f : X → X) (S : Set X) : f '' S ⊆ S ↔ MapsTo f S S := image_subset_iff

theorem exercise_1_3_9_a [AddCommMonoid X] (v : X) (S : Set X) :
    (fun x => x+v) '' S ⊆ S ↔ S = ⋃ x ∈ S, range (fun n : ℕ => x + n • v) := by
  constructor
  · intro h
    ext y
    simp only [mem_iUnion,mem_range]
    constructor
    · exact fun hy => ⟨y,hy,0,by simp⟩
    · rintro ⟨x,hx,n,rfl⟩
      induction n with
      | zero => simpa using hx
      | succ n ih => exact h ⟨_, ih, by simp [succ_nsmul, add_assoc]⟩
  · rintro e _ ⟨x,hx,rfl⟩
    rw [e] at hx ⊢
    simp only [mem_iUnion,mem_range] at hx ⊢
    obtain ⟨y,hy,n,rfl⟩ := hx
    exact ⟨y,hy,n+1,by simp [succ_nsmul,add_assoc]⟩

def orbitBoth (e : X ≃ X) (x : X) :=
  range (fun n : ℕ => (⇑e)^[n] x) ∪ range (fun n : ℕ => (⇑e.symm)^[n] x)

theorem exercise_1_3_9_b (e : X ≃ X) (I : Set X) :
    e '' I = I ↔ I = ⋃ x ∈ I, orbitBoth e x := by
  constructor
  · intro h
    have forward (x : X) (hx : x ∈ I) : e x ∈ I := h ▸ mem_image_of_mem e hx
    have backward (x : X) (hx : x ∈ I) : e.symm x ∈ I := by
      rw [← h] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      simpa using hy
    ext y
    rw [mem_iUnion₂]
    constructor
    · exact fun hy => ⟨y,hy,.inl ⟨0,rfl⟩⟩
    · rintro ⟨x,hx,⟨n,rfl⟩ | ⟨n,rfl⟩⟩
      · induction n with
        | zero => exact hx
        | succ n ih => dsimp only; rw [iterate_succ_apply']; exact forward _ ih
      · induction n with
        | zero => exact hx
        | succ n ih => dsimp only; rw [iterate_succ_apply']; exact backward _ ih
  · intro h
    have inc {x : X} (hx : x ∈ I) {y : X} (hy : y ∈ orbitBoth e x) : y ∈ I := by
      rw [h]; exact mem_iUnion₂.mpr ⟨x,hx,hy⟩
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; exact inc hx (.inl ⟨1,rfl⟩)
    · exact fun x hx => ⟨e.symm x,inc hx (.inr ⟨1,rfl⟩),e.apply_symm_apply x⟩

abbrev p046_l21 (f : X → X) := IsFixedPt f

private theorem betweenIsometries [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (u s v : X → X) (k : ℝ≥0) (hk : k < 1) (hu : Isometry u) (hv : Isometry v)
    (hs : ∀ x y, dist (s x) (s y) = k * dist x y) :
    ∃! p, (u ∘ s ∘ v) p = p := by
  have h : ContractingWith k (u ∘ s ∘ v) := by
    refine ⟨hk,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    simp only [comp_apply,hu.dist_eq,hs,hv.dist_eq,le_refl]
  exact ⟨ContractingWith.fixedPoint _ h,h.fixedPoint_isFixedPt,fun _ hp => h.fixedPoint_unique hp⟩

theorem exercise_1_3_9_c [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (a r s : X → X) (ha : Isometry a) (hr : Isometry r) (k : ℝ≥0) (hk : k < 1)
    (hs : ∀ x y, dist (s x) (s y) = k * dist x y) :
    (∃! x, a (r (s x)) = x) ∧ (∃! x, r (a (s x)) = x) ∧
    (∃! x, a (s (r x)) = x) ∧ (∃! x, r (s (a x)) = x) ∧
    (∃! x, s (a (r x)) = x) ∧ (∃! x, s (r (a x)) = x) :=
  ⟨betweenIsometries _ s id k hk (ha.comp hr) isometry_id hs,
   betweenIsometries _ s id k hk (hr.comp ha) isometry_id hs,
   betweenIsometries _ s _ k hk ha hr hs, betweenIsometries _ s _ k hk hr ha hs,
   betweenIsometries id s _ k hk isometry_id (ha.comp hr) hs,
   betweenIsometries id s _ k hk isometry_id (hr.comp ha) hs⟩

theorem exercise_1_3_9_d (c v : ℝ) (hc : 0 < c) (hv : |v| < c) (I : Set (ℝ × ℝ)) :
    let orbits := fun (f g : ℝ × ℝ → ℝ × ℝ) =>
      ⋃ x ∈ I, range (fun n : ℕ => f^[n] x) ∪ range (fun n : ℕ => g^[n] x)
    (example_1_3_3_g v '' I = I ↔ I = orbits (example_1_3_3_g v) (example_1_3_3_g (-v))) ∧
    (example_1_3_3_l v c '' I = I ↔ I = orbits (example_1_3_3_l v c) (example_1_3_3_l (-v) c)) := by
  obtain ⟨a,b⟩ := exercise_1_3_8_c_g v
  obtain ⟨d,e⟩ := exercise_1_3_8_c_l v c hc hv
  exact ⟨exercise_1_3_9_b ⟨example_1_3_3_g v,example_1_3_3_g (-v),a,b⟩ I,
    exercise_1_3_9_b ⟨example_1_3_3_l v c,example_1_3_3_l (-v) c,d,e⟩ I⟩

private theorem stableLevels {Y : Type*} (f : X → X) (g : X → Y)
    (onto : Surjective f) (keep : ∀ x, g (f x) = g x) (S : Set Y) :
    f '' (g ⁻¹' S) = g ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change g (f x) ∈ S
    rw [keep]
    exact hx
  · obtain ⟨x,rfl⟩ := onto y
    intro hx
    exact ⟨x,show g x ∈ S by rw [← keep]; exact hx,rfl⟩

theorem exercise_1_3_9_d_levels (c v : ℝ) (hc : 0 < c) (hv : |v| < c) (S : Set ℝ) :
    let Q := fun p : ℝ × ℝ => p.1^2 - c^2*p.2^2
    example_1_3_3_g v '' (Prod.snd ⁻¹' S) = Prod.snd ⁻¹' S ∧
    example_1_3_3_l v c '' (Q ⁻¹' S) = Q ⁻¹' S := by
  intro Q
  obtain ⟨g,l⟩ := exercise_1_3_8_a_3 v c hc hv
  refine ⟨stableLevels _ _ g.2 (fun _ => rfl) S,stableLevels _ Q l.2 ?_ S⟩
  rintro ⟨x,t⟩
  have h := abs_lt.mp hv
  have hd : 0 < 1 - (v/c)^2 := by
    rw [div_pow, sub_pos, div_lt_one (by positivity : 0 < c^2)]
    nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < c + v by linarith)]
  let d := Real.sqrt (1 - (v/c)^2)
  change ((x-v*t)/d)^2 - c^2*((t-v/c^2*x)/d)^2 = x^2 - c^2*t^2
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,
    show d^2 = 1 - (v/c)^2 from Real.sq_sqrt hd.le,div_eq_iff hd.ne']
  field_simp <;> ring

theorem exercise_1_3_10_corrected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (f : ℝ → E → E) (start : ∀ x, f 0 x = x)
    (velocity : ∀ x t, HasDerivAt (fun s => f s x) (v (f t x)) t)
    (unique : ∀ p q : ℝ → E, p 0 = q 0 →
      (∀ t, HasDerivAt p (v (p t)) t) → (∀ t, HasDerivAt q (v (q t)) t) → p = q)
    (a b : ℝ) : f b ∘ f a = f (a+b) ∧ f a ∘ f b = f (a+b) ∧ f a ∘ f (-a) = id := by
  have law (u w : ℝ) : f w ∘ f u = f (u+w) := by
    funext x
    exact congrFun (unique (fun t => f t (f u x)) (fun t => f (u+t) x)
      (by simp [start]) (velocity _) (fun t => (velocity x (u+t)).comp_const_add u t)) w
  exact ⟨law a b,by rw [law,add_comm],by rw [law,neg_add_cancel]; exact funext start⟩

abbrev ForwardStable := @p046_l15
abbrev TranslationRays := @exercise_1_3_9_a
abbrev RotationOrbits := @exercise_1_3_9_b
abbrev FixedPoint := @p046_l21
abbrev SimilarityFixedPoint := @exercise_1_3_9_c
abbrev BoostOrbits := @exercise_1_3_9_d
abbrev TimeAndIntervalLevels := @exercise_1_3_9_d_levels
abbrev SteadyFlowLaw := @exercise_1_3_10_corrected

end Zorich.MathematicalAnalysis1.Chapter01
