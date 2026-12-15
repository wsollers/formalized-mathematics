import Tao.Analysis1.Chapter10.Monotonicity

noncomputable section
namespace Tao.Analysis1.Chapter10
open Set Filter Chapter09
open scoped Topology

variable {X Y : Set ℝ} {f g : ℝ → ℝ} {x y L M : ℝ}

-- 279:5-15. Keep both ranges and both inverse identities.
theorem lemma_10_4_1 (a : MapsTo f X Y) (_b : MapsTo g Y X) (i : InvOn g f X Y)
    (e : f x = y) (h : HasSlope X f x L) (k : HasSlope Y g y M) :
    g y = x ∧ M*L = 1 ∧ L ≠ 0 ∧ M = 1/L := by
  have d := theorem_10_1_15 a e h k
  have r := theorem_10_1_13_b (f := g ∘ f) h.1 h.2.1 fun _ m => i.1 m
  have u := corollary_9_3_13 d.2 r.2
  have n : L ≠ 0 := by intro z; simp [z] at u
  exact ⟨e ▸ i.1 h.1,u,n,(eq_div_iff n).mpr u⟩
abbrev MutualSlopeProduct := @lemma_10_4_1

theorem p279_l16 (a : MapsTo f X Y) (b : MapsTo g Y X) (i : InvOn g f X Y)
    (h : HasSlope X f x 0) : ¬DifferentiableHere Y g (f x) :=
  fun ⟨_,k⟩ => (lemma_10_4_1 a b i rfl h k).2.2.1 rfl
abbrev FlatMapBlocksInverseSlope := @p279_l16

theorem p279_l19 :
    let f := fun t : ℝ => t^3
    let g := fun t : ℝ => t^(1/3:ℝ)
    MapsTo f (Ici 0) (Ici 0) ∧ MapsTo g (Ici 0) (Ici 0) ∧
    InvOn g f (Ici 0) (Ici 0) ∧ f 0 = 0 ∧ g 0 = 0 ∧ HasSlope (Ici 0) f 0 0 ∧
    ¬DifferentiableHere (Ici 0) g 0 := by
  intro f g
  have a : MapsTo f (Ici 0) (Ici 0) := fun t m => (show 0 ≤ t^3 from pow_nonneg m _)
  have b : MapsTo g (Ici 0) (Ici 0) := fun t m => (show 0 ≤ t^(1/3:ℝ) from Real.rpow_nonneg m _)
  have i : InvOn g f (Ici 0) (Ici 0) := by
    constructor
    · intro t m
      simpa [f,g,one_div] using Real.pow_rpow_inv_natCast (x := t) m (show (3:ℕ) ≠ 0 by decide)
    · intro t m
      simpa [f,g,one_div] using Real.rpow_inv_natCast_pow (x := t) m (show (3:ℕ) ≠ 0 by decide)
  have d : HasSlope (Ici 0) f 0 0 := by
    have c : Cluster (Ici 0) 0 := example_10_1_6_restrict.1.2.1
    simpa [f] using exercise_10_1_1 (exercise_10_1_5_hint 3 0) (subset_univ _) self_mem_Ici c
  have e : f 0 = 0 := by simp [f]
  exact ⟨a,b,i,e,by simpa [e] using i.1 (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)),
    d,by simpa [e] using p279_l16 a b i d⟩
abbrev CubeRootVerticalEndpoint := p279_l19

-- 280:9-26. Supply adherence on the image side before testing arbitrary sequences.
theorem p280_l09 (a : MapsTo f X Y) (i : InvOn g f X Y) (h : HasSlope X f x L) :
    Cluster Y (f x) := by
  obtain ⟨u,m,t⟩ := (ClusterSequence X x).mp h.2.1
  refine (ClusterSequence Y (f x)).mpr ⟨f ∘ u,fun n => ⟨a (m n).1,?_⟩,
    remark_9_4_8 h.1 (proposition_10_1_10 ⟨_,h⟩) u (fun n => (m n).1) t⟩
  intro e
  exact (m n).2 ((i.1 (m n).1).symm.trans ((congrArg g e).trans (i.1 h.1)))
abbrev InvertibleImageAccumulates := @p280_l09

-- Offset j denotes term j+1 of the given stream, including its first term.
theorem p280_l27 (a : MapsTo f X Y) (b : MapsTo g Y X) (i : InvOn g f X Y)
    (h : HasSlope X f x L) (c : ContinuousWithinAt g Y (f x))
    (u : ℕ → ℝ) (m : ∀ j, u j ∈ Y \ {f x}) (t : Tendsto u atTop (𝓝 (f x))) :
    (∀ j, g (u j) ∈ X \ {x}) ∧ Tendsto (g ∘ u) atTop (𝓝 x) ∧
    (∀ j, (f (g (u j))-f x)/(g (u j)-x) ≠ 0) ∧
    Tendsto (fun j => (f (g (u j))-f x)/(g (u j)-x)) atTop (𝓝 L) := by
  have v (j : ℕ) : g (u j) ∈ X \ {x} :=
    ⟨b (m j).1,fun e => (m j).2 ((i.2 (m j).1).symm.trans (congrArg f e))⟩
  have w := remark_9_4_8 (a h.1) c u (fun j => (m j).1) t
  rw [i.1 h.1] at w
  exact ⟨v,w,fun j => div_ne_zero (sub_ne_zero.mpr (by rw [i.2 (m j).1]; exact (m j).2))
    (sub_ne_zero.mpr (v j).2),remark_9_3_10 h.2 (g ∘ u) v w⟩
abbrev InverseSequenceAndSecants := @p280_l27

theorem theorem_10_4_2 (a : MapsTo f X Y) (b : MapsTo g Y X) (i : InvOn g f X Y)
    (e : f x = y) (h : HasSlope X f x L) (c : ContinuousWithinAt g Y y) (n : L ≠ 0) :
    HasSlope Y g y (1/L) := by
  subst y
  refine ⟨a h.1,(exercise_9_3_1 (p280_l09 a i h)).mpr fun u m t => ?_⟩
  obtain ⟨_,_,nz,r⟩ := p280_l27 a b i h c u m t
  have v := Chapter06.theorem_6_1_19_f
    (show Chapter06.Approaches (fun _ => 1) 1 from tendsto_const_nhds) r n nz
  refine Filter.Tendsto.congr' ?_ v
  exact Eventually.of_forall fun j => by
    simp only [Function.comp_apply,one_div,inv_div,i.1 h.1,i.2 (m j).1]
abbrev ContinuousInverseSlope := @theorem_10_4_2

theorem positiveCluster (p : 0 < x) : Cluster (Ioi 0) x :=
  clusterOfSide (.inr ⟨0,p,fun _ h => h.1⟩)

-- 281:5-12. Use the actual image of a bounded segment before localizing.
theorem exercise_10_4_1_a_hint (n : ℕ) (p : 1 ≤ n) (R : ℝ) (q : 0 < R) :
    ContinuousOn (fun t : ℝ => t^((n:ℝ)⁻¹)) (Icc 0 (R^n)) := by
  obtain ⟨_,_,g,m,i,c,_⟩ := example_9_8_4 n p R q
  apply c.congr
  intro t u
  have r := Real.pow_rpow_inv_natCast (m u).1 (Nat.ne_of_gt p)
  have eq : (g t)^n = t := i.2 u
  rwa [eq] at r
abbrev RootOnPowerImage := exercise_10_4_1_a_hint

theorem exercise_10_4_1_a (n : ℕ) (p : 1 ≤ n) :
    MapsTo (fun t : ℝ => t^((n:ℝ)⁻¹)) (Ioi 0) (Ioi 0) ∧
    ContinuousOn (fun t : ℝ => t^((n:ℝ)⁻¹)) (Ioi 0) := by
  refine ⟨fun _ m => Real.rpow_pos_of_pos m _,fun t m => ?_⟩
  have h : 0 < t := m
  have u : t < (t+1)^n :=
    (show t < t+1 by linarith).trans_le (by
      simpa using pow_le_pow_right₀ (show 1 ≤ t+1 by linarith) p)
  exact ((exercise_10_4_1_a_hint n p (t+1) (by linarith) t ⟨h.le,u.le⟩).continuousAt
    (Icc_mem_nhds h u)).continuousWithinAt
abbrev PositiveRootContinuity := exercise_10_4_1_a

theorem exercise_10_4_1_b_hint (n : ℕ) (p : 1 ≤ n) (h : 0 < x) :
    let r := fun t : ℝ => t^((n:ℝ)⁻¹)
    HasSlope (Ioi 0) r x (1/((n:ℝ)*(r x)^(n-1))) := by
  intro r
  have ne : n ≠ 0 := Nat.ne_of_gt p
  have m : 0 < r x := Real.rpow_pos_of_pos h _
  have d := exercise_10_1_1 (exercise_10_1_5_hint n (r x)) (subset_univ (Ioi (0:ℝ)))
    (show r x ∈ Ioi (0:ℝ) from m) (positiveCluster m)
  have a : MapsTo (fun t : ℝ => t^n) (Ioi 0) (Ioi 0) := fun t v => (show 0 < t^n from pow_pos v _)
  have i : InvOn r (fun t => t^n) (Ioi 0) (Ioi 0) :=
    ⟨fun _ v => Real.pow_rpow_inv_natCast (le_of_lt v) ne,
      fun _ v => Real.rpow_inv_natCast_pow (le_of_lt v) ne⟩
  exact theorem_10_4_2 a (exercise_10_4_1_a n p).1 i (i.2 h) d
    ((exercise_10_4_1_a n p).2 _ h) (mul_ne_zero (Nat.cast_ne_zero.mpr ne) (pow_ne_zero _ m.ne'))
abbrev RootInverseDerivative := @exercise_10_4_1_b_hint

theorem exercise_10_4_1_b (n : ℕ) (p : 1 ≤ n) :
    let r := fun t : ℝ => t^((n:ℝ)⁻¹)
    DomainDifferentiable (Ioi 0) r ∧
    ∀ x > 0, HasSlope (Ioi 0) r x ((1/(n:ℝ))*x^((n:ℝ)⁻¹-1)) := by
  intro r
  suffices k : ∀ x > 0, HasSlope (Ioi 0) r x ((1/(n:ℝ))*x^((n:ℝ)⁻¹-1)) from
    ⟨fun t m _ => ⟨_,k t m⟩,k⟩
  intro t h
  have ne := Nat.ne_of_gt p
  have u : 0 < r t := Real.rpow_pos_of_pos h _
  have v : (r t)^(n-1)*r t = t :=
    (pow_sub_one_mul ne _).trans (Real.rpow_inv_natCast_pow h.le ne)
  have b : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ne
  have w : (r t)^(n-1) ≠ 0 := pow_ne_zero _ u.ne'
  rw [Real.rpow_sub h,Real.rpow_one]
  change HasSlope _ _ _ ((1/(n:ℝ))*(r t/t))
  rw [show (1/(n:ℝ))*(r t/t) = 1/((n:ℝ)*(r t)^(n-1)) by
    have z := h.ne'
    field_simp
    nlinarith [v]]
  exact exercise_10_4_1_b_hint n p h
abbrev RootPowerDerivative := exercise_10_4_1_b

end Tao.Analysis1.Chapter10
