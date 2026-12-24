import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.GraphApproximation

/-!
# A local maximum principle for the hull

Suppose the real part of a holomorphic f has a strict local minimum
zero at a hull point x outside K. On an annulus around x the functions
1 / (f + δt) are holomorphic for t in a disc about zero. Split this
family by solving the additive Cousin problem on a cylinder. For small
real t > 0 the corrected pole is holomorphic near the hull and bounded
on K uniformly in t, yet it grows without bound at x. Approximation
by entire functions rules this out.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
open Chapter01 Chapter02 Set Filter Function Metric Complex
open BallCuts
open scoped Topology ContDiff
variable {n k : ℕ} {U V K W T : Set (Space n)} {f : Space n → ℂ} {x : Space n}

lemma surround (full : Full univ T) (op : IsOpen V) (inside : T ⊆ V) :
    ∃ k P, Region k P ∧ T ⊆ P ∧ P ⊆ V := by
  obtain ⟨R,pos,bound⟩ := full.compact.isBounded.exists_pos_norm_lt
  let radius : Radius n := ⟨fun _ => R,fun _ => pos⟩
  have box : T ⊆ definition_1_1_1 0 radius := fun z hz i =>
    mem_ball_zero_iff.mpr ((norm_le_pi_norm z i).trans_lt (bound z hz))
  let shell := closure (definition_1_1_1 0 radius) \ V
  have compact : IsCompact shell := (compact_box _ _).diff op
  choose g hol keep excludePoint using fun x : shell => exercise_2_6_14 (mem_univ x.val)
    (mt (fun h => inside (full.saturated h)) x.property.2) (show 0 < (1/2 : ℝ) by norm_num) 2
  let outside (i : shell) := {z | 1 < ‖g i z‖}
  have cover : shell ⊆ ⋃ i, outside i := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,(show (1:ℝ) < 2 by norm_num).trans_le (excludePoint ⟨z,hz⟩)⟩
  obtain ⟨indices,finite⟩ := compact.elim_finite_subcover outside
    (fun i => isOpen_lt continuous_const (differentiableOn_univ.mp (hol i)).continuous.norm) cover
  refine ⟨_,_,finiteCuts radius g (fun i => differentiableOn_univ.mp (hol i)) indices,
    fun z hz => ⟨box hz,fun i _ =>
    (keep i z hz).trans_lt (by norm_num)⟩,?_⟩
  intro z hz
  by_contra out
  obtain ⟨i,hi,large⟩ := mem_iUnion₂.mp (finite (show z ∈ shell from ⟨subset_closure hz.1,out⟩))
  exact (hz.2 i hi).not_ge (show 1 < ‖g i z‖ from large).le

lemma splitOnRegion (valid : Region k U) (v : IsOpen V) (w : IsOpen W)
    (cover : U = V ∪ W) {g : Space n → ℂ}
    (hol : DifferentiableOn ℂ g (V ∩ W)) :
    ∃ b c, DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ c W ∧ EqOn (b - c) g (V ∩ W) := by
  let A := patches (valid.vanish 0).choose v w cover
  let h (i : Bool) := if i then (0 : Space n → ℂ) else g
  have data : definition_4_6_1 A (fun i j x => h i x - h j x) := by
    refine ⟨fun i j => ?_,p152_l03 A h⟩
    cases i <;> cases j <;> simp [A,patches,h,differentiableOn_const]
    · exact hol
    rw [inter_comm]
    exact hol
  obtain ⟨b,hb,agree⟩ := theorem_4_6_5 (valid.vanish 0).choose (valid.vanish 0).choose_spec data
  exact ⟨b false,b true,hb false,hb true,by simpa [A,patches,h] using! agree false true⟩

-- A fixed tolerance suffices because the contradiction uses an
-- unbounded family. Approximate within one unit at both x and K.
lemma hullBound (ck : IsCompact K) (sub : definition_2_6_1 univ K ⊆ V)
    (op : IsOpen V) (hol : DifferentiableOn ℂ f V)
    {M : ℝ} (bound : ∀ z ∈ K, ‖f z‖ ≤ M)
    (hit : x ∈ definition_2_6_1 univ K) : ‖f x‖ ≤ M + 2 := by
  let H := definition_2_6_1 univ K
  have full := fullHull (p100_l03 n).2 ck (subset_univ _)
  obtain ⟨g,dg,error⟩ := entireApproximation H full.compact full.sub V op (full.saturated.trans sub) f hol 1 one_pos
  have small (z) (hz : z ∈ K) : ‖g z‖ ≤ M + 1 := by
    have close := error z (subsetHull (subset_univ _) hz)
    linarith [norm_sub_norm_le (g z) (f z),norm_sub_rev (g z) (f z),bound z hz]
  linarith [norm_sub_norm_le (f x) (g x),error x hit,hit.2 g dg (M+1) small]

lemma cylinderBound (ck : IsCompact K) (sub : K ⊆ V) {g : Space (n+1) → ℂ}
    (dg : DifferentiableOn ℂ g (cylinder V)) :
    ∃ M : ℝ, ∀ t : ℂ, ‖t‖ ≤ 1/2 → ∀ z ∈ K, ‖g (face t z)‖ ≤ M := by
  let L := closedBall (0:ℂ) (1/2) ×ˢ K
  have compact : IsCompact L := (isCompact_closedBall _ _).prod ck
  let insert (p : ℂ × Space n) := face p.1 p.2
  have smooth : Continuous insert := by
    apply continuous_pi
    intro i
    cases i using Fin.cases <;> simp [insert,face] <;> fun_prop
  have into : MapsTo insert L (cylinder V) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have small : ‖t‖ ≤ 1/2 := mem_closedBall_zero_iff.mp ht
    exact ⟨by simpa [insert,face] using sub hz,
      by simpa [insert,face] using small.trans_lt (show (1:ℝ)/2 < 1 by norm_num)⟩
  obtain ⟨M,b⟩ := compact.exists_bound_of_continuousOn
    (dg.continuousOn.comp smooth.continuousOn into)
  exact ⟨M,fun t ht z hz => b (t,z) ⟨mem_closedBall_zero_iff.mpr ht,hz⟩⟩

lemma sliceInto {t : ℂ} (small : ‖t‖ ≤ 1/2) : MapsTo (face t) V (cylinder V) := by
  intro z hz
  exact ⟨by simpa [face] using hz,by simpa [face] using small.trans_lt (show (1:ℝ)/2 < 1 by norm_num)⟩

lemma cylinderOpen (op : IsOpen U) : IsOpen (cylinder U) :=
  (op.preimage (show Continuous (drop (n := n)) by unfold drop; fun_prop)).inter
    (isOpen_lt (continuous_apply _).norm continuous_const)

lemma noPeakOnPatches (ck : IsCompact K) (hit : x ∈ definition_2_6_1 univ K)
    (valid : Region k U) (contains : definition_2_6_1 univ K ⊆ U)
    (cover : U = V ∪ W) (vo : IsOpen V) (wo : IsOpen W)
    (center : x ∈ V) (outside : K ⊆ W)
    (df : DifferentiableOn ℂ f V) (zero : f x = 0)
    (positive : ∀ z ∈ definition_2_6_1 univ K, z ∈ V → 0 ≤ (f z).re)
    {δ : ℝ} (pos : 0 < δ) (away : ∀ z ∈ V ∩ W, δ ≤ ‖f z‖) : False := by
  classical
  have cyl : cylinder U = cylinder V ∪ cylinder W := by
    rw [cover]
    ext z
    simp only [cylinder,mem_setOf_eq,mem_union]; tauto
  -- The corrections b and c extend to parameter zero, so they stay
  -- bounded over x and K respectively on the closed half-disc.
  let pole (z : Space (n+1)) := f (drop z) + (δ:ℂ) * z 0
  have dp : DifferentiableOn ℂ pole (cylinder V ∩ cylinder W) :=
    (df.comp (show DifferentiableOn ℂ drop _ by unfold drop; fun_prop)
      (fun _ hz => hz.1.1)).add (by fun_prop)
  have nonzero (z : Space (n+1)) (hz : z ∈ cylinder V ∩ cylinder W) : pole z ≠ 0 := by
    intro eq
    have h := away _ ⟨hz.1.1,hz.2.1⟩
    have fixed : f (drop z) = -((δ:ℂ)*z 0) := eq_neg_of_add_eq_zero_left eq
    rw [fixed,norm_neg,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos pos] at h
    exact h.not_gt (mul_lt_of_lt_one_right pos hz.1.2)
  obtain ⟨b,c,db,dc,agreement⟩ := splitOnRegion valid.cylinder (cylinderOpen vo) (cylinderOpen wo)
    cyl (dp.inv nonzero)
  obtain ⟨M,boundB⟩ := cylinderBound (isCompact_singleton (x := x)) (singleton_subset_iff.mpr center) db
  obtain ⟨N,boundC⟩ := cylinderBound ck outside dc
  obtain ⟨t,tpos,small⟩ := exists_between (show 0 < min (1/2) ((δ * (|M| + |N| + 3))⁻¹) by positivity)
  have tiny : ‖(t:ℂ)‖ ≤ 1/2 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos tpos]
    exact (lt_min_iff.mp small).1.le
  let p (z : Space n) := f z + (δ:ℂ) * (t:ℂ)
  have dp' : DifferentiableOn ℂ p V := df.add (by fun_prop)
  -- After fixing a positive real parameter the pole disappears from
  -- the hull. Subtract b on the inner patch and use -c outside.
  let A := V ∩ {z | p z ≠ 0}
  have oa : IsOpen A := dp'.continuousOn.isOpen_inter_preimage vo isClosed_singleton.isOpen_compl
  have ins : definition_2_6_1 univ K ⊆ A ∪ W := by
    intro z hz
    rcases (show z ∈ V ∪ W by rw [← cover]; exact contains hz) with left|right
    · refine Or.inl ⟨left,fun eq => ?_⟩
      have real := congrArg Complex.re (show p z = 0 from eq)
      simp [p] at real
      linarith [positive _ hz left,mul_pos pos tpos]
    exact Or.inr right
  let a (z) := (p z)⁻¹ - b (face t z)
  let g (z) := if z ∈ A then a z else -c (face t z)
  have da : DifferentiableOn ℂ a A :=
    ((dp'.mono inter_subset_left).inv (fun _ hz => hz.2)).sub
      (db.comp (face_diff _).differentiableOn ((sliceInto tiny).mono_left inter_subset_left))
  have onA : EqOn g a A := fun _ hz => if_pos hz
  have onW : EqOn g (fun z => -c (face t z)) W := by
    intro z hz
    by_cases yes : z ∈ A
    · rw [onA yes]
      have eq := agreement (show face t z ∈ cylinder V ∩ cylinder W from
        ⟨sliceInto tiny yes.1,sliceInto tiny hz⟩)
      simp only [Pi.sub_apply,Pi.inv_apply,pole,face,drop_cons,Fin.cons_zero] at eq
      unfold a p
      rw [← eq]; unfold face
      ring
    exact if_neg yes
  have dg : DifferentiableOn ℂ g (A ∪ W) :=
    (da.congr onA).union_of_isOpen (((dc.comp (face_diff _).differentiableOn
      (sliceInto tiny)).neg).congr onW) oa wo
  have near := hullBound ck ins (oa.union wo) dg (M := N) (fun z hz => by
    rw [onW (outside hz),norm_neg]; exact boundC _ tiny z hz) hit
  have hx : x ∈ A := ⟨center,by simp [p,zero,pos.ne',tpos.ne']⟩
  rw [onA hx] at near
  have lower := norm_sub_norm_le (p x)⁻¹ (b (face t x))
  change ‖(p x)⁻¹‖ - ‖b (face t x)‖ ≤ ‖a x‖ at lower
  rw [norm_inv,show p x = (δ:ℂ)*t by simp [p,zero],norm_mul,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pos,abs_of_pos tpos] at lower
  have large : |M| + |N| + 3 < (δ * t)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (by positivity)]
    have s := (lt_min_iff.mp small).2
    rw [← one_div,lt_div_iff₀ (by positivity)] at s
    linarith
  linarith [boundB _ tiny _ (mem_singleton x),le_abs_self M,le_abs_self N]

lemma noLocalPeak (ck : IsCompact K) (hit : x ∈ definition_2_6_1 univ K)
    (outside : x ∉ K) (op : IsOpen V) (center : x ∈ V)
    (df : DifferentiableOn ℂ f V) (zero : f x = 0)
    (positive : ∀ z ∈ definition_2_6_1 univ K, z ∈ V → z ≠ x → 0 < (f z).re) : False := by
  let H := definition_2_6_1 univ K
  have full := fullHull (p100_l03 n).2 ck (subset_univ _)
  obtain ⟨r,pos,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((op.inter ck.isClosed.isOpen_compl).mem_nhds (show x ∈ V ∩ Kᶜ from ⟨center,outside⟩))
  -- Choose the sphere disjoint from K. The overlap of the two new
  -- patches will meet the hull only where the denominator is safe.
  let B := H ∩ sphere x r
  have compact : IsCompact B := full.compact.inter_right isClosed_sphere
  have sub : B ⊆ V := fun _ hz => (inside (sphere_subset_closedBall hz.2)).1
  have apart : (0 : ℂ) ∉ f '' B := by
    rintro ⟨z,hz,eq⟩
    have large := positive z hz.1 (sub hz) (by
      intro same
      have sphereEq := mem_sphere.mp hz.2; rw [same,dist_self] at sphereEq; exact pos.ne sphereEq)
    simp [eq] at large
  obtain ⟨δ,dpos,miss⟩ := Metric.isOpen_iff.mp
    (compact.image_of_continuousOn (df.continuousOn.mono sub)).isClosed.isOpen_compl _ apart
  let A := ball x r ∪ (V ∩ {z | δ/2 < ‖f z‖})
  let D := (closedBall x r)ᶜ
  have oa : IsOpen A := isOpen_ball.union
    (df.continuousOn.norm.isOpen_inter_preimage op isOpen_Ioi)
  have od : IsOpen D := isClosed_closedBall.isOpen_compl
  have sa : A ⊆ V := union_subset (ball_subset_closedBall.trans (inside.trans inter_subset_left))
    inter_subset_left
  have covered : H ⊆ A ∪ D := by
    intro z hz
    rcases lt_trichotomy (dist z x) r with lt|eq|gt
    · exact Or.inl (Or.inl (mem_ball.mpr lt))
    · have bz : z ∈ B := ⟨hz,mem_sphere.mpr eq⟩
      have high : δ ≤ ‖f z‖ := not_lt.mp fun h => miss
        (mem_ball_zero_iff.mpr h) ⟨z,bz,rfl⟩
      exact Or.inl (Or.inr ⟨sub bz,(half_lt_self dpos).trans_le high⟩)
    exact Or.inr (fun h => gt.not_ge (mem_closedBall.mp h))
  obtain ⟨k,P,valid,s,t⟩ := surround full (oa.union od) covered
  have cover : P = (P ∩ A) ∪ (P ∩ D) := by rw [← inter_union_distrib_left,inter_eq_self_of_subset_left t]
  refine noPeakOnPatches ck hit valid s cover ((valid.vanish 0).choose.inter oa) ((valid.vanish 0).choose.inter od)
    ⟨s hit,Or.inl (mem_ball_self pos)⟩ (fun z hz => ⟨s (subsetHull (subset_univ _) hz),
      fun h => (inside h).2 hz⟩) (df.mono (inter_subset_right.trans sa)) zero ?_
      (half_pos dpos) ?_
  · intro z hz mem
    by_cases eq : z = x
    · simp [eq,zero]
    exact (positive _ hz (sa mem.2) eq).le
  intro z hz
  rcases hz.1.2 with h|h
  · exact absurd (ball_subset_closedBall h) hz.2.2
  exact h.2.le

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
