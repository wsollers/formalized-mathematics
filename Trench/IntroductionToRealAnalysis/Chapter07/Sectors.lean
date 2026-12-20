import Trench.IntroductionToRealAnalysis.Chapter07.Radial
import Trench.IntroductionToRealAnalysis.Chapter07.Reversal

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Real Set
open Lebl.BasicAnalysis1.Chapter05 (Has RI area p188_l43)
open scoped Classical

variable {ι : Type} [Fintype ι] {s : Set (X ι)} {f : X ι → ℝ}

def halfSpacePart (s : Set (X ι)) (i : ι) := s ∩ {x | 0 ≤ x i}

lemma halve [Nonempty ι] (i : ι) (b : ι → Bool) (bi : b i = true)
    (j : Jordan s) (r : OnRegion s f) (m : ∀ x ∈ s, reflectAxis b x ∈ s)
    (v : ∀ x ∈ s, f (reflectAxis b x) = f x) :
    Jordan (halfSpacePart s i) ∧ OnRegion (halfSpacePart s i) f ∧
    RegionInt (halfSpacePart s i) f = RegionInt s f/2 := by
  let t := halfSpacePart s i
  have p : Jordan t := fromBoundary ((boundedJordan j).subset inter_subset_left)
    (null_frontier_inter (nullBoundary j) (measure_mono_null
      ((frontier_le_subset_eq continuous_const (continuous_apply i)).trans (fun _ h => Eq.symm h))
      (Measure.pi_hyperplane (fun _ => volume) i 0)))
  have q := exercise_7_1_19 r (show t ⊆ s from inter_subset_left)
    ((theorem_7_3_1 (boundedJordan p)).mp p)
  obtain ⟨k,e⟩ := transportSign b (g := f) false (fun x hx => v x hx.1) q
  have a (x : X ι) : reflectAxis b x i = -x i := by simp [reflectAxis,flipSign,bi]
  have E : t ∪ reflectAxis b '' t = s := by
    refine subset_antisymm (union_subset inter_subset_left ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩; exact m x hx.1
    intro x hx
    rcases le_total 0 (x i) with l|l
    · exact Or.inl ⟨hx,l⟩
    exact Or.inr ⟨_,⟨m x hx,show 0 ≤ reflectAxis b x i by rw [a]; linarith⟩,reflectTwice b x⟩
  have z : Small (t ∩ reflectAxis b '' t) := by
    refine small_iff.mpr ⟨(boundedJordan p).subset inter_subset_left,?_⟩
    apply measure_mono_null _ (Measure.pi_hyperplane (fun _ => volume) i 0)
    apply closure_minimal _ (isClosed_eq (continuous_apply _) continuous_const)
    rintro _ ⟨h, x,hx,rfl⟩
    exact le_antisymm (by rw [a]; exact neg_nonpos.mpr hx.2) h.2
  have y := (corollary_7_1_31 q k z).2
  rw [E,e] at y
  change RegionInt s f = RegionInt t f + RegionInt t f at y
  exact ⟨p,q,show RegionInt t f = _ by linarith⟩

theorem example_7_3_4 {a : ℝ} (p : 0 < a) :
    let S := {x : X (Fin 3) | (x 0)^2+(x 1)^2+(x 2)^2 ≤ a^2 ∧
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = π*a^3/6 := by
  intro S
  let B := {x : X (Fin 3) | (x 0)^2+(x 1)^2+(x 2)^2 ≤ a^2}
  have E : B = {x : X (Fin 3) | (x 0)^2/a^2+(x 1)^2/a^2+(x 2)^2/a^2 ≤ 1} := by
    ext x
    simp only [B,mem_setOf_eq,← add_div,div_le_iff₀ (sq_pos_of_pos p),one_mul]
  obtain ⟨j,e⟩ := exercise_7_3_18 a a a p p p
  rw [← E] at j e
  have r : OnRegion B (fun _ => 1) := j
  have x := halve 0 ![true,false,false] rfl j r
    (by simp [B,reflectAxis,flipSign]) (by simp)
  have y := halve 1 ![false,true,false] rfl x.1 x.2.1
    (by simp [halfSpacePart,B,reflectAxis,flipSign]) (by simp)
  have z := halve 2 ![false,false,true] rfl y.1 y.2.1
    (by simp [halfSpacePart,B,reflectAxis,flipSign]) (by simp)
  have k : S = halfSpacePart (halfSpacePart (halfSpacePart B 0) 1) 2 := by
    ext t; simp [S,B,halfSpacePart,and_assoc]
  rw [k]
  change RegionInt B (fun _ => 1) = _ at e
  exact ⟨z.1,z.2.2.trans (by rw [y.2.2,x.2.2,e]; ring)⟩

lemma radialQuarter {a v : ℝ} (p : 0 ≤ a) (g : ℝ → ℝ) (c : Continuous g)
    (h : Has (fun r => g (r^2)*r) 0 a v) :
    OnRegion (quarter 0 a) (fun x => g (radiusSq x)) ∧
    RegionInt (quarter 0 a) (fun x => g (radiusSq x)) = v*π/2 := by
  obtain ⟨r,e⟩ := radial le_rfl p g c h
  have j := (compactRing le_rfl p).2
  have x := halve 0 ![true,false] rfl j r
    (by simp [annulus,radiusSq,reflectAxis,flipSign]) (by simp [radiusSq,reflectAxis,flipSign])
  have y := halve 1 ![false,true] rfl x.1 x.2.1
    (by simp [halfSpacePart,annulus,radiusSq,reflectAxis,flipSign])
    (by simp [radiusSq,reflectAxis,flipSign])
  have k : quarter 0 a = halfSpacePart (halfSpacePart (annulus 0 a) 0) 1 := by
    ext t; simp [quarter,halfSpacePart,and_assoc]
  rw [k]
  exact ⟨y.2.1,y.2.2.trans (by rw [x.2.2,e]; ring)⟩

theorem exercise_7_2_18_d :
    let S := column (quarter 0 1) (fun _ => 0) (fun x => 4-4*radiusSq x)
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = π/2 := by
  intro S
  have p : Has (fun r => (4-4*r^2)*r) 0 1 1 := by
    convert! mixedPowers zero_le_one 4 (-4) 1 3 using 1
    · funext x; ring
    norm_num
  obtain ⟨r,e⟩ := radialQuarter zero_le_one (fun t => 4-4*t) (by fun_prop) p
  obtain ⟨k,j⟩ := quarterData le_rfl zero_le_one
  exact integrateColumn k j continuousOn_const (show ContinuousOn (fun x => 4-4*radiusSq x) (quarter 0 1) by unfold radiusSq; fun_prop)
    (F := fun _ => 1) continuousOn_const
    (fun x hx => by simpa using constant (show 0 ≤ 4-4*radiusSq x by linarith [hx.1.2]) 1)
    r (by simpa using e)

lemma planeRows {T : Set Plane} {a b v : ℝ} {l u g : ℝ → ℝ}
    (p : a ≤ b) (q : ∀ x ∈ Icc a b, l x ≤ u x)
    (i : Continuous l) (j : Continuous u) (c : Continuous g)
    (k : ∀ x : Plane, x ∈ T ↔ x 0 ∈ Icc a b ∧ x 1 ∈ Icc (l (x 0)) (u (x 0)))
    (e : (∫ x in T, g (radiusSq x)) = v) :
    double a b l u (fun x y => g (x^2+y^2)) v := by
  let σ : PairAxis ≃ Fin 2 := finSumFinEquiv
  let w := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) σ
  have left (x : X PairAxis) : w x 0 = x (.inl 0) :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) σ x (.inl 0)
  have right (x : X PairAxis) : w x 1 = x (.inr 0) :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) σ x (.inr 0)
  have z : w ⁻¹' T = region a b l u := by
    ext x
    simp only [mem_preimage,k,region,column,mem_setOf_eq,segmentMem,base,height,left,right]
  have m : MeasurePreserving w := volume_measurePreserving_piCongrLeft _ σ
  have t := setIntegral_map_equiv (μ := volume) w (fun x => g (radiusSq x)) T
  rw [m.map_eq,z,e] at t
  have d := columnOrders (F := fun x y => g (x^2+y^2)) p q i j (by unfold onPair; fun_prop)
  rw [t]
  simpa only [radiusSq,left,right,onPair] using d

theorem exercise_7_3_22_a :
    twice 0 (√2) id (fun y => √(4-y^2)) (fun y x => 1/(1+(y^2+x^2))) (π/8*log 5) := by
  let g := fun t : ℝ => 1/(1+|t|)
  have c : Continuous g := continuous_const.div (by fun_prop) (by intro; positivity)
  have v : Has (fun r => g (r^2)*r) 0 2 (log 5/2) := by
    refine calcArea (fun r => log (1+r^2)/2) (by norm_num)
      (by fun_prop) ?_ (by norm_num)
      ((continuous_const.add (continuous_id.pow 2)).log (by intro t; change 1+t^2 ≠ 0; positivity) |>.div_const 2
        |>.continuousOn)
    intro r _
    unfold g
    rw [abs_of_nonneg (sq_nonneg r)]
    convert! ((((hasDerivAt_id' r).pow 2).const_add 1).log (by change 1+r^2 ≠ 0; positivity)).div_const 2 using 1
    norm_num; ring
  obtain ⟨r,e⟩ := radialQuarter (by norm_num : (0:ℝ) ≤ 2) g c v
  let Q := quarter 0 2
  let S := Q ∩ {x : Plane | x 0 ≤ x 1}
  let T := Q ∩ {x : Plane | x 1 ≤ x 0}
  let f := fun x : Plane => g (radiusSq x)
  have a : IsCompact Q := (quarterData le_rfl (by norm_num : (0:ℝ) ≤ 2)).1
  have h : IsCompact S := a.inter_right (isClosed_le (continuous_apply 0) (continuous_apply 1))
  have k : IsCompact T := a.inter_right (isClosed_le (continuous_apply 1) (continuous_apply 0))
  have u : S ∪ T = Q := by
    ext x; simp [S,T,← and_or_left,le_total]
  have n : AEDisjoint volume S T := by
    apply measure_mono_null _ (twoGraphs (fun x => x^2) (by fun_prop))
    intro x hx
    exact congrArg (fun z : ℝ => z^2) (le_antisymm hx.2.2 hx.1.2)
  let σ := Equiv.swap (0 : Fin 2) 1
  let w := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) σ
  have m : MeasurePreserving w := volume_measurePreserving_piCongrLeft _ σ
  have l (x : Plane) : w x 1 = x 0 := by
    simpa [σ] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) σ x 0
  have j (x : Plane) : w x 0 = x 1 := by
    simpa [σ] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) σ x 1
  have z : w ⁻¹' S = T := by
    ext x; simp [S,T,Q,quarter,annulus,radiusSq,l,j,add_comm,and_comm]
  have B := setIntegral_map_equiv (μ := volume) w f S
  rw [m.map_eq,z] at B
  have D : (∫ x in S, f x) = ∫ x in T, f x := by simpa [f,radiusSq,l,j,add_comm] using B
  have F : Continuous f := by unfold f radiusSq; fun_prop
  have G : (∫ x in Q, f x) = log 5/2*π/2 :=
    (regionBridge (quarterData le_rfl (by norm_num : (0:ℝ) ≤ 2)).2 r).symm.trans e
  rw [← u,setIntegral_union₀ n k.measurableSet.nullMeasurableSet
    (F.continuousOn.integrableOn_compact h) (F.continuousOn.integrableOn_compact k)] at G
  have A : (∫ x in S, g (radiusSq x)) = π/8*log 5 := by
    change (∫ x in S, f x) = _
    linarith
  have E : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)
  have J : ∀ y ∈ Icc 0 (√(2:ℝ)), id y ≤ √(4-y^2) :=
    fun y hy => le_sqrt_of_sq_le (by simp; nlinarith [hy.1,hy.2])
  have K (x : Plane) : x ∈ S ↔ x 0 ∈ Icc 0 (√2) ∧ x 1 ∈ Icc (id (x 0)) (√(4-(x 0)^2)) := by
    simp only [S,Q,quarter,annulus,radiusSq,mem_inter_iff,mem_setOf_eq,mem_Icc,id_eq]
    constructor
    · rintro ⟨⟨⟨_,b⟩,p,q⟩,w⟩
      exact ⟨⟨p,le_sqrt_of_sq_le (by nlinarith)⟩,w,le_sqrt_of_sq_le (by nlinarith)⟩
    rintro ⟨⟨p,q⟩,b,d⟩
    have y := sq_sqrt (show 0 ≤ 4-(x 0)^2 by nlinarith)
    exact ⟨⟨⟨by norm_num; positivity,by nlinarith⟩,p,p.trans b⟩,b⟩
  have nn (x y : ℝ) : |x^2+y^2| = x^2+y^2 := abs_of_nonneg (by positivity)
  simpa only [g,nn] using!
    (planeRows (sqrt_nonneg _) J continuous_id (by fun_prop) c K A).1

theorem exercise_7_3_22_b :
    twice 0 2 (fun _ => 0) (fun x => √(4-x^2)) (fun x y => exp (x^2+y^2)) (π/4*(exp 4-1)) := by
  have p : Has (fun r => exp (r^2)*r) 0 2 ((exp 4-1)/2) := by
    refine calcArea (fun r => exp (r^2)/2) (by norm_num) (by fun_prop) ?_ (by norm_num; ring)
    intro r _
    convert! (((hasDerivAt_id' r).pow 2).exp.div_const 2) using 1 <;> norm_num <;> ring
  obtain ⟨r,e⟩ := radialQuarter (by norm_num : (0:ℝ) ≤ 2) exp continuous_exp p
  rw [regionBridge (quarterData le_rfl (by norm_num : (0:ℝ) ≤ 2)).2 r] at e
  refine (planeRows (T := quarter 0 2) (g := exp) (by norm_num) (fun x _ => sqrt_nonneg _)
    continuous_const (by fun_prop) continuous_exp ?_ (e.trans (by ring))).1
  intro x
  simp only [quarter,annulus,radiusSq,mem_inter_iff,mem_setOf_eq,mem_Icc]
  constructor
  · rintro ⟨⟨_,h⟩,a,b⟩
    exact ⟨⟨a,by nlinarith [sq_nonneg (x 1)]⟩,b,le_sqrt_of_sq_le (by linarith)⟩
  rintro ⟨⟨a,b⟩,u,v⟩
  have j := sq_sqrt (show 0 ≤ 4-(x 0)^2 by nlinarith)
  exact ⟨⟨by norm_num; positivity,by nlinarith⟩,a,u⟩

theorem exercise_7_3_22_c :
    let l := fun x : ℝ => -√(1-x^2)
    let u := fun x : ℝ => √(1-x^2)
    let h := fun x y : ℝ => √(1-x^2-y^2)
    (∀ x ∈ Icc (-1) 1, ∀ y ∈ Icc (l x) (u x), RI (fun z => z^2) 0 (h x y)) ∧
    twice (-1) 1 l u (fun x y => area (fun z => z^2) 0 (h x y)) (2*π/15) := by
  intro l u h
  let g := fun t : ℝ => (√(1-t))^3/3
  have p : Has (fun r => g (r^2)*r) 0 1 (1/15) := by
    refine calcArea (fun t => -(√(1-t^2))^5/15) zero_le_one (by unfold g; fun_prop) ?_
      (by norm_num)
    intro t ht
    have n : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
    unfold g
    convert! ((((((hasDerivAt_id' t).pow 2).const_sub 1).sqrt n.ne').pow 5).neg.div_const 15)
      using 1
    norm_num
    have w := (sqrt_pos.mpr n).ne'
    field_simp; ring
  obtain ⟨r,e⟩ := radial le_rfl zero_le_one g (by unfold g; fun_prop) p
  rw [regionBridge (compactRing le_rfl zero_le_one).2 r] at e
  have v (x y : ℝ) : Has (fun z => z^2) 0 (h x y) (g (x^2+y^2)) := by
    convert! power (sqrt_nonneg (1-x^2-y^2)) 1 2 using 1
    · funext z; ring
    norm_num [g,sub_add_eq_sub_sub]
  refine ⟨fun x _ y _ => (v x y).1,?_⟩
  simp_rw [(v _ _).2]
  refine (planeRows (T := annulus 0 1) (g := g) (by norm_num)
    (fun x _ => neg_le_self (sqrt_nonneg _)) (by fun_prop) (by fun_prop)
    (by unfold g; fun_prop) ?_ (e.trans (by ring))).1
  intro x
  simp only [annulus,radiusSq,l,u,mem_setOf_eq,mem_Icc,zero_pow (by decide : 2 ≠ 0),one_pow]
  constructor
  · rintro ⟨_,a⟩
    exact ⟨⟨by nlinarith [sq_nonneg (x 1)],by nlinarith [sq_nonneg (x 1)]⟩,
      by linarith [le_sqrt_of_sq_le (x := -(x 1)) (y := 1-(x 0)^2) (by nlinarith)],
      le_sqrt_of_sq_le (by linarith)⟩
  rintro ⟨⟨a,b⟩,i,j⟩
  have w := sq_sqrt (show 0 ≤ 1-(x 0)^2 by nlinarith)
  exact ⟨by positivity,by nlinarith [mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j)]⟩

theorem example_7_3_5 {a : ℝ} (ha : 0 < a) :
    let u := fun x : ℝ => √(a^2-x^2)
    let H := fun x y : ℝ => √(a^2-x^2-y^2)
    let g := fun x y => area id 0 (H x y)
    (∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 (u x), RI id 0 (H x y)) ∧
    (∀ x ∈ Icc 0 a, RI (g x) 0 (u x)) ∧
    Has (fun x => x*area (g x) 0 (u x)) 0 a (a^5/15) := by
  intro u H g
  have v (x y : ℝ) : Has id 0 (H x y) ((H x y)^2/2) := by
    convert! affine (show 0 ≤ H x y from sqrt_nonneg _) 1 0 using 1 <;> simp <;> rfl
  have k (x : ℝ) (hx : x ∈ Icc 0 a) : Has (g x) 0 (u x) ((u x)^3/3) := by
    have w : (u x)^2 = a^2-x^2 := sq_sqrt (by nlinarith [hx.1,hx.2])
    have b := quadratic (show 0 ≤ u x from sqrt_nonneg _) (-1/2) 0 ((u x)^2/2)
    have z := p188_l43 b.1 (g := g x) (by
      intro y hy
      unfold g
      rw [(v x y).2]
      unfold H
      rw [sq_sqrt (by nlinarith [hy.1,hy.2] : 0 ≤ a^2-x^2-y^2)]
      dsimp only; linarith)
    exact ⟨z.1,z.2.trans (b.2.trans (by ring))⟩
  have t : Has (fun x => x*((u x)^3/3)) 0 a (a^5/15) := by
    refine calcArea (fun x => -(u x)^5/15) ha.le (by unfold u; fun_prop) ?_
      (by simp [u,sqrt_sq ha.le]; ring) (by unfold u; fun_prop)
    intro x hx
    have p : 0 < a^2-x^2 := by nlinarith [hx.1,hx.2]
    unfold u
    convert! ((((((hasDerivAt_id' x).pow 2).const_sub (a^2)).sqrt p.ne').pow 5).neg.div_const 15)
      using 1
    norm_num
    have w := (sqrt_pos.mpr p).ne'
    field_simp; ring
  refine ⟨fun x _ y _ => (v x y).1,fun x hx => (k x hx).1,?_⟩
  rw [← t.2]
  exact p188_l43 t.1 (fun x hx => by rw [(k x hx).2])

abbrev PositiveOctantBallVolume := @example_7_3_4 -- 518:3-519:31
abbrev PositiveOctantMixedMoment := @example_7_3_5 -- 519:32-83
abbrev QuadraticRoofInFirstQuadrant := @exercise_7_2_18_d -- 493:101-103
abbrev ReciprocalDensityOnEighthDisc := @exercise_7_3_22_a -- 526:71-82
abbrev QuarterDiscExponentialByRows := @exercise_7_3_22_b -- 526:83-90
abbrev HemisphereVerticalMoment := @exercise_7_3_22_c -- 526:91-102
end Trench.IntroductionToRealAnalysis.Chapter07
