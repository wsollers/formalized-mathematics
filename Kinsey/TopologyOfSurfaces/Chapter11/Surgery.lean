import Kinsey.TopologyOfSurfaces.Chapter11.SeamedPlane
import Kinsey.TopologyOfSurfaces.Chapter11.IndexSum

/-! Surgery on a handle (pp. 238–240, PDF 244–246): cut along a meridian that
misses the critical points, cap both rims, and count indices. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology Real
open scoped ContDiff InnerProductSpace
noncomputable section

variable {N : ℕ} {M : Set (Point N)}

/-- The field `w` on the sphere comes from `v` by surgery: `w` is a tangent field
with isolated zeros, and on the cylinder between the caps it has the coordinates
of `v`. Nothing else is asked of `w` inside the caps. -/
structure Surgered (q : Point 2 → M) (v : M → Point N) (w : UnitTwoSphere → Point 3) : Prop where
  tangent : TangentVectorField sphere_smooth w
  isolated : IsolatedZeros w
  same : ∀ y : Point 2, 0 ≤ y 0 → y 0 ≤ 1 → unroll roll w y = unroll q v y

section
variable {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q) (h : SmoothSubmanifold 2 M)
  {v : M → Point N} (hv : TangentVectorField h v)
include S hv

lemma zero_unroll (y : Point 2) : unroll q v y = 0 ↔ v (q y) = 0 := by
  rw [← S.immersed.steep_unroll (S.op h) hv.2 y]
  exact ⟨fun e => by rw [e,map_zero],fun e => S.immersed.inj y (e.trans (map_zero _).symm)⟩

lemma unroll_flip (y : Point 2) : unroll q v (flip ε y+east) = flip ε (unroll q v y) :=
  unroll_slide S.immersed (S.op h) hv.2 S.pass y

lemma unroll_turn {x y : Point 2} (e : roll x = roll y) : unroll q v x = unroll q v y := by
  obtain ⟨a,l,hl⟩ := (roll_eq x y).mp e
  have k (z : Point 2) : q (ContinuousLinearMap.id ℝ (Point 2) z+!₂[0,(l:ℝ)]) = q z :=
    (S.turn z _ (add_zero (z 0)).symm ⟨l,rfl⟩).symm
  have := unroll_slide S.immersed (S.op h) hv.2 k x
  have yx : y = ContinuousLinearMap.id ℝ (Point 2) x+!₂[0,(l:ℝ)] := by
    ext i
    fin_cases i
    · change y 0 = x 0+0
      rw [a,add_zero]
    · exact hl
  rw [yx,this]
  rfl

/-- Some meridian misses the critical points. -/
lemma clear_meridian (hi : IsolatedZeros v) : ∃ c : ℝ, ∀ y : Point 2, y 0 = c → v (q y) ≠ 0 := by
  have := S.compact
  have fin : {p | v p = 0}.Finite := exercise_11_19 hv hi
  by_contra bad
  push Not at bad
  choose y hy zero using bad
  have inj : InjOn (fun c => q (y c)) (Ico 0 1) := fun a ha b hb e => by
    have := (S.apart (y a) (y b) e (by
      rw [hy,hy,abs_lt]
      constructor <;> linarith [ha.1,ha.2,hb.1,hb.2])).1
    rwa [hy,hy] at this
  exact (Ico_infinite (zero_lt_one (α := ℝ))) (Finite.of_injOn (fun c _ => zero c) inj fin)
end

/-- The first coordinate held between zero and one. -/
private def held (y : Point 2) : Point 2 := !₂[max 0 (min 1 (y 0)),y 1]

private lemma held_cont : Continuous held := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.max (continuous_const.min (by fun_prop))
  · change Continuous fun y : Point 2 => y 1
    fun_prop

private lemma held_mid {y : Point 2} (a : 0 ≤ y 0) (b : y 0 ≤ 1) : held y = y := by
  ext i
  fin_cases i
  · change max 0 (min 1 (y 0)) = y 0
    rw [min_eq_right b,max_eq_right a]
  · rfl

lemma roll_pole {x : UnitTwoSphere} (h : ¬ x.val 2^2 < 1) :
    x.val = !₂[0,0,1] ∨ x.val = !₂[0,0,-1] := by
  have g := globe_sum x
  have a : x.val 0 = 0 := by nlinarith [sq_nonneg (x.val 0),sq_nonneg (x.val 1)]
  have b : x.val 1 = 0 := by nlinarith [sq_nonneg (x.val 0),sq_nonneg (x.val 1)]
  have c : x.val 2^2 = 1 := by rw [a,b] at g; linarith
  rcases mul_self_eq_one_iff.mp ((_root_.sq _).symm.trans c) with c | c
  · refine .inl ?_
    ext i
    fin_cases i
    exacts [a,b,c]
  · refine .inr ?_
    ext i
    fin_cases i
    exacts [a,b,c]

section
variable {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q) (h : SmoothSubmanifold 2 M)
  {v : M → Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v)
  (clear : ∀ y : Point 2, y 0 = 0 → v (q y) ≠ 0)
include S hv clear

omit h hv in
lemma clear_top (y : Point 2) (y1 : y 0 = 1) : v (q y) ≠ 0 := by
  have k : flip ε (flip ε (y-east))+east = y := by rw [flip_twice S.sq,sub_add_cancel]
  rw [← k,S.pass]
  refine clear _ ?_
  change y 0-1 = 0
  rw [y1,sub_self]

include hi in
/-- The field extends over the caps. -/
theorem surgery_field : ∃ w, Surgered q v w := by
  classical
  have := S.compact
  let f := unroll q v
  have cf : Continuous f := S.immersed.unroll_cont (S.op h) hv.1 hv.2
  let g : Point 2 → Point 2 := f ∘ held
  have cg : Continuous g := cf.comp held_cont
  have turn (x y) (e : roll x = roll y) : g x = g y := by
    refine unroll_turn S h hv ?_
    obtain ⟨a,l,hl⟩ := (roll_eq x y).mp e
    refine roll_turn _ _ ?_ l hl
    change max 0 (min 1 (x 0)) = max 0 (min 1 (y 0))
    rw [a]
  let w := wrap g
  have near (y : Point 2) (a : 0 ≤ y 0) (b : y 0 ≤ 1) : unroll roll w y = f y := by
    rw [wrap_unroll turn]
    exact congrArg f (held_mid a b)
  have bound : ∃ B : ℝ, ∀ y, ‖g y‖ ≤ B := by
    obtain ⟨B,hB⟩ := box_compact.exists_bound_of_continuousOn cg.continuousOn
    refine ⟨B,fun y => ?_⟩
    let z : Point 2 := !₂[max 0 (min 1 (y 0)),Int.fract (y 1)]
    have zb : z ∈ box := fun i => by
      fin_cases i
      · exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
      · exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    have e : g z = g y := by
      refine unroll_turn S h hv (roll_turn _ _ ?_ ⌊y 1⌋ (Int.fract_add_floor _).symm)
      exact congrArg (· 0) (held_mid (y := z) (zb 0).1 (zb 0).2)
    exact e ▸ hB z zb
  obtain ⟨B,hB⟩ := bound
  have hw : TangentVectorField sphere_smooth w := ⟨wrap_cont turn cg hB,wrap_tangent turn⟩
  have fz : {p | v p = 0}.Finite := exercise_11_19 hv hi
  let A : Set UnitTwoSphere := {x | w x = 0 ∧ x.val 2^2 < 1}
  have inner {y : Point 2} (e : w (roll y) = 0) : 0 < y 0 ∧ y 0 < 1 ∧ v (q y) = 0 := by
    have e := (wrap_zero turn y).mp e
    have e' : v (q (held y)) = 0 := (zero_unroll S h hv _).mp e
    have a : 0 < y 0 := by
      by_contra k
      refine clear (held y) ?_ e'
      change max 0 (min 1 (y 0)) = 0
      exact max_eq_left ((min_le_right _ _).trans (not_lt.mp k))
    have b : y 0 < 1 := by
      by_contra k
      refine clear_top S clear (held y) ?_ e'
      change max 0 (min 1 (y 0)) = 1
      rw [min_eq_left (not_lt.mp k),max_eq_right zero_le_one]
    exact ⟨a,b,by rwa [held_mid a.le b.le] at e'⟩
  have fA : A.Finite := by
    refine Finite.of_injOn (f := closing q) (t := {p | v p = 0}) (fun x hx => ?_) (fun x hx x' hx' e => ?_) fz
    · obtain ⟨y,rfl⟩ := roll_onto hx.2
      change v (closing q (roll y)) = 0
      rw [closing_roll S]
      exact (inner hx.1).2.2
    · obtain ⟨y,rfl⟩ := roll_onto hx.2
      obtain ⟨z,rfl⟩ := roll_onto hx'.2
      rw [closing_roll S,closing_roll S] at e
      have a := inner hx.1
      have b := inner hx'.1
      refine (roll_eq y z).mpr (S.apart y z e (abs_lt.mpr ⟨?_,?_⟩)) <;> linarith [a.1,a.2.1,b.1,b.2.1]
  have fP : {x : UnitTwoSphere | ¬ x.val 2^2 < 1}.Finite := by
    refine Finite.of_finite_image (f := Subtype.val) (((finite_singleton (!₂[0,0,-1] : Point 3)).insert
      !₂[0,0,1]).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x,hx,rfl⟩
    exact roll_pole hx
  have fw : {x | w x = 0}.Finite := (fA.union fP).subset fun x hx => by
    by_cases k : x.val 2^2 < 1
    · exact .inl ⟨hx,k⟩
    · exact .inr k
  exact ⟨w,hw,(isolated_iff w).mpr fun x hx => ⟨hx,lone_of fw x⟩,near⟩

omit S h hv clear in
/-- Both caps are smooth discs in the sphere. -/
lemma caps_disc : (∃ W : Window 2 (sphere (0 : Point 3) 1),
      W.map '' closedBall 0 2 = {x | x.val 2 ≤ 0}) ∧
    ∃ (W : Window 2 (sphere (0 : Point 3) 1)) (r : ℝ), 0 < r ∧
      W.map '' closedBall 0 r = {x | tanh (2*π) ≤ x.val 2} := by
  let n : UnitTwoSphere := ⟨!₂[0,0,1],by
    rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp⟩
  have inn (x : UnitTwoSphere) : ⟪n.val,x.val⟫_ℝ = x.val 2 := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    change x.val 0*0+x.val 1*0+x.val 2*1 = _
    ring
  have b := abs_lt.mp (abs_tanh_lt_one (2*π))
  refine ⟨⟨stereo n,?_⟩,stereo (-n),√(4*(1-tanh (2*π))/(1+tanh (2*π))),?_,?_⟩
  · rw [stereo_cap n (by norm_num)]
    ext x
    change ⟪n.val,x.val⟫_ℝ ≤ _ ↔ x.val 2 ≤ 0
    rw [inn]
    norm_num
  · exact sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  · rw [stereo_cap _ (sqrt_nonneg _),sq_sqrt (div_pos (by linarith) (by linarith)).le]
    ext x
    change ⟪-n.val,x.val⟫_ℝ ≤ _ ↔ tanh (2*π) ≤ x.val 2
    rw [inner_neg_left,inn]
    have p : 1+tanh (2*π) ≠ 0 := by linarith
    have e : (4*(1-tanh (2*π))/(1+tanh (2*π))-4)/(4*(1-tanh (2*π))/(1+tanh (2*π))+4) =
        -tanh (2*π) := by
      field_simp
      ring
    rw [e,neg_le_neg_iff]

/-- The two caps sewn along their rims into a sphere, and the field `u` that `w`
makes on it: the lower cap is the lower half, and the upper cap becomes the upper
half by way of `step`. -/
structure SewnField {ε : ℝ} (hε : ε^2 = 1) (w u : UnitTwoSphere → Point 3) : Prop where
  tangent : TangentVectorField sphere_smooth u
  isolated : IsolatedZeros u
  lower : ∀ p, p.val 2 ≤ 0 → u p = w p
  upper : ∀ (σ τ : Window 2 (sphere (0 : Point 3) 1)), Over (step hε) σ τ → ∀ y,
    0 ≤ (σ.map y).val 2 → σ.pull u y = τ.pull w y

/-- The count of indices after surgery. The zeros of `w` on the cylinder are the
zeros of `v`, with the same indices. All indices of `w` add up to two because it
lives on a sphere. Those at the new zeros, in the caps, also add up to two because
the caps make a sphere of their own. So the indices of `v` add up to zero. -/
theorem surgery_count {w : UnitTwoSphere → Point 3} (W : Surgered q v w) :
    ∃ (Z : Finset M) (X Y : Finset UnitTwoSphere), (∀ p, p ∈ Z ↔ v p = 0) ∧
      (∀ x, x ∈ X ↔ w x = 0 ∧ x ∈ band) ∧
      (∀ x, x ∈ Y ↔ w x = 0 ∧ (x.val 2 ≤ 0 ∨ tanh (2*π) ≤ x.val 2)) ∧
      BijOn (closing q) X Z ∧ (∀ x ∈ X, site h v (closing q x) = site sphere_smooth w x) ∧
      ∑ p ∈ Z, site h v p + ∑ x ∈ Y, site sphere_smooth w x = 2 ∧
      (∃ u, SewnField S.sq w u ∧ ∑ x ∈ Y, site sphere_smooth w x = total sphere_smooth u) ∧
      ∑ x ∈ Y, site sphere_smooth w x = 2 ∧ ∑ p ∈ Z, site h v p = 0 := by
  classical
  have := S.compact
  have zero (y : Point 2) (a : 0 ≤ y 0) (b : y 0 ≤ 1) : w (roll y) = 0 ↔ v (q y) = 0 := by
    rw [← zero_unroll S h hv,← W.same y a b]
    rw [← roll_immersed.steep_unroll roll_open W.tangent.2 y]
    exact ⟨fun e => roll_immersed.inj y (e.trans (map_zero _).symm),fun e => by rw [e,map_zero]⟩
  have fw : {x | w x = 0}.Finite := exercise_11_19 W.tangent W.isolated
  let X := fw.toFinset.filter (· ∈ band)
  have memX (x) : x ∈ X ↔ w x = 0 ∧ x ∈ band := by simp [X]
  have open' {x} (hx : x ∈ X) : ∃ y : Point 2, 0 < y 0 ∧ y 0 < 1 ∧ roll y = x := by
    obtain ⟨e,b⟩ := (memX x).mp hx
    obtain ⟨y,y0,y1,rfl⟩ := band_roll b
    have e := (zero y y0 y1).mp e
    exact ⟨y,lt_of_le_of_ne y0 fun k => clear y k.symm e,lt_of_le_of_ne y1 fun k =>
      clear_top S clear y k e,rfl⟩
  have onto (p : M) (e : v p = 0) : ∃ x ∈ X, closing q x = p := by
    obtain ⟨y,y0,y1,rfl⟩ := S.reach p
    exact ⟨roll y,(memX _).mpr ⟨(zero y y0 y1.le).mpr e,(roll_low y).mpr y0,(roll_high y).mpr y1.le⟩,
      closing_roll S y⟩
  have into (x) (hx : x ∈ X) : v (closing q x) = 0 := by
    obtain ⟨y,y0,y1,rfl⟩ := open' hx
    rw [closing_roll S]
    exact (zero y y0.le y1.le).mp ((memX _).mp hx).1
  have inj : InjOn (closing q) X := fun x hx x' hx' e => by
    obtain ⟨y,y0,y1,rfl⟩ := open' hx
    obtain ⟨z,z0,z1,rfl⟩ := open' hx'
    rw [closing_roll S,closing_roll S] at e
    exact (roll_eq y z).mpr (S.apart y z e (abs_lt.mpr ⟨by linarith,by linarith⟩))
  let Z := X.image (closing q)
  have memZ (p) : p ∈ Z ↔ v p = 0 := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨x,hx,e⟩ => e ▸ into x hx,onto p⟩
  have fz : {p | v p = 0}.Finite := Z.finite_toSet.subset fun p hp => (memZ p).mpr hp
  have same (x) (hx : x ∈ X) : site h v (closing q x) = site sphere_smooth w x := by
    obtain ⟨y,y0,y1,rfl⟩ := open' hx
    have cf := S.immersed.unroll_cont (S.op h) hv.1 hv.2
    rw [closing_roll S,site_unrolled h S.immersed hv cf
      (Eventually.of_forall (S.immersed.steep_unroll (S.op h) hv.2)) (lone_of fz _),
      site_unrolled sphere_smooth roll_immersed W.tangent cf ?_ (lone_of fw _)]
    have c : Continuous fun z : Point 2 => z 0 := by fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds y0),
      c.continuousAt.eventually (gt_mem_nhds y1)] with z a b
    rw [← W.same z (le_of_lt a) (le_of_lt b)]
    exact roll_immersed.steep_unroll roll_open W.tangent.2 z
  obtain ⟨u,hu,iu,low,up,Y,memY,sY,two⟩ := caps_sewn S.sq S.sign W.tangent W.isolated
    (fun y y0 e => clear y y0 ((zero y y0.ge (y0 ▸ zero_le_one)).mp e)) (fun y y0 => by
      have t : (flip ε y+east) 0 = 1 := by
        change y 0+1 = 1
        rw [y0,zero_add]
      rw [W.same y y0.ge (y0 ▸ zero_le_one),W.same _ (t ▸ zero_le_one) t.le,unroll_flip S h hv])
  have sZ : ∑ p ∈ Z, site h v p = ∑ x ∈ X, site sphere_smooth w x := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl same
  have dis : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy => by
    obtain ⟨y,y0,y1,rfl⟩ := open' hx
    rcases ((memY _).mp hy).2 with k | k
    · rw [← tanh_zero,← mul_zero (2*π),roll_two,tanh_le] at k
      linarith
    · rw [show tanh (2*π) = tanh (2*π*1) by rw [mul_one],roll_two,tanh_le] at k
      linarith
  have all : ∑ p ∈ Z, site h v p+∑ x ∈ Y, site sphere_smooth w x = 2 := by
    rw [sZ,← Finset.sum_union dis,← round_total W.tangent W.isolated]
    refine (total_eq sphere_smooth W.tangent fun x e => ?_).symm
    rw [Finset.mem_union,memX,memY]
    by_cases a : x.val 2 ≤ 0
    · exact .inr ⟨e,.inl a⟩
    · by_cases b : tanh (2*π) ≤ x.val 2
      · exact .inr ⟨e,.inr b⟩
      · exact .inl ⟨e,(not_le.mp a).le,(not_le.mp b).le⟩
  refine ⟨Z,X,Y,memZ,memX,memY,⟨fun x hx => Finset.mem_image_of_mem _ hx,inj,fun p hp => ?_⟩,same,
    all,⟨u,⟨hu,iu,low,up⟩,sY⟩,sY.trans two,by linarith⟩
  exact onto p ((memZ p).mp hp)
end

end
end Kinsey.TopologyOfSurfaces.Chapter11
