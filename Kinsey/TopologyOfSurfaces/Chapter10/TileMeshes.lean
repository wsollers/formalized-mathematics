import Kinsey.TopologyOfSurfaces.Chapter10.TileSweeps
import Mathlib.Topology.Perfect

/-!
Small tiles. When the first region is the round disc, both regions can be cut into
tiles which are small in both shadows.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology PlaneLogs Function
open scoped ComplexConjugate
noncomputable section

lemma Loop.nontrivial {X : Type*} [TopologicalSpace X] {C : Set X} (h : Loop C) :
    C.Nontrivial := by
  obtain ⟨e⟩ := h
  refine ⟨_,(e 1).2,_,(e (-1)).2,fun k => ?_⟩
  have := congrArg (fun z : Circle => (z:ℂ)) (e.injective (Subtype.ext k))
  norm_num at this

/-- Visible points of a loop are dense in it, also off a finite set. -/
lemma good_points {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) {p₀ : Pair} (h₀ : p₀ ∈ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ G, p ∉ R ∧ dist (f p) (f p₀) < ε ∧ Access (inside (g '' G)) (g p) := by
  let N : Set Pair := {p | p ∈ G ∧ p ∉ R ∧ dist (f p) (f p₀) < ε}
  have cG : IsCompact G := s.base.compact
  have con : IsPreconnected G := by
    obtain ⟨e⟩ := s.base
    exact isPreconnected_iff_preconnectedSpace.mpr
      (e.surjective.denseRange.preconnectedSpace e.continuous)
  have nN : N.Nonempty := by
    have acc := con.preperfect_of_nontrivial s.base.nontrivial p₀ h₀
    rw [accPt_iff_frequently] at acc
    have near : ∀ᶠ y in 𝓝 p₀, dist (f y) (f p₀) < ε :=
      s.duo.left.continuousAt (ball_mem_nhds _ hε)
    have off : ∀ᶠ y in 𝓝 p₀, y ∉ (R ∩ G) \ {p₀} :=
      (s.few.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl
    obtain ⟨y,⟨ne,hy⟩,a,b⟩ := (acc.and_eventually (near.and off)).exists
    exact ⟨y,hy,fun k => b ⟨⟨k,hy⟩,ne⟩,a⟩
  obtain ⟨p₁,h₁⟩ := nN
  have rest : G \ N = (G ∩ {p | ε ≤ dist (f p) (f p₀)}) ∪ R ∩ G := by
    ext p
    simp only [N,mem_sdiff,mem_setOf_eq,mem_union,mem_inter_iff,not_and,not_lt]
    tauto
  have cF : IsCompact (g '' (G \ N)) := by
    rw [rest]
    refine ((cG.inter_right ?_).union (s.compact.inter cG)).image s.duo.right
    exact isClosed_le continuous_const (s.duo.left.dist continuous_const)
  have n₁ : g p₁ ∉ g '' (G \ N) := by
    rintro ⟨q,hq,e⟩
    exact hq.2 (s.right.inj (Or.inl hq.1) (Or.inl h₁.1) e ▸ h₁)
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp cF.isClosed.isOpen_compl _ n₁
  have lg := s.symm.frame
  have cl : g p₁ ∈ closure (inside (g '' G)) := by
    rw [inside_closure lg]; exact Or.inr ⟨p₁,h₁.1,rfl⟩
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp cl (r/2) (by positivity)
  obtain ⟨_,⟨p,hp,rfl⟩,least⟩ := lg.compact.exists_isMinOn ⟨_,p₁,h₁.1,rfl⟩
    (continuous_const.dist continuous_id : Continuous fun z => dist y z).continuousOn
  have lp : dist y (g p) ≤ dist y (g p₁) := least ⟨p₁,h₁.1,rfl⟩
  have pN : p ∈ N := by
    by_contra n
    refine hr (?_ : g p ∈ ball (g p₁) r) ⟨p,⟨hp,n⟩,rfl⟩
    rw [mem_ball]
    have := dist_triangle_left (g p) (g p₁) y
    rw [dist_comm (g p₁) y] at d
    linarith
  refine ⟨p,hp,pN.2.1,pN.2.2,y,hy,?_⟩
  have ne : 0 < dist y (g p) := dist_pos.mpr fun e => hy.1 (e ▸ ⟨p,hp,rfl⟩)
  have cl : Continuous fun t : ℝ => AffineMap.lineMap (k := ℝ) y (g p) t := by fun_prop
  have sub : (fun t : ℝ => AffineMap.lineMap (k := ℝ) y (g p) t) '' Ico 0 1 ⊆
      inside (g '' G) := by
    refine stay_inside lg (isPreconnected_Ico.image _ cl.continuousOn) ?_
      ⟨0,⟨le_rfl,one_pos⟩,AffineMap.lineMap_apply_zero _ _⟩ hy
    rintro _ ⟨t,ht,rfl⟩ k
    have a : dist y (g p) ≤ dist y (AffineMap.lineMap (k := ℝ) y (g p) t) := least k
    rw [dist_comm y (AffineMap.lineMap y (g p) t),dist_lineMap_left,
      Real.norm_of_nonneg ht.1] at a
    nlinarith [ht.2]
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.2.eq_or_lt with rfl | t1
  · right; simp
  · exact Or.inl (sub ⟨t,⟨ht.1,t1⟩,rfl⟩)

/-- A point of the outer loop off the net is on one tile only. -/
lemma Stage.only {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) (round : Convex ℝ (inside (f '' G))) {p : Pair} (hp : p ∈ G)
    (n : p ∉ R) {K L : Set Pair} (hK : K ∈ T) (hL : L ∈ T) (pK : p ∈ K) (pL : p ∈ L) :
    K = L := by
  have nf : f p ∉ f '' R := by
    rintro ⟨q,hq,e⟩
    exact n (s.left.inj (Or.inr hq) (Or.inl hp) e ▸ hq)
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp
    (s.compact.image s.duo.left).isClosed.isOpen_compl _ nf
  have near {K : Set Pair} (hK : K ∈ T) (pK : p ∈ K) :
      ∃ z ∈ inside (f '' K), z ∈ ball (f p) r ∩ inside (f '' G) := by
    have : f p ∈ closure (inside (f '' K)) := by
      rw [inside_closure (s.shadow hK)]; exact Or.inr ⟨p,pK,rfl⟩
    obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp this r r0
    exact ⟨z,hz,by rwa [mem_ball,dist_comm],s.sub_inside hK hz⟩
  obtain ⟨z,hz,mz⟩ := near hK pK
  obtain ⟨w,hw,mw⟩ := near hL pL
  obtain ⟨M,hM,sub⟩ := s.home ⟨⟨z,mz⟩,((convex_ball _ _).inter round).isPreconnected⟩ (by
    rintro v hv k
    rw [image_union] at k
    exact k.elim hv.2.1 (hr hv.1)) inter_subset_right
  exact (s.same hK hM hz (sub mz)).trans (s.same hL hM hw (sub mw)).symm

lemma circle_inside : inside (sphere (0:ℂ) 1) = ball 0 1 := by
  have h : Loop (sphere (0:ℂ) 1) := by
    refine loop_of_map (f := fun z : Circle => (z:ℂ)) ?_ ?_ |> fun k => ?_
    all_goals first
    | exact continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)
    | exact fun a b e => Circle.ext e
    | (convert k using 1
       ext z
       rw [mem_sphere_zero_iff_norm]
       exact ⟨fun e => ⟨⟨z,mem_sphere_zero_iff_norm.mpr e⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.norm_coe⟩)
  refine inside_unique h isOpen_ball ⟨⟨0,by simp⟩,(convex_ball _ _).isPreconnected⟩ isBounded_ball
    (fun z hz k => ?_) (frontier_ball _ one_ne_zero).le
  exact (mem_ball.mp hz).ne (mem_sphere.mp k)

lemma on_circle {a b : ℂ} (ha : a ∈ sphere (0:ℂ) 1) (hb : b ∈ sphere (0:ℂ) 1) (ne : a ≠ b)
    {r : ℝ} (h : dot a (b-a) r ∈ sphere (0:ℂ) 1) : dot a (b-a) r = a ∨ dot a (b-a) r = b := by
  have sq {z : ℂ} (h : z ∈ sphere (0:ℂ) 1) : normSq z = 1 := by
    rw [normSq_eq_norm_sq,mem_sphere_zero_iff_norm.mp h]; norm_num
  have e : normSq (dot a (b-a) r) = (1-r)*normSq a+r*normSq b-r*(1-r)*normSq (b-a) := by
    simp [dot,normSq_apply]; ring
  rw [sq h,sq ha,sq hb] at e
  have z : r*(1-r)*normSq (b-a) = 0 := by linarith
  rcases mul_eq_zero.mp z with z | z
  · rcases mul_eq_zero.mp z with rfl | z
    · left; simp [dot]
    · right
      obtain rfl : r = 1 := by linarith
      simp [dot]
  · exact absurd (sub_eq_zero.mp (normSq_eq_zero.mp z)).symm ne

/-- A line through two visible points of the round loop. -/
lemma Stage.seen {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) (disc : f '' G = sphere 0 1) {p q : Pair} (hp : p ∈ G) (hq : q ∈ G)
    (ne : f p ≠ f q) (np : p ∉ R) (nq : q ∉ R) (ap : Access (inside (g '' G)) (g p))
    (aq : Access (inside (g '' G)) (g q)) :
    ∀ K ∈ T, Seen f g (f p) (f q-f p) K := by
  have round : Convex ℝ (inside (f '' G)) := by
    rw [disc,circle_inside]; exact convex_ball _ _
  have one {K : Set Pair} (hK : K ∈ T) {p : Pair} (pK : p ∈ K) (hp : p ∈ G) (np : p ∉ R)
      (ap : Access (inside (g '' G)) (g p)) : Access (inside (g '' K)) (g p) := by
    have n : g p ∉ g '' R := by
      rintro ⟨q,hq,e⟩
      exact np (s.right.inj (Or.inr hq) (Or.inl hp) e ▸ hq)
    obtain ⟨W,cW,sW,lW,fin⟩ := (ap.avoid (s.compact.image s.duo.right).isClosed n).tail
      fun k => k.1.1 ⟨p,hp,rfl⟩
    obtain ⟨L,hL,sub⟩ := s.symm.home cW (fun z hz k => by
      rw [image_union] at k
      exact k.elim (sW hz).1.1 (sW hz).2) (sW.trans sdiff_subset)
    have pL : p ∈ L := by
      have := closure_mono sub lW
      rw [inside_closure (s.symm.shadow hL)] at this
      rcases this with k | ⟨q,hq,e⟩
      · exact absurd ⟨p,Or.inl hp,rfl⟩ (s.right.free L hL _ k)
      · exact s.right.inj (s.within L hL hq) (Or.inl hp) e ▸ hq
    exact s.only round hp np hL hK pL pK ▸ fin _ sub
  intro K hK u v c x hx e
  by_cases xG : x ∈ G
  swap
  · exact s.symm.visible hK hx (Or.inl xG)
  have hit : ∀ r, f x = dot (f p) (f q-f p) r → f x = f p ∨ f x = f q := fun r e => by
    have m {y : Pair} (hy : y ∈ G) : f y ∈ sphere (0:ℂ) 1 := disc ▸ ⟨y,hy,rfl⟩
    have := on_circle (m hp) (m hq) ne (r := r) (e ▸ m xG)
    rwa [← e] at this
  rcases e.elim (hit u) (hit v) with k | k
  · exact s.left.inj (Or.inl xG) (Or.inl hp) k ▸ one hK (s.left.inj (Or.inl xG)
      (Or.inl hp) k ▸ hx) hp np ap
  · exact s.left.inj (Or.inl xG) (Or.inl hq) k ▸ one hK (s.left.inj (Or.inl xG)
      (Or.inl hq) k ▸ hx) hq nq aq

/-- No tile crosses the strip about the level `c`. -/
def Split (f : Pair → ℂ) (e : ℂ) (c η : ℝ) (T : Set (Set Pair)) : Prop :=
  ∀ K ∈ T, ∀ x ∈ inside (f '' K), ∀ y ∈ inside (f '' K),
    ¬ ((conj e*x).re < c-η ∧ c+η < (conj e*y).re)

lemma Split.finer {f g : Pair → ℂ} {e : ℂ} {c η : ℝ} {T T' : Set (Set Pair)}
    (h : Split f e c η T) (k : Finer f g T T') : Split f e c η T' := fun K hK x hx y hy => by
  obtain ⟨L,hL,sub,-⟩ := k K hK
  exact h L hL x (sub hx) y (sub hy)

section
variable {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
  (s : Stage f g G R T) (disc : f '' G = sphere 0 1)
include s disc

/-- Cuts along a line in the other region. -/
lemma split_right {e : ℂ} (he : conj e*e = 1) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R' T', Stage f g G R' T' ∧ Finer f g T T' ∧ Split g e c η T' := by
  have rim : ∀ p ∈ G, ∃ r > 0, ∀ y ∈ ball (f p) r, y ∈ inside (f '' G) →
      ∀ t ∈ Ioc (0:ℝ) 1, AffineMap.lineMap (f p) y t ∉ f '' G := by
    intro p hp
    refine ⟨1,one_pos,fun y _ hy t ht k => ?_⟩
    have m : f p ∈ sphere (0:ℂ) 1 := disc ▸ ⟨p,hp,rfl⟩
    rw [disc] at k hy
    rw [circle_inside,mem_ball_zero_iff] at hy
    rw [mem_sphere_zero_iff_norm] at k m
    have := norm_add_le ((1-t)•f p) (t•y)
    rw [← AffineMap.lineMap_apply_module,k,norm_smul,norm_smul,m,
      Real.norm_of_nonneg ht.1.le,Real.norm_of_nonneg (by linarith [ht.2])] at this
    nlinarith [ht.1]
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  have d0 : -(Complex.I*e) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero I_ne_zero e0)
  obtain ⟨R',T',s',fine,thin⟩ := s.symm.sweep (a := c*e) (Or.inl rim) d0 hη
    (fun K hK u v _ p hp _ => s.visible hK hp (or_iff_not_imp_left.mpr fun k =>
      rim p (not_not.mp k)))
  have lev (z : ℂ) : height (c*e) (-(Complex.I*e)) z = (conj e*z).re-c := by
    have : conj (-(Complex.I*e))*(z-c*e) = Complex.I*(conj e*z-c) := by
      rw [map_neg,map_mul,conj_I]
      linear_combination (-Complex.I*c)*he
    rw [height,this]
    simp
  refine ⟨R',T',s'.symm,fine.symm,fun K hK x hx y hy k => thin K hK x hx y hy ?_⟩
  rw [lev,lev]
  exact ⟨by linarith [k.1],by linarith [k.2]⟩

/-- Cuts along a line in the round disc. -/
lemma split_left {e : ℂ} (he : conj e*e = 1) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R' T', Stage f g G R' T' ∧ Finer f g T T' ∧ Split f e c η T' := by
  have ne1 : ‖e‖ = 1 := by
    have := congrArg norm he
    rw [norm_mul,Complex.norm_conj,norm_one] at this
    nlinarith [norm_nonneg e]
  have round : Convex ℝ (inside (f '' G)) := by
    rw [disc,circle_inside]; exact convex_ball _ _
  have small {K : Set Pair} (hK : K ∈ T) {z : ℂ} (hz : z ∈ inside (f '' K)) :
      |(conj e*z).re| < 1 := by
    have := s.sub_inside hK hz
    rw [disc,circle_inside,mem_ball_zero_iff] at this
    refine (abs_re_le_norm _).trans_lt ?_
    rwa [norm_mul,Complex.norm_conj,ne1,one_mul]
  by_cases hc : |c| < 1
  swap
  · refine ⟨R,T,s,Finer.refl f g T,fun K hK x hx y hy k => hc (abs_lt.mpr ⟨?_,?_⟩)⟩
    · linarith [(abs_lt.mp (small hK hx)).1,k.1]
    · linarith [(abs_lt.mp (small hK hy)).2,k.2]
  have c2 : 0 < 1-c^2 := by nlinarith [(abs_lt.mp hc).1,(abs_lt.mp hc).2]
  let w := √(1-c^2)
  have w0 : 0 < w := Real.sqrt_pos.mpr c2
  have w2 : w*w = 1-c^2 := Real.mul_self_sqrt c2.le
  have w1 : w ≤ 1 := by nlinarith
  have rim (w' : ℝ) (h : w'*w' = 1-c^2) : e*(c+w'*Complex.I) ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_mul,ne1,one_mul]
    have : ‖(c+w'*Complex.I : ℂ)‖^2 = 1 := by
      rw [← normSq_eq_norm_sq,normSq_apply]; simp; nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  let A : ℂ := e*(c+w*Complex.I)
  let B : ℂ := e*(c+(-w:ℝ)*Complex.I)
  obtain ⟨a,ha,ea⟩ : A ∈ f '' G := disc ▸ rim w w2
  obtain ⟨b,hb,eb⟩ : B ∈ f '' G := disc ▸ rim (-w) (by linarith)
  let ε := min (w*η/12) (w/2)
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ w*η/12 := min_le_left _ _
  have ε2 : ε ≤ w/2 := min_le_right _ _
  obtain ⟨p,hp,np,dp,ap⟩ := good_points s ha ε0
  obtain ⟨q,hq,nq,dq,aq⟩ := good_points s hb ε0
  rw [ea,dist_eq_norm] at dp
  rw [eb,dist_eq_norm] at dq
  have AB : B-A = -(2*w*Complex.I*e) := by simp only [A,B]; push_cast; ring
  have nAB : ‖B-A‖ = 2*w := by
    rw [AB,norm_neg,norm_mul,norm_mul,norm_mul,ne1,norm_I,norm_real,Real.norm_of_nonneg w0.le]
    norm_num
  have dd : ‖(f q-f p)-(B-A)‖ < 2*ε := by
    rw [show (f q-f p)-(B-A) = (f q-B)-(f p-A) by ring]
    linarith [norm_sub_le (f q-B) (f p-A)]
  have ne : f p ≠ f q := by
    intro k
    rw [k,sub_self,zero_sub,norm_neg,nAB] at dd
    linarith
  obtain ⟨R',T',s',fine,thin⟩ := s.sweep (a := f p) (d := f q-f p) (Or.inr round)
    (sub_ne_zero.mpr ne.symm) (mul_pos w0 hη) (s.seen disc hp hq ne np nq ap aq)
  have lev (z : ℂ) : height A (B-A) z = 2*w*((conj e*z).re-c) := by
    have : conj (B-A)*(z-A) = Complex.I*((2*w:ℝ)*(conj e*z-c-w*Complex.I)) := by
      rw [AB,map_neg,map_mul,map_mul,map_mul,conj_I,conj_ofReal]
      simp only [A,map_ofNat]
      push_cast
      linear_combination (-2*w*Complex.I*(c+w*Complex.I))*he
    rw [height,this]
    simp
  have close {z : ℂ} (hz : ‖z‖ ≤ 1) :
      |height (f p) (f q-f p) z-height A (B-A) z| ≤ 6*ε := by
    have k : height (f p) (f q-f p) z-height A (B-A) z =
        (conj ((f q-f p)-(B-A))*(z-f p)-conj (B-A)*(f p-A)).im := by
      rw [height,height,← sub_im]
      congr 1
      simp only [map_sub]
      ring
    have n1 : ‖f p‖ = 1 := by
      have : f p ∈ sphere (0:ℂ) 1 := disc ▸ ⟨p,hp,rfl⟩
      exact mem_sphere_zero_iff_norm.mp this
    rw [k]
    refine (abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,nAB]
    have : ‖z-f p‖ ≤ 2 := by linarith [norm_sub_le z (f p)]
    nlinarith [norm_nonneg (z-f p),norm_nonneg (f p-A),norm_nonneg ((f q-f p)-(B-A))]
  refine ⟨R',T',s',fine,fun K hK x hx y hy k => thin K hK x hx y hy ?_⟩
  have unit {z : ℂ} (hz : z ∈ inside (f '' K)) : ‖z‖ ≤ 1 := by
    have := s'.sub_inside hK hz
    rw [disc,circle_inside,mem_ball_zero_iff] at this
    exact this.le
  have hx' := abs_le.mp (close (unit hx))
  have hy' := abs_le.mp (close (unit hy))
  rw [lev] at hx' hy'
  have k1 : w*((conj e*x).re-c) < w*(-η) := mul_lt_mul_of_pos_left (by linarith [k.1]) w0
  have k2 : w*η < w*((conj e*y).re-c) := mul_lt_mul_of_pos_left (by linarith [k.2]) w0
  constructor <;> nlinarith
end

/-- Finitely many lasting demands can be met together. -/
lemma all_cuts {f g : Pair → ℂ} {G : Set Pair} {ι : Type} [DecidableEq ι]
    (P : ι → Set (Set Pair) → Prop)
    (mono : ∀ i T T', P i T → Finer f g T T' → P i T')
    (step : ∀ i R T, Stage f g G R T → ∃ R' T', Stage f g G R' T' ∧ Finer f g T T' ∧ P i T')
    (F : Finset ι) {R : Set Pair} {T : Set (Set Pair)} (s : Stage f g G R T) :
    ∃ R' T', Stage f g G R' T' ∧ Finer f g T T' ∧ ∀ i ∈ F, P i T' := by
  induction F using Finset.induction_on with
  | empty => exact ⟨R,T,s,Finer.refl f g T,by simp⟩
  | insert i F _ ih =>
    obtain ⟨R₁,T₁,s₁,h₁,k₁⟩ := ih
    obtain ⟨R₂,T₂,s₂,h₂,k₂⟩ := step i R₁ T₁ s₁
    refine ⟨R₂,T₂,s₂,h₁.trans h₂,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact k₂
    · exact mono _ _ _ (k₁ j hj) h₂

/-- All tiles can be made small in both shadows. -/
theorem small_tiles {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) (disc : f '' G = sphere 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R' T', Stage f g G R' T' ∧ Finer f g T T' ∧ ∀ K ∈ T',
      (∀ x ∈ inside (f '' K), ∀ y ∈ inside (f '' K), dist x y ≤ ε) ∧
      ∀ x ∈ inside (g '' K), ∀ y ∈ inside (g '' K), dist x y ≤ ε := by
  classical
  let h := ε/8
  have h0 : 0 < h := by positivity
  obtain ⟨M,hM⟩ := ((inside_bounded s.frame).union (inside_bounded s.symm.frame)).exists_norm_le
  obtain ⟨Z,hZ⟩ := marks M (δ := 2*h) (by positivity)
  let way (b : Bool) : ℂ := if b then 1 else Complex.I
  let sh (b : Bool) : Pair → ℂ := if b then f else g
  have unit (b) : conj (way b)*way b = 1 := by cases b <;> simp [way]
  obtain ⟨R',T',s',fine,all⟩ := all_cuts (f := f) (g := g) (G := G)
    (fun (i : Bool × Bool × ℝ) T => Split (sh i.1) (way i.2.1) i.2.2 h T)
    (by
      rintro ⟨_ | _,b,c⟩ T T' k l
      · exact Split.finer (f := g) (g := f) k l.symm
      · exact Split.finer (f := f) (g := g) k l)
    (by
      rintro ⟨_ | _,b,c⟩ R T s
      · exact split_right s disc (unit b) c h0
      · exact split_left s disc (unit b) c h0)
    (Finset.univ ×ˢ (Finset.univ ×ˢ Z)) s
  refine ⟨R',T',s',fine,fun K hK => ?_⟩
  have go (b : Bool) (bd : ∀ x ∈ inside (sh b '' K), ‖x‖ ≤ M) :
      ∀ x ∈ inside (sh b '' K), ∀ y ∈ inside (sh b '' K), dist x y ≤ ε := by
    have one (v : Bool) {x y : ℂ} (hx : x ∈ inside (sh b '' K)) (hy : y ∈ inside (sh b '' K)) :
        (conj (way v)*y).re-(conj (way v)*x).re ≤ 4*h := by
      by_contra l
      have nv : ‖way v‖ = 1 := by cases v <;> simp [way]
      have bound {z : ℂ} (hz : z ∈ inside (sh b '' K)) : |(conj (way v)*z).re| ≤ M := by
        refine (abs_re_le_norm _).trans ?_
        rw [norm_mul,Complex.norm_conj,nv,one_mul]
        exact bd z hz
      have bx := abs_le.mp (bound hx)
      have b_y := abs_le.mp (bound hy)
      have l := not_le.mp l
      obtain ⟨c,hc,c1,c2⟩ := hZ ((conj (way v)*x).re+h) ((conj (way v)*y).re-h)
        (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
      exact all (b,v,c) (by simp [hc]) K hK x hx y hy ⟨by linarith,by linarith⟩
    intro x hx y hy
    have r1 := one true hx hy
    have r2 := one true hy hx
    have i1 := one false hx hy
    have i2 := one false hy hx
    simp [way] at r1 r2 i1 i2
    rw [dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re,sub_im]
    have e : 8*h = ε := by simp only [h]; ring
    have := abs_le.mpr (⟨by linarith,by linarith⟩ : -(4*h) ≤ x.re-y.re ∧ x.re-y.re ≤ 4*h)
    have := abs_le.mpr (⟨by linarith,by linarith⟩ : -(4*h) ≤ x.im-y.im ∧ x.im-y.im ≤ 4*h)
    linarith
  exact ⟨go true fun x hx => hM x (Or.inl (s'.sub_inside hK hx)),
    go false fun x hx => hM x (Or.inr (s'.symm.sub_inside hK hx))⟩

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
