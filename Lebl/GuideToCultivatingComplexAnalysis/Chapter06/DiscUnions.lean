import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Collars
import Mathlib.Analysis.InnerProductSpace.Convex

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Complex OnePoint Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology Classical
variable {p x : ℂ} {K V : Set ℂ} {r : ℝ} {Z : Finset ℂ}

private def invCoord (p y : ℂ) := (y-p)⁻¹

private lemma invCoordOn (hp : p ∈ K) : ContinuousOn (invCoord p) Kᶜ ∧
    MapsTo (invCoord p) Kᶜ (outside p K) := by
  have n (y) (hy : y ∈ Kᶜ) : y-p ≠ 0 := sub_ne_zero.mpr (fun h => hy (h.symm ▸ hp))
  refine ⟨(continuousOn_id.sub continuousOn_const).inv₀ n,fun y hy =>
    (outsideBack (inv_ne_zero (n y hy))).mpr ?_⟩
  simpa [invCoord,add_comm] using hy

-- In a small ball about x, every disc encountered contains x. A point
-- outside their union can therefore move radially outwards, never inwards.
private lemma radialEscape (e : K = ⋃ c ∈ Z, closedBall c r) (hp : p ∈ K) (hx : x ∈ K) :
    ∃ R > (0:ℝ), ∃ A ⊆ outside p K, IsCompact A ∧ ∀ y ∈ ball x R \ K,
      ∃ z ∈ A, z ∈ connectedComponentIn (outside p K) (invCoord p y) := by
  let T := {c ∈ (↑Z : Set ℂ) | x ∉ closedBall c r}
  have a : IsClosed (⋃ c ∈ T, closedBall c r) :=
    (Z.finite_toSet.subset (show T ⊆ (↑Z : Set ℂ) from fun _ h => h.1)).isClosed_biUnion
      fun _ _ => isClosed_closedBall
  obtain ⟨δ,d,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (a.isOpen_compl.mem_nhds (show x ∉ ⋃ c ∈ T, closedBall c r from by
      intro j; obtain ⟨_,h,l⟩ := mem_iUnion₂.mp j; exact h.2 l))
  have near (q) (h : q ∈ closedBall x δ) (j : q ∈ K) :
      ∃ c ∈ Z, x ∈ closedBall c r ∧ q ∈ closedBall c r := by
    rw [e] at j
    obtain ⟨c,b,u⟩ := mem_iUnion₂.mp j
    exact ⟨c,b,Classical.byContradiction fun n => k h (mem_iUnion₂.mpr ⟨c,⟨b,n⟩,u⟩),u⟩
  let mid := fun q : ℂ => (1/2:ℝ) • x + (1/2:ℝ) • q
  let B := sphere x δ ∩ mid ⁻¹' (interior K)ᶜ
  have cB : IsCompact B := (isCompact_sphere ..).inter_right
    (isOpen_interior.isClosed_compl.preimage (show Continuous mid by unfold mid; fun_prop))
  have b : B ⊆ Kᶜ := by
    intro q h j
    obtain ⟨c,hc,v,w⟩ := near q (sphere_subset_closedBall h.1) j
    have ne : x ≠ q := fun u => d.ne' ((mem_sphere.mp h.1).symm.trans (dist_eq_zero.mpr u.symm))
    apply h.2
    apply interior_mono (show closedBall c r ⊆ K by
      rw [e]; exact fun _ i => mem_iUnion₂.mpr ⟨c,hc,i⟩)
    exact strictConvex_closedBall ℝ c r v w ne (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨C,M⟩ := invCoordOn hp
  refine ⟨δ/2,half_pos d,_,(M.mono_left b).image_subset,
    cB.image_of_continuousOn (C.mono b),fun y hy => ?_⟩
  have eq : y ≠ x := fun h => hy.2 (h.symm ▸ hx)
  let L := δ/‖y-x‖
  let P := fun t : ℝ => x+t • (y-x)
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  have l : 2 < L := (lt_div_iff₀ pos).mpr (by
    have j := mem_ball.mp hy.1; rw [dist_eq_norm] at j; linarith)
  have distP (t : ℝ) (u : 0 ≤ t) : dist (P t) x = t*‖y-x‖ := by
    simp [P,dist_eq_norm,norm_smul,Real.norm_of_nonneg u]
  have safe : MapsTo P (Icc 1 L) Kᶜ := by
    intro t ht h
    have t0 := zero_lt_one.trans_le ht.1
    have w : P t ∈ closedBall x δ := by
      rw [mem_closedBall,distP _ t0.le]; exact (le_div_iff₀ pos).mp ht.2
    obtain ⟨c,hc,v,u⟩ := near _ w h
    have j := convex_closedBall c r v u (sub_nonneg.mpr (one_div_le_one_div_of_le
      zero_lt_one ht.1 |>.trans (by norm_num : (1:ℝ)/1 ≤ 1))) (by positivity : 0 ≤ 1/t)
      (by ring)
    have E : (1-1/t) • x + (1/t) • P t = y := by
      simp only [P,smul_add,smul_smul,one_div,inv_mul_cancel₀ t0.ne',sub_smul,one_smul]
      abel
    rw [E] at j
    exact hy.2 (by rw [e]; exact mem_iUnion₂.mpr ⟨c,hc,j⟩)
  have n : P L ∈ B := by
    refine ⟨mem_sphere.mpr (by rw [distP _ (by linarith)]; exact div_mul_cancel₀ _ pos.ne'),?_⟩
    have E : mid (P L) = P (L/2) := by unfold P mid; module
    change mid (P L) ∉ interior K
    rw [E]
    exact fun h => safe (show L/2 ∈ Icc 1 L by constructor <;> linarith) (interior_subset h)
  have D := isPreconnected_Icc.image (invCoord p ∘ P)
    (C.comp (show Continuous P by unfold P; fun_prop).continuousOn safe)
  have j : (1:ℝ) ≤ L := by linarith
  exact ⟨_,mem_image_of_mem _ n,D.subset_connectedComponentIn
    ⟨1,left_mem_Icc.mpr j,by simp [P]⟩ (M.comp safe).image_subset
    (mem_image_of_mem _ (right_mem_Icc.mpr j))⟩

set_option maxHeartbeats 800000 in
theorem p162_l12 (e : K = ⋃ c ∈ Z, closedBall c r) (hp : p ∈ K)
    (c : IsConnected K) (n : K.Nontrivial) :
    (pieces (finPt '' K)ᶜ).Finite ∧ (pieces (outside p K)).Finite := by
  have a : IsCompact K := by
    rw [e]; exact Z.isCompact_biUnion fun _ _ => isCompact_closedBall ..
  obtain ⟨o,z,_,_,_⟩ := p162_l05 a c hp n
  choose R d A s b m using fun x : K => radialEscape e hp x.property
  obtain ⟨T,t⟩ := a.elim_finite_subcover (fun x : K => ball x.val (R x))
    (fun _ => isOpen_ball) fun y h =>
      mem_iUnion.mpr ⟨⟨y,h⟩,mem_ball_self (d _)⟩
  let U := ⋃ x ∈ T, ball x.val (R x)
  have O : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨q,j,k⟩ := p162_l18 O hp t
  let B := away p U ∪ ⋃ x ∈ T, A x
  have C : IsCompact B := q.union (T.isCompact_biUnion fun x _ => b x)
  obtain ⟨F,f,u,h⟩ := p162_l12_compact o C
    (union_subset k (iUnion₂_subset fun x _ => s x))
  have l : outside p K = ⋃₀ F := by
    apply Subset.antisymm _ (sUnion_subset_iff.mpr ?_)
    · intro y hy
      by_cases w : y = 0
      · subst y; exact h (.inl j)
      by_cases v : p+y⁻¹ ∈ U
      · obtain ⟨x,hx,r⟩ := mem_iUnion₂.mp v
        obtain ⟨q,hq,D⟩ := m x _ ⟨r,(outsideBack w).mp hy⟩
        have J : q ∈ connectedComponentIn (outside p K) y := by simpa [invCoord] using D
        obtain ⟨L,hL,l⟩ := mem_sUnion.mp (h (.inr (mem_iUnion₂.mpr ⟨x,hx,hq⟩)))
        refine mem_sUnion.mpr ⟨L,hL,?_⟩
        obtain ⟨_,_,rfl⟩ := u hL
        rw [connectedComponentIn_eq l,← connectedComponentIn_eq J]
        exact mem_connectedComponentIn hy
      exact h (.inl ((offBack w).mpr v))
    rintro D hD
    obtain ⟨_,_,rfl⟩ := u hD
    exact connectedComponentIn_subset _ _
  have pc (D) (hD : D ∈ F) : IsPreconnected D := by
    obtain ⟨_,_,rfl⟩ := u hD
    exact isPreconnected_connectedComponentIn
  refine ⟨?_,finiteCovered f pc l⟩
  let G := fun D : Set ℂ => (invertAt p).symm '' (finPt '' D)
  apply finiteCovered (f.image G)
  · rintro _ ⟨D,hD,rfl⟩
    exact ((pc D hD).image _ OnePoint.continuous_coe.continuousOn).image _
      (invertAt p).symm.continuous.continuousOn
  have i : finPt '' outside p K = ((invertAt p) '' (finPt '' K))ᶜ :=
    planeLift (fun h => h ⟨_,mem_image_of_mem _ hp,invertAt_pole p⟩)
  have g : (finPt '' K)ᶜ = G (outside p K) := by
    unfold G
    rw [i,← image_compl_eq (invertAt p).bijective,Set.image_image]
    simp
  rw [g,l]
  ext y
  simp [G,mem_sUnion]
  <;> aesop
abbrev FiniteComplementOfDiscUnion := @p162_l12

private lemma translateChart {D : Set ℂ} {f : ℂ → ℂ} (a : Biholomorphism f D disc)
    (c : ℂ) : Biholomorphism (fun z => c+f z) D (ball c 1) := by
  obtain ⟨b,d,g,i,t⟩ := a
  have m (w) (hw : w ∈ ball c 1) : w-c ∈ disc := by
    simpa [disc,mem_ball,dist_eq_norm] using hw
  refine ⟨⟨fun z hz => ?_,fun _ h _ k e => b.injOn h k (add_left_cancel e),?_⟩,
    fun z hz => (d _ hz).const_add c,fun w => g (w-c),⟨fun z hz => ?_,fun w hw => ?_⟩,
    fun w hw => (t _ (m w hw)).comp w (differentiableAt_fun_id.sub_const _)⟩
  · simpa [mem_ball,dist_eq_norm] using (show ‖f z‖ < 1 from b.mapsTo hz)
  · intro y hy
    obtain ⟨x,hx,e⟩ := b.surjOn (m y hy)
    exact ⟨x,hx,by simp [e]⟩
  · simpa using i.1 hz
  · simp [i.2 (m _ hw)]

theorem p162_l14 (z : 0 ∈ V) (v : V ≠ univ) (t : (pieces V).Finite)
    (s : ∀ D ∈ pieces V, Simply D) :
    ∃ (C : Set ℂ) (f : ℂ → ℂ), C.Finite ∧ 0 ∈ C ∧ f 0 = 0 ∧
      C.Pairwise (fun a b => Disjoint (ball a 1) (ball b 1)) ∧
      Biholomorphism f V (⋃ c ∈ C, ball c 1) := by
  letI : Finite (pieces V) := t.to_subtype
  letI : Encodable (pieces V) := Encodable.ofCountable _
  let D (y) (h : y ∈ V) : pieces V := ⟨_,mem_image_of_mem _ h⟩
  let a := fun i : pieces V => (Encodable.encode i : ℝ)
  let c := fun i => (↑(3*(a i-a (D 0 z))) : ℂ)
  have b (i : pieces V) : i.val ⊆ V := by
    obtain ⟨_,_,eq⟩ := i.property; rw [← eq]; exact connectedComponentIn_subset _ _
  have dis (i j) (h : i ≠ j) : Disjoint (ball (c i) 1) (ball (c j) 1) := by
    have k : Encodable.encode i ≠ Encodable.encode j := fun e => h (Encodable.encode_injective e)
    have w : a i + 1 ≤ a j ∨ a j + 1 ≤ a i := by
      unfold a
      rcases lt_or_gt_of_ne k with m|m
      · left; exact_mod_cast Nat.succ_le_of_lt m
      right; exact_mod_cast Nat.succ_le_of_lt m
    have l : 3 ≤ dist (c i) (c j) := by
      unfold c
      rw [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
      rcases w with w|w
      · linarith [neg_le_abs (3*(a i-a (D 0 z))-3*(a j-a (D 0 z)))]
      linarith [le_abs_self (3*(a i-a (D 0 z))-3*(a j-a (D 0 z)))]
    exact Set.disjoint_left.mpr fun x hx hy => by
      linarith [dist_triangle_left (c i) (c j) x,mem_ball.mp hx,mem_ball.mp hy,
        dist_comm x (c i),dist_comm x (c j)]
  have chart (i : pieces V) : ∃ g, Biholomorphism g i.val (ball (c i) 1) ∧
      (0 ∈ i.val → g 0 = c i) := by
    have q := s _ i.property
    have n : i.val ≠ univ := fun e => v (univ_subset_iff.mp (e ▸ b i))
    by_cases h : 0 ∈ i.val
    · obtain ⟨g,⟨B,E,_⟩,_⟩ := theorem_6_3_1 q n h
      exact ⟨_,translateChart B (c i),fun _ => by simp [E]⟩
    obtain ⟨p,hp⟩ := q.1.2.nonempty
    obtain ⟨_,⟨B,_,_⟩,_⟩ := theorem_6_3_1 q n hp
    exact ⟨_,translateChart B (c i),fun m => (h m).elim⟩
  choose g B Z using chart
  let f := fun y => if h : y ∈ V then g (D y h) y else 0
  have j (i : pieces V) : EqOn f (g i) i.val := by
    intro y hy
    have e : i = D y (b i hy) := by
      apply Subtype.ext
      change i.val = connectedComponentIn V y
      obtain ⟨x,_,k⟩ := i.property
      rw [← k] at hy ⊢
      exact connectedComponentIn_eq hy
    simp [f,dif_pos (b i hy),← e]
  have m (y) (hy : y ∈ V) : f y ∈ ball (c (D y hy)) 1 := by
    rw [j _ (show y ∈ (D y hy).val from mem_connectedComponentIn hy)]
    exact (B _).1.mapsTo (mem_connectedComponentIn hy)
  have O : IsOpen V := isOpen_iff_mem_nhds.mpr fun y hy =>
    Filter.mem_of_superset ((s _ (D y hy).property).1.1.mem_nhds (mem_connectedComponentIn hy))
      (b (D y hy))
  have L : Holomorphic f V := fun y hy => ((B (D y hy)).2.1 y
    (mem_connectedComponentIn hy)).congr_of_eventuallyEq
      (((s _ (D y hy).property).1.1.eventually_mem (mem_connectedComponentIn hy)).mono
        fun _ h => j _ h)
  have I : InjOn f V := by
    intro x hx y hy h
    have e : D x hx = D y hy := Classical.byContradiction fun n =>
      Set.disjoint_left.mp (dis _ _ n) (m x hx) (h.symm ▸ m y hy)
    have u : y ∈ (D x hx).val := e.symm ▸ mem_connectedComponentIn hy
    have l : x ∈ (D x hx).val := mem_connectedComponentIn hx
    exact (B _).1.injOn l u ((j _ l).symm.trans (h.trans (j _ u)))
  have E : f '' V = ⋃ q ∈ range c, ball q 1 := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩; exact mem_iUnion₂.mpr ⟨_,mem_range_self _,m y hy⟩
    intro w hw
    obtain ⟨_,⟨i,rfl⟩,l⟩ := mem_iUnion₂.mp hw
    obtain ⟨y,hy,k⟩ := (B i).1.surjOn l
    exact ⟨y,b i hy,(j i hy).trans k⟩
  have e : c (D 0 z) = 0 := by simp [c]
  refine ⟨_,f,finite_range c,⟨_,e⟩,?_,?_,E ▸ (theorem_5_6_3 O L I).2.2⟩
  · exact (j (D 0 z) (mem_connectedComponentIn z)).trans
      ((Z _ (mem_connectedComponentIn z)).trans e)
  rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ h
  exact dis _ _ (fun v => h (congrArg c v))
abbrev DisjointDiscCoordinates := @p162_l14

theorem p162_l22_common {C A : Set ℂ} (a : IsCompact A)
    (h : A ⊆ ⋃ c ∈ C, ball c 1) :
    ∃ r ∈ Ioo (0:ℝ) 1, A ⊆ ⋃ c ∈ C, ball c r := by
  let W := fun t : Ioo (0:ℝ) 1 => ⋃ c ∈ C, ball c t.val
  letI : Nonempty (Ioo (0:ℝ) 1) := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  have m : Monotone W := fun _ _ j => iUnion₂_mono fun _ _ => ball_subset_ball j
  have k : A ⊆ ⋃ t, W t := by
    intro x hx
    obtain ⟨c,hc,v⟩ := mem_iUnion₂.mp (h hx)
    obtain ⟨r,l,u⟩ := exists_between (mem_ball.mp v)
    exact mem_iUnion.mpr ⟨⟨r,dist_nonneg.trans_lt l,u⟩,mem_iUnion₂.mpr ⟨c,hc,mem_ball.mpr l⟩⟩
  obtain ⟨r,b⟩ := a.elim_directed_cover W (fun _ => isOpen_biUnion fun _ _ => isOpen_ball)
    k m.directed_le
  exact ⟨r,r.property,b⟩
abbrev OneRadiusForAllCharts := @p162_l22_common

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
