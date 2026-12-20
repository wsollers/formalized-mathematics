import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.InvertedCircles
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex OnePoint Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology Real Classical
variable {p : ℂ} {K U S E V W : Set ℂ}

def outside (p : ℂ) (K : Set ℂ) := planePart ((invertAt p) '' (finPt '' K))ᶜ
def away (p : ℂ) (U : Set ℂ) := planePart ((invertAt p) '' (finPt '' U)ᶜ)

lemma offBack {z : ℂ} (nz : z ≠ 0) : z ∈ away p U ↔ p+z⁻¹ ∉ U := by
  change finPt z ∈ (invertAt p) '' (finPt '' U)ᶜ ↔ _
  rw [← backEq p z nz,(invertAt p).injective.mem_set_image]
  simp [finPt]

theorem p162_l05 (a : IsCompact K) (c : IsConnected K) (hp : p ∈ K)
    (n : K.Nontrivial) :
    IsOpen (outside p K) ∧ 0 ∈ outside p K ∧ outside p K ≠ univ ∧
    IsConnected (finPt '' outside p K)ᶜ ∧ ∀ D ∈ pieces (outside p K), Simply D := by
  let T := (invertAt p) '' (finPt '' K)
  have m : ∞ ∈ T := ⟨_,mem_image_of_mem _ hp,invertAt_pole _⟩
  have A : IsCompact T := (a.image OnePoint.continuous_coe).image (invertAt p).continuous
  have C : IsConnected T := (c.image _ OnePoint.continuous_coe.continuousOn).image _
    (invertAt p).continuous.continuousOn
  have N : T.Nontrivial := (n.image OnePoint.coe_injective).image (invertAt p).injective
  have L : finPt '' outside p K = Tᶜ := planeLift (show ∞ ∉ Tᶜ from fun h => h m)
  refine ⟨A.isClosed.isOpen_compl.preimage OnePoint.continuous_coe,?_,properPlane m N,
    by rw [L,compl_compl]; exact C,?_⟩
  · rintro ⟨x,hx,e⟩
    exact OnePoint.infty_notMem_image_coe ((invertAt p).injective
      (show invertAt p x = invertAt p ∞ from e) ▸ hx)
  rintro _ ⟨z,hz,rfl⟩
  exact exercise_6_3_11 A C m hz
abbrev InvertedComplement := @p162_l05

theorem p162_l18 (o : IsOpen U) (hp : p ∈ K) (s : K ⊆ U) :
    IsCompact (away p U) ∧ 0 ∈ away p U ∧ away p U ⊆ outside p K := by
  have h : IsCompact (finPt '' U)ᶜ := (OnePoint.isOpen_image_coe.mpr o).isClosed_compl.isCompact
  refine ⟨planeCompact (h.image (invertAt p).continuous) ?_,
    ⟨∞,OnePoint.infty_notMem_image_coe,rfl⟩,?_⟩
  · rintro ⟨x,hx,e⟩
    exact hx ((invertAt p).injective (e.trans (invertAt_pole p).symm) ▸ mem_image_of_mem _ (s hp))
  rintro _ ⟨x,hx,j⟩ ⟨y,hy,l⟩
  exact hx ((invertAt p).injective (l.trans j.symm) ▸ image_mono s hy)
abbrev CompactOutsideImage := @p162_l18

lemma outsideBack {z : ℂ} (nz : z ≠ 0) : z ∈ outside p K ↔ p+z⁻¹ ∉ K := by
  change finPt z ∉ (invertAt p) '' (finPt '' K) ↔ _
  rw [← backEq p z nz,(invertAt p).injective.mem_set_image]
  simp [finPt]

theorem exercise_6_3_12 (a : IsCompact K) (c : IsConnected K) (h : IsConnected Kᶜ)
    (n : K.Nontrivial) : Biholomorphic Kᶜ (closedBall (0:ℂ) 1)ᶜ := by
  obtain ⟨p,hp⟩ := c.nonempty
  obtain ⟨o,z,v,b,_⟩ := p162_l05 a c hp n
  let f := fun w : ℂ => (w-p)⁻¹
  have neq (w) (hw : w ∈ Kᶜ) : p ≠ w := fun e => hw (e ▸ hp)
  have D : Holomorphic f Kᶜ := fun w hw =>
    (differentiableAt_fun_id.sub_const _).inv (sub_ne_zero.mpr (neq w hw).symm)
  have E : f '' Kᶜ = outside p K \ {0} := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      have j : f w ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (neq w hw).symm)
      exact ⟨(outsideBack j).mpr (by simpa [f,add_sub_cancel] using hw),j⟩
    rintro ⟨hy,j⟩
    exact ⟨_,(outsideBack j).mp hy,by simp [f]⟩
  have k : IsPreconnected (outside p K) := by
    have L := h.isPreconnected.image _ (proposition_2_1_3 D)
    rw [E] at L
    apply L.subset_closure sdiff_subset
    intro w hw
    by_cases j : w = 0
    · subst w
      apply mem_closure_iff_nhds.mpr
      intro A hA
      obtain ⟨w,⟨hw,m⟩,e⟩ := (((eventually_mem_set.mpr (inter_mem hA (o.mem_nhds z))).filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)).and
        (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
      exact ⟨w,hw,m,e⟩
    exact subset_closure ⟨hw,j⟩
  obtain ⟨g,⟨G,r,_⟩,_⟩ := theorem_6_3_1 (proposition_4_3_7 ⟨o,⟨⟨_,z⟩,k⟩⟩ b) v z
  have m : MapsTo f Kᶜ (outside p K) := fun w hw => (E.subset ⟨w,hw,rfl⟩).1
  have j (w) (hw : w ∈ Kᶜ) : g (f w) ≠ 0 := fun l =>
    inv_ne_zero (sub_ne_zero.mpr (neq w hw).symm) (G.1.injOn (m hw) z (l.trans r.symm))
  let F := fun w => (g (f w))⁻¹
  have df : Holomorphic F Kᶜ := fun w hw => ((G.2.1 _ (m hw)).comp w (D w hw)).inv (j w hw)
  have i : InjOn F Kᶜ := fun _ hw _ ht e =>
    sub_left_inj.mp (inv_injective (G.1.injOn (m hw) (m ht) (inv_injective e)))
  have eq : F '' Kᶜ = (closedBall (0:ℂ) 1)ᶜ := by
    ext y
    simp only [mem_compl_iff,mem_closedBall_zero_iff,not_le]
    constructor
    · rintro ⟨w,hw,rfl⟩
      unfold F
      rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr (j w hw))]
      exact G.1.mapsTo (m hw)
    intro hy
    have q : y⁻¹ ∈ disc := by simpa [disc,norm_inv] using inv_lt_one_of_one_lt₀ hy
    obtain ⟨t,ht,gx⟩ := G.1.surjOn q
    have nt : t ≠ 0 := fun e => inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hy))
      (gx.symm.trans (e ▸ r))
    obtain ⟨w,hw,rfl⟩ := E.symm.subset (show t ∈ outside p K \ {0} from ⟨ht,nt⟩)
    exact ⟨w,hw,by simp [F,gx]⟩
  exact ⟨F,eq ▸ (theorem_5_6_3 a.isClosed.isOpen_compl df i).2.2⟩
abbrev ExteriorCoordinates := @exercise_6_3_12

theorem p162_l12_compact (o : IsOpen E) (a : IsCompact S) (s : S ⊆ E) :
    ∃ T : Set (Set ℂ), T.Finite ∧ T ⊆ pieces E ∧ S ⊆ ⋃₀ T := by
  obtain ⟨B,k⟩ := a.elim_finite_subcover (fun z : E => connectedComponentIn E z.val)
    (fun _ => o.connectedComponentIn) fun z hz =>
      mem_iUnion.mpr ⟨⟨z,s hz⟩,mem_connectedComponentIn (s hz)⟩
  refine ⟨_,B.finite_toSet.image (fun z : E => connectedComponentIn E z.val),?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩; exact mem_image_of_mem _ z.property
  rw [Set.sUnion_image]
  exact k
abbrev OnlyFinitelyManyChartsNeeded := @p162_l12_compact

lemma compactSlice (a : IsCompact S) (o : IsOpen E) (s : S ⊆ E) (j : V ∈ pieces E) :
    IsCompact (S ∩ V) := by
  obtain ⟨x,hx,rfl⟩ := j
  have e : S ∩ connectedComponentIn E x = S ∩ closure (connectedComponentIn E x) := by
    refine Subset.antisymm (inter_subset_inter_right _ subset_closure) (fun y h => ⟨h.1,?_⟩)
    obtain ⟨z,hz,j⟩ := mem_closure_iff_nhds.mp h.2 _
      (o.connectedComponentIn.mem_nhds (mem_connectedComponentIn (s h.1)))
    rw [connectedComponentIn_eq j,← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn (s h.1)
  rw [e]
  exact a.inter_right isClosed_closure

theorem p162_l22 (d : Simply V) (v : V ≠ univ) (a : IsCompact S) (s : S ⊆ V) :
    ∃ (g : ℂ → ℂ) (r : ℝ), Biholomorphism g disc V ∧ 0 < r ∧ closedBall 0 r ⊆ disc ∧
      S ⊆ g '' ball 0 r ∧ Disjoint S (g '' sphere 0 r) := by
  obtain ⟨p,hp⟩ := d.1.2.nonempty
  obtain ⟨f,⟨b,_,_⟩,_⟩ := theorem_6_3_1 d v hp
  obtain ⟨g,c,k⟩ := inverseBio b
  obtain ⟨r,⟨h,t⟩,j⟩ := exists_pos_lt_subset_ball one_pos
    (a.image_of_continuousOn ((proposition_2_1_3 b.2.1).mono s)).isClosed
    ((b.1.mapsTo.mono_left s).image_subset.trans unitDisc.subset)
  have m : closedBall (0:ℂ) r ⊆ disc := by rw [unitDisc]; exact closedBall_subset_ball t
  refine ⟨g,r,c,h,m,fun y hy => ⟨_,j (mem_image_of_mem _ hy),k.1 (s hy)⟩,?_⟩
  apply Set.disjoint_left.mpr
  rintro y hy ⟨x,hx,rfl⟩
  have q := mem_ball.mp (j (mem_image_of_mem _ hy))
  rw [k.2 (m (sphere_subset_closedBall hx)),mem_sphere.mp hx] at q
  exact lt_irrefl _ q
abbrev CompactChartCollar := @p162_l22

lemma combineCharts (p : ℂ) (T : Set (Set ℂ)) (t : T.Finite)
    (dis : ∀ V ∈ T, ∀ W ∈ T, V ≠ W → Disjoint V W)
    (h : ∀ V ∈ T, ∃ B ⊆ V, S ∩ V ⊆ B ∧ ∃ A : Chain U, Cycle A ∧ trace A ⊆ W ∧
      ∀ q ∉ trace A, Winding A q = hit B (finPt 0) - hit B (invertAt p (finPt q))) :
    ∃ B ⊆ ⋃₀ T, S ∩ ⋃₀ T ⊆ B ∧ ∃ A : Chain U, Cycle A ∧ trace A ⊆ W ∧
      ∀ q ∉ trace A, Winding A q = hit B (finPt 0) - hit B (invertAt p (finPt q)) := by
  induction T, t using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅,empty_subset _,by simp,[],⟨[],fun _ _ => rfl,by simp⟩,
      by simp [trace],by simp [Winding,definition_4_1_1,Along,p058_l90,hit]⟩
  | @insert V T n t ih =>
    obtain ⟨C,c,l,A,i,y,j⟩ := h V (mem_insert ..)
    obtain ⟨B,b,m,D,k,w,e⟩ := ih
      (fun _ r _ s => dis _ (.inr r) _ (.inr s)) (fun _ r => h _ (.inr r))
    have q : Disjoint C B := by
      apply Set.disjoint_left.mpr
      intro z hz r
      obtain ⟨Q,u,v⟩ := mem_sUnion.mp (b r)
      exact Set.disjoint_left.mp (dis V (.inl rfl) Q (.inr u) (fun e => n (e.symm ▸ u)))
        (c hz) v
    have H (x : RiemannSphere) : hit (C ∪ B) x = hit C x + hit B x := by
      have r : Disjoint (finPt '' C) (finPt '' B) := by
        rw [Set.disjoint_image_iff OnePoint.coe_injective]; exact q
      by_cases u : x ∈ finPt '' C
      · simp [hit,image_union,u,Set.disjoint_left.mp r u]
      simp [hit,image_union,u]
    rw [sUnion_insert,inter_union_distrib_left]
    unfold Chain definition_3_1_9 at A D
    refine ⟨_,union_subset_union c b,union_subset_union l m,A ++ D,appendCycle i k,
      by rw [traceAdd]; exact union_subset y w,fun z hz => ?_⟩
    rw [traceAdd] at hz
    rw [windAdd,j z (fun r => hz (.inl r)),e z (fun r => hz (.inr r)),H,H]
    ring

def surrounds (U K V : Set ℂ) :=
  ∃ A : Chain V, UnitCycle A ∧ trace A ⊆ U \ K ∧ NullIn A U ∧ K ⊆ Filled A

theorem p163_l16 (o : IsOpen U) (a : IsCompact K) (s : K ⊆ U) (c : IsConnected K)
    (n : K.Nontrivial) (w : U \ K ⊆ W) : surrounds U K W := by
  obtain ⟨p,hp⟩ := c.nonempty
  obtain ⟨O,_,v,_,D⟩ := p162_l05 a c hp n
  obtain ⟨m,z,k⟩ := p162_l18 o hp s
  obtain ⟨T,t,L,R⟩ := p162_l12_compact O m k
  have dis (V) (h : V ∈ T) (B) (j : B ∈ T) (u : V ≠ B) : Disjoint V B := by
    obtain ⟨x,_,rfl⟩ := L h
    obtain ⟨y,_,rfl⟩ := L j
    exact Set.disjoint_left.mpr fun _ i l => u
      ((connectedComponentIn_eq i).trans (connectedComponentIn_eq l).symm)
  have sub (V) (h : V ∈ T) : V ⊆ outside p K := by
    obtain ⟨x,_,rfl⟩ := L h
    exact connectedComponentIn_subset _ _
  have j : ⋃₀ T ⊆ outside p K := sUnion_subset_iff.mpr sub
  obtain ⟨B,b,e,A,i,y,H⟩ := combineCharts (U := W) (W := U \ K) (S := away p U) p T t dis
    (fun V h => by
      obtain ⟨g,r,G,d,dr,cover,noc⟩ := p162_l22 (D V (L h))
        (fun E => v (univ_subset_iff.mp (E ▸ sub V h))) (compactSlice m O k (L h)) inter_subset_right
      have inside (x) (hx : x ∈ sphere (0:ℂ) r) := G.1.mapsTo (dr (sphere_subset_closedBall hx))
      have miss (x) (hx : x ∈ sphere (0:ℂ) r) : g x ∉ away p U :=
        fun l => Set.disjoint_left.mp noc ⟨l,inside x hx⟩ (mem_image_of_mem _ hx)
      have N (x) (hx : x ∈ sphere (0:ℂ) r) : g x ≠ 0 := fun e => miss x hx (e.symm ▸ z)
      have Y : MapsTo (back p g) (sphere 0 r) (U \ K) := fun x hx =>
        ⟨Classical.byContradiction fun u => miss _ hx ((offBack (N x hx)).mpr u),
          (outsideBack (N x hx)).mp (sub _ h (inside x hx))⟩
      obtain ⟨A,q,l,r⟩ := p162_l24 d dr G N (Y.mono_right w)
      exact ⟨_,(G.1.mapsTo.mono_left (ball_subset_closedBall.trans dr)).image_subset,
        cover,A,q,l.subset.trans Y.image_subset,r⟩)
  have g : away p U ⊆ B := fun _ l => e ⟨l,R l⟩
  have r : hit B (finPt 0) = 1 := if_pos (mem_image_of_mem _ (g z))
  refine ⟨A,⟨i,fun q h => ?_⟩,y,fun q h => ?_,fun q h => ?_⟩
  · rw [H q h,r,hit]; split <;> simp
  · have l : invertAt p (finPt q) ∈ finPt '' B := by
      have E : invertAt p (finPt q) ∈ (invertAt p) '' (finPt '' U)ᶜ :=
        mem_image_of_mem _ (by simpa [finPt] using h)
      have a : ∞ ∉ (invertAt p) '' (finPt '' U)ᶜ := by
        rintro ⟨x,hx,e⟩
        exact hx ((invertAt p).injective (e.trans (invertAt_pole p).symm) ▸ mem_image_of_mem _ (s hp))
      exact image_mono g ((planeLift a).symm.subset E)
    rw [H q (fun u => h (y u).1),r,hit,if_pos l,sub_self]
  have t' : q ∉ trace A := fun l => (y l).2 h
  have l : invertAt p (finPt q) ∉ finPt '' B := by
    rintro ⟨z,hz,v⟩
    exact j (b hz) ⟨_,mem_image_of_mem _ h,v.symm⟩
  exact ⟨t',by rw [H q t',r,hit,if_neg l,sub_zero]⟩
abbrev ConnectedCollarCycle := @p163_l16

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
