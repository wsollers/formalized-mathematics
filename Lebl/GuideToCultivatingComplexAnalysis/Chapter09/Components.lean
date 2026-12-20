import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Algebras

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Bornology OnePoint Chapter01 Chapter04 Chapter06
open scoped Topology

def outside (K : Set ℂ) := (finPt '' K)ᶜ
def meets (K : Set ℂ) (S : Set RiemannSphere) :=
  ∀ x ∈ outside K, ∃ y ∈ S, y ∈ connectedComponentIn (outside K) x

variable {K U : Set ℂ} {p q : ℂ} {x : RiemannSphere}

@[simp] lemma finiteOutside : finPt p ∈ outside K ↔ p ∉ K := by simp [outside,finPt]
@[simp] lemma infinityOutside : ∞ ∈ outside K := OnePoint.infty_notMem_image_coe

lemma outsideOpen (k : IsCompact K) : IsOpen (outside K) :=
  (k.image OnePoint.continuous_coe).isClosed.isOpen_compl

lemma sphereComponentOpen {S : Set RiemannSphere} (o : IsOpen S) (x : RiemannSphere) :
    IsOpen (connectedComponentIn S x) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨e,z,rfl⟩ : ∃ (e : RiemannSphere ≃ₜ RiemannSphere) (z : ℂ), e (finPt z) = y := by
    cases y using OnePoint.rec with
    | infty => exact ⟨reciprocalHomeo,0,recipZero⟩
    | coe z => exact ⟨Homeomorph.refl _,z,rfl⟩
  let g := e ∘ finPt
  have c : Continuous g := e.continuous.comp OnePoint.continuous_coe
  have a : z ∈ g ⁻¹' S := connectedComponentIn_subset S x hy
  let B := connectedComponentIn (g ⁻¹' S) z
  have b : IsOpen B := (o.preimage c).connectedComponentIn
  have n : g z ∈ g '' B := mem_image_of_mem _ (mem_connectedComponentIn a)
  refine ⟨g '' B,?_,by rw [show g = e ∘ finPt from rfl,image_comp]
                       exact e.isOpenMap _ (OnePoint.isOpen_image_coe.mpr b),n⟩
  rw [connectedComponentIn_eq hy]
  exact (isPreconnected_connectedComponentIn.image g c.continuousOn).subset_connectedComponentIn n (image_subset_iff.mpr (connectedComponentIn_subset _ _))

lemma componentClosure (o : IsOpen U) : closure (connectedComponentIn U p) ∩ U ⊆
    connectedComponentIn U p := by
  rintro z ⟨h,j⟩
  obtain ⟨y,a,b⟩ := mem_closure_iff_nhds.mp h _
    (o.connectedComponentIn.mem_nhds (mem_connectedComponentIn j))
  rw [connectedComponentIn_eq b,← connectedComponentIn_eq a]
  exact mem_connectedComponentIn j

lemma sphereBounded (k : IsCompact K) (hp : p ∉ K) (b : IsBounded (connectedComponentIn Kᶜ p)) :
    connectedComponentIn (outside K) (finPt p) ⊆ finPt '' connectedComponentIn Kᶜ p := by
  let D := connectedComponentIn Kᶜ p
  have o := k.isClosed.isOpen_compl
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (OnePoint.isOpen_image_coe.mpr o.connectedComponentIn)
    ⟨finPt p,mem_connectedComponentIn (finiteOutside.mpr hp),
      mem_image_of_mem _ (mem_connectedComponentIn hp)⟩
  rintro y ⟨a,h⟩
  have c : IsClosed (finPt '' closure D) := (b.isCompact_closure.image OnePoint.continuous_coe).isClosed
  obtain ⟨z,hz,rfl⟩ := closure_minimal (image_mono subset_closure) c a
  exact mem_image_of_mem _ (componentClosure o
    ⟨hz,finiteOutside.mp (connectedComponentIn_subset _ _ h)⟩)

lemma infinityComponent (k : IsCompact K) (hp : p ∉ K) :
    ∞ ∈ connectedComponentIn (outside K) (finPt p) ↔ ¬ IsBounded (connectedComponentIn Kᶜ p) := by
  refine ⟨fun h b => OnePoint.infty_notMem_image_coe (sphereBounded k hp b h),fun n => ?_⟩
  let D := connectedComponentIn Kᶜ p
  have l : ∞ ∈ closure (finPt '' D) := by
    by_contra a
    have c := planeCompact (S := closure (finPt '' D)) isClosed_closure.isCompact a
    exact n (c.isBounded.subset fun _ h => subset_closure (mem_image_of_mem _ h))
  have u : IsPreconnected (insert ∞ (finPt '' D)) :=
    (isPreconnected_connectedComponentIn.image finPt OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert ..) (insert_subset l subset_closure)
  apply u.subset_connectedComponentIn (.inr (mem_image_of_mem _ (mem_connectedComponentIn hp)))
    _ (mem_insert ..)
  apply insert_subset infinityOutside
  rintro _ ⟨z,hz,rfl⟩
  exact finiteOutside.mpr (connectedComponentIn_subset _ _ hz)

theorem p211_l34 (k : IsCompact K) (hp : p ∉ K)
    (j : finPt q ∈ connectedComponentIn (outside K) (finPt p)) :
    q ∈ connectedComponentIn Kᶜ p ∧ JoinedIn Kᶜ p q := by
  have hq := finiteOutside.mp (connectedComponentIn_subset _ _ j)
  have e : q ∈ connectedComponentIn Kᶜ p := by
    by_cases b : IsBounded (connectedComponentIn Kᶜ p)
    · simpa [finPt] using sphereBounded k hp b j
    have t := (infinityComponent k hp).mpr b
    rw [connectedComponentIn_eq j] at t
    rw [(p095_l68 k).unique (show Exterior K (connectedComponentIn Kᶜ p) from ⟨⟨p,hp,rfl⟩,b⟩)
      ⟨⟨q,hq,rfl⟩,(infinityComponent k hq).mp t⟩]
    exact mem_connectedComponentIn hq
  have a := k.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (show p ∈ Kᶜ from hp))
  obtain ⟨γ,g⟩ := a.joinedIn p (mem_connectedComponentIn hp) q e
  exact ⟨e,γ,fun t => connectedComponentIn_subset _ _ (g t)⟩
abbrev AvoidInfinityOnPath := @p211_l34

def step (K : Set ℂ) (r : ℝ) (p q : ℂ) :=
  dist p q < r ∧ ball p (2*r) ⊆ Kᶜ ∧ ball q (2*r) ⊆ Kᶜ

theorem p211_l36 (k : IsCompact K) (j : JoinedIn Kᶜ p q) :
    ∃ r > 0, Relation.ReflTransGen (step K r) p q := by
  obtain ⟨γ,g⟩ := j
  let D := range γ
  have c : IsCompact D := isCompact_range γ.continuous
  have u : D ⊆ Kᶜ := by rintro _ ⟨t,rfl⟩; exact g t
  obtain ⟨δ,d,s⟩ := c.exists_thickening_subset_open k.isClosed.isOpen_compl u
  let r := δ/2
  let A := {z ∈ D | Relation.ReflTransGen (step K r) p z}
  have a : p ∈ A := ⟨⟨0,γ.source⟩,.refl⟩
  have h : 0 < r := half_pos d
  have B {z} (hz : z ∈ D) : ball z (2*r) ⊆ Kᶜ :=
    fun y hy => s (mem_thickening_iff.mpr ⟨z,hz,by
      simpa [r,mem_ball,mul_div_cancel₀] using hy⟩)
  have L : D ∩ thickening r A ⊆ A := by
    rintro z ⟨hz,hz'⟩
    obtain ⟨y,⟨hy,v⟩,b⟩ := mem_thickening_iff.mp hz'
    exact ⟨hz,v.tail ⟨by rwa [dist_comm],B hy,B hz⟩⟩
  have m := isPreconnected_range γ.continuous
  have t : D ⊆ thickening r A := by
    have sep : Disjoint (thickening (r/3) A) (thickening (r/3) (D \ A)) := by
      apply disjoint_left.mpr
      intro x i j
      obtain ⟨y,hy,e⟩ := mem_thickening_iff.mp i
      obtain ⟨b,⟨hb,n⟩,f⟩ := mem_thickening_iff.mp j
      exact n (L ⟨hb,mem_thickening_iff.mpr ⟨y,hy,by
        linarith [dist_triangle b x y,dist_comm b x]⟩⟩)
    have cover : D ⊆ thickening (r/3) A ∪ thickening (r/3) (D \ A) := by
      intro y hy
      by_cases b : y ∈ A
      · exact .inl (mem_thickening_iff.mpr ⟨y,b,by simpa using div_pos h (by norm_num : (0:ℝ)<3)⟩)
      exact .inr (mem_thickening_iff.mpr ⟨y,⟨hy,b⟩,by simpa using div_pos h (by norm_num : (0:ℝ)<3)⟩)
    have u' := m.subset_left_of_subset_union isOpen_thickening isOpen_thickening sep cover
      ⟨p,a.1,mem_thickening_iff.mpr ⟨p,a,by simpa using div_pos h (by norm_num : (0:ℝ)<3)⟩⟩
    intro z w
    obtain ⟨y,hy,e⟩ := mem_thickening_iff.mp (u' w)
    exact mem_thickening_iff.mpr ⟨y,hy,by linarith⟩
  have b : q ∈ D := ⟨1,γ.target⟩
  exact ⟨r,h,(L ⟨b,t b⟩).2⟩
abbrev FiniteUniformDiscChain := @p211_l36

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
