import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularPieces

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace VectorSheets.Frame
variable {n k m : ℕ} {X C : Set (Space n)} {p : Space n} (A : Frame X p k)
    {g : Space k → ℂ}

lemma cylinder : Chapter00.Domain (A.region A.U) := by
  have eq : A.region A.U = A.decode '' (A.U ×ˢ A.D) := by
    ext z
    constructor
    · exact fun j => ⟨A.encode z,j,A.left z⟩
    rintro ⟨y,j,rfl⟩
    rwa [region,mem_preimage,A.right]
  refine ⟨A.regionOpen A.domain.1,?_⟩
  rw [eq]
  exact (A.domain.2.prod (isConnected_ball A.data.fiberPositive)).image _
    A.dg.continuous.continuousOn

lemma compactBound : ∃ K, IsCompact K ∧ A.region A.U ⊆ K := by
  refine ⟨_,((isCompact_closedBall (0:Space k) A.s).prod
    (isCompact_closedBall (0:Space (n-k)) A.r)).image A.dg.continuous,?_⟩
  exact fun z j => ⟨A.encode z,⟨ball_subset_closedBall j.1,ball_subset_closedBall j.2⟩,A.left z⟩

/-- For a holomorphic test function, use the same product over a
component fiber as in the hypersurface case, replacing scalar heights
by the values of the test function. -/
def testProduct (f : Space n → ℂ) (b : Fin m → Space n) (z : Space n) :=
  ∏ i, (f z - f (b i))

def fiberProduct (C : Set (Space n)) (f : Space n → ℂ) (z : Space n) :=
  ∏ᶠ w ∈ A.fiber C (A.π z), (f z - f w)

lemma labelProduct (f : Space n → ℂ) {b : Fin m → Space n} (z : Space n)
    (inj : Function.Injective b) (eq : A.fiber C (A.π z) = range b) :
    A.fiberProduct C f z = testProduct f b z := by
  rw [fiberProduct,eq,finprod_mem_range inj,finprod_eq_prod_of_fintype]
  rfl

lemma regularRegion (baseData : A.RegularBase g) :
    DifferentiableOn ℂ (g ∘ A.π) (A.region A.U) ∧ ¬EqOn (g ∘ A.π) 0 (A.region A.U) := by
  refine ⟨baseData.hol.comp A.dp.differentiableOn (fun z j => j.1),?_⟩
  intro e
  apply baseData.nonzero
  intro x i
  have mem : A.decode (x,0) ∈ A.region A.U := by
    rw [region,mem_preimage,A.right]
    exact ⟨i,mem_ball_self A.data.fiberPositive⟩
  simpa [π] using e mem

lemma selectLabels (sheets : A.ComponentData g C m) {z}
    (j : z ∈ regularSet (A.region A.U) (g ∘ A.π)) :
    ∃ b : Fin m → Space n, Function.Injective b ∧ A.fiber C (A.π z) = range b ∧
      ∀ i, b i ∈ C ∧ b i ∈ A.region A.U := by
  obtain ⟨V,_,i,_,β,_,ord⟩ := sheets.labels (A.π z) ⟨j.1.1,j.2⟩
  obtain ⟨inj,eq⟩ := ord _ i
  refine ⟨_,inj,eq,fun l => ?_⟩
  have t : β l (A.π z) ∈ A.fiber C (A.π z) := eq.symm.subset (mem_range_self l)
  exact ⟨t.1,(sheets.inside t.1).2.1.1,(sheets.inside t.1).2.2⟩

/-- In one local ordering the product has holomorphic factors. The
unordered product ensures compatibility on overlaps. -/
lemma holProduct (sheets : A.ComponentData g C m) {f : Space n → ℂ} (df : Differentiable ℂ f) :
    DifferentiableOn ℂ (A.fiberProduct C f) (regularSet (A.region A.U) (g ∘ A.π)) := by
  intro z j
  obtain ⟨V,v,i,_,β,diff,ord⟩ := sheets.labels (A.π z) ⟨j.1.1,j.2⟩
  have u := v.1.preimage A.dp.continuous
  have test : DifferentiableOn ℂ (fun y => testProduct f (fun l => β l (A.π y)) y)
      (A.π ⁻¹' V) := by
    refine diffProd (fun l y => f y - f (β l (A.π y))) (fun l => ?_) _
    exact df.differentiableOn.sub (df.comp_differentiableOn
      ((diff l).comp A.dp.differentiableOn (fun _ t => t)))
  apply DifferentiableAt.differentiableWithinAt
  apply (test.differentiableAt (u.mem_nhds i)).congr_of_eventuallyEq
  filter_upwards [u.eventually_mem i] with y hy
  exact A.labelProduct f y (ord _ hy).1 (ord _ hy).2

lemma testContinuous {f : Space n → ℂ} (df : Differentiable ℂ f) :
    Continuous (fun x : Space n × (Fin m → Space n) => testProduct f x.2 x.1) := by
  unfold testProduct
  have cf := df.continuous
  fun_prop

/-- Both the argument and every sheet lie in the same bounded cylinder.
Compactness bounds the product uniformly, so Theorem 1.6.1 applies. -/
lemma extend (baseData : A.RegularBase g) (sheets : A.ComponentData g C m)
    {f : Space n → ℂ} (df : Differentiable ℂ f) :
    ∃ F, DifferentiableOn ℂ F (A.region A.U) ∧
      EqOn F (A.fiberProduct C f) (regularSet (A.region A.U) (g ∘ A.π)) := by
  obtain ⟨diff,ne⟩ := A.regularRegion baseData
  have hol := of_joint A.cylinder.1 diff
  obtain ⟨K,c,inside⟩ := A.compactBound
  have compact : IsCompact {b : Fin m → Space n | ∀ i, b i ∈ K} :=
    isCompact_pi_infinite fun _ => c
  obtain ⟨M,bound⟩ := (c.prod compact).exists_bound_of_continuousOn
    (testContinuous df).continuousOn
  have bounded : p040_l43 (A.region A.U) (regularSet (A.region A.U) (g ∘ A.π))
      (A.fiberProduct C f) := by
    intro x _
    refine ⟨M,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z j
    obtain ⟨b,inj,eq,inC⟩ := A.selectLabels sheets j
    rw [A.labelProduct f z inj eq]
    exact bound (z,b) ⟨inside j.1,fun i => inside (inC i).2⟩
  obtain ⟨F,dF,agree,_⟩ := theorem_1_6_1 A.cylinder hol ne
    (of_joint (p041_l37 A.cylinder hol ne).1 (A.holProduct sheets df)) bounded
  exact ⟨F,joint A.cylinder.1 dF,agree⟩

lemma vanishes (sheets : A.ComponentData g C m) {f F : Space n → ℂ}
    (dF : DifferentiableOn ℂ F (A.region A.U))
    (e : EqOn F (A.fiberProduct C f) (regularSet (A.region A.U) (g ∘ A.π))) :
    EqOn F 0 (A.piece C) := by
  intro z j
  by_contra ne
  have a := dF.continuousOn.continuousAt (A.cylinder.1.mem_nhds j.1)
  obtain ⟨w,off,mem⟩ := mem_closure_iff_nhds.mp j.2 _ (a.eventually_ne (show F z ≠ 0 from ne))
  have l := (sheets.inside mem).2
  have good : w ∈ regularSet (A.region A.U) (g ∘ A.π) := ⟨⟨l.1.1,l.2⟩,l.1.2⟩
  obtain ⟨b,inj,eq,_⟩ := A.selectLabels sheets good
  obtain ⟨i,hit⟩ := eq.subset (show w ∈ A.fiber C (A.π w) from ⟨mem,rfl⟩)
  apply off
  rw [e good,A.labelProduct f w inj eq,testProduct]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hit,sub_self])

/-- Pick a coordinate separating the given point from each listed point.
The product of the coordinate differences vanishes on the entire list
and is nonzero at the given point. -/
lemma separate {b : Fin m → Space n} {z : Space n} (ne : ∀ i, z ≠ b i) :
    ∃ f : Space n → ℂ, Differentiable ℂ f ∧ testProduct f b z ≠ 0 := by
  have pick (i) : ∃ j, z j ≠ b i j := by
    by_contra! same
    exact ne i (funext same)
  choose j off using pick
  let f (x : Space n) := ∏ i, (x (j i) - b i (j i))
  have nz : f z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (off i)
  have zero (i) : f (b i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  refine ⟨f,by unfold f;fun_prop,Finset.prod_ne_zero_iff.mpr ?_⟩
  intro i _
  rwa [zero,sub_zero]

/-- Approach an exceptional fiber through regular fibers. Pass to a
subsequence on which all sheet values converge at once. Their limits
lie in the closure of the component, so one polynomial separates an
outside point from all of them, even when some limits coincide. -/
lemma detects (baseData : A.RegularBase g) (sheets : A.ComponentData g C m)
    {z} (j : z ∈ A.region A.U) (off : z ∉ closure C) :
    ∃ f : Space n → ℂ, Differentiable ℂ f ∧
      ∀ F, DifferentiableOn ℂ F (A.region A.U) →
        EqOn F (A.fiberProduct C f) (regularSet (A.region A.U) (g ∘ A.π)) → F z ≠ 0 := by
  obtain ⟨diff,ne⟩ := A.regularRegion baseData
  obtain ⟨s,inBase,lim⟩ := mem_closure_iff_seq_limit.mp
    ((p178_l08 A.cylinder diff ne).2 j)
  choose b inj eq members using fun i => A.selectLabels sheets (inBase i)
  obtain ⟨K,c,inside⟩ := A.compactBound
  have compact : IsCompact {u : Fin m → Space n | ∀ i, u i ∈ K} :=
    isCompact_pi_infinite fun _ => c
  obtain ⟨a,_,φ,strict,converges⟩ := compact.tendsto_subseq (x := b)
    fun i l => inside (members i l).2
  have differs (i) : z ≠ a i := by
    intro same
    apply off
    rw [same]
    exact mem_closure_of_tendsto (tendsto_pi_nhds.mp converges i)
      (Eventually.of_forall fun l => (members (φ l) i).1)
  obtain ⟨f,df,value⟩ := separate differs
  refine ⟨f,df,?_⟩
  intro F dF agrees
  have along := lim.comp strict.tendsto_atTop
  have functionLimit := (dF.continuousOn.continuousAt (A.cylinder.1.mem_nhds j)).tendsto.comp along
  have productLimit := ((testContinuous df).tendsto (z,a)).comp (along.prodMk_nhds converges)
  have e : F z = testProduct f a z := by
    apply tendsto_nhds_unique functionLimit
    apply productLimit.congr
    exact fun l =>
      ((agrees (inBase (φ l))).trans (A.labelProduct f _ (inj (φ l)) (eq (φ l)))).symm
  exact e.symm ▸ value

/-- Use the whole family of extended equations, as allowed by
Definition 6.5.1. No fixed test function has to separate all fibers. -/
lemma analyticPiece (baseData : A.RegularBase g) (sheets : A.ComponentData g C m) :
    Subvariety (A.region A.U) (A.piece C) := by
  let I := {f : Space n → ℂ // Differentiable ℂ f}
  choose F diff agree using fun f : I => A.extend baseData sheets f.property
  refine eqns A.cylinder.1 inter_subset_left F diff ?_
  intro z j
  refine ⟨fun i f => A.vanishes sheets (diff f) (agree f) i,fun zero => ⟨j,?_⟩⟩
  by_contra off
  obtain ⟨f,df,detect⟩ := A.detects baseData sheets j off
  exact detect _ (diff ⟨f,df⟩) (agree ⟨f,df⟩) (zero ⟨f,df⟩)

end VectorSheets.Frame

/-- The higher-codimension assertion preceding Corollary 6.6.3. -/
theorem p189_l31 {n k : ℕ} {X : Set (Space n)} {p : Space n} (pureGerm : PureGerm p X k) :
    ∃ V Z, p ∈ V ∧ Subvariety V Z ∧ p186_l44 Z k ∧ Z =ᶠ[𝓝 p] X ∧
      ∃ m : ℕ, ∃ pieces : Fin m → Set (Space n), Z = ⋃ i, pieces i ∧
        ∀ i, Subvariety V (pieces i) ∧ p186_l44 (pieces i) k ∧
          IsConnected (Reg (pieces i)) := by
  by_cases member : p ∈ X
  case neg =>
    obtain ⟨V,Y,j,analytic,same,_⟩ := pureGerm
    have outside : p ∉ closure Y :=
      fun a => member (Eq.mp same.self_of_nhds (p183_l15 analytic ⟨j,a⟩))
    refine ⟨univ,∅,trivial,(example_6_5_2 _).2.2,?_,?_,0,fun _ => ∅,by simp,fun i => Fin.elim0 i⟩
    · rintro z ⟨_,chart⟩
      exact chart.1.elim
    refine EventuallyEq.trans ?_ same
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with z hz
    exact propext ⟨False.elim,fun m => (hz (subset_closure m)).elim⟩
  obtain ⟨A,g,good,finite,cover,parts⟩ := p189_l31_sheets pureGerm member
  have center : p ∈ A.region A.U := by
    rw [VectorSheets.Frame.region,mem_preimage,VectorSheets.Frame.encode,sub_self,map_zero]
    exact ⟨mem_ball_self A.data.basePositive,mem_ball_self A.data.fiberPositive⟩
  have same (z) (hz : z ∈ A.region A.U) : A.over A.U =ᶠ[𝓝 z] X := by
    filter_upwards [A.cylinder.1.eventually_mem hz] with w j
    exact propext (and_iff_left j)
  have pure : p186_l44 (A.over A.U) k := by
    rintro z ⟨l,chart⟩
    have e := same z chart.1.2
    exact graph_germ e.symm ((A.equations chart.1.2).2 ⟨l,graph_germ e chart⟩)
  letI := finite.fintype
  let m := Fintype.card (A.pieces g)
  let idx : Fin m ≃ A.pieces g := (Fintype.equivFin (A.pieces g)).symm
  refine ⟨A.region A.U,A.over A.U,center,A.variety,pure,same p center,
    m,fun i => A.piece (idx i),?_,?_⟩
  · rw [cover]
    ext z
    constructor
    · intro j
      obtain ⟨C,i,l⟩ := mem_iUnion₂.mp j
      obtain ⟨t,eq⟩ := idx.surjective ⟨C,i⟩
      exact mem_iUnion.mpr ⟨t,by simpa [eq] using l⟩
    intro j
    obtain ⟨t,l⟩ := mem_iUnion.mp j
    exact mem_iUnion₂.mpr ⟨_,(idx t).property,l⟩
  intro i
  obtain ⟨⟨r,sheets⟩,dimension,conn⟩ := parts _ (idx i).property
  exact ⟨A.analyticPiece good sheets,dimension,conn⟩

abbrev ConnectedRegularPieces := @p189_l31

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
