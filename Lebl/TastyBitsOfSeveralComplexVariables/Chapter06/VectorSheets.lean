import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SimultaneousPreparation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 SimultaneousPreparation
open scoped Topology

namespace VectorSheets

variable {k n : ℕ} {X : Set (Space n)} {p : Space n}

/-- A simultaneous finite projection, with graph dimension and density
taken from the original pure germ. -/
structure Frame (X : Set (Space n)) (p : Space n) (k : ℕ) where
  L : (Space k × Space (n-k)) ≃L[ℂ] Space n
  s : ℝ
  r : ℝ
  d : Fin (n-k) → ℕ
  P : Fin (n-k) → Space k → Polynomial ℂ
  data : CylinderData X p L s r d P
  localData : ∀ y ∈ ball (0:Space k) s ×ˢ ball (0:Space (n-k)) r,
    EquationsAt (p + L y) X ∧ (p + L y ∈ Reg X → GraphAt X (p + L y) k)
  dense : ∀ D : Set (Space k), ball (0:Space k) s ⊆ closure D →
    ∀ q ∈ X, L.symm (q-p) ∈ ball 0 s ×ˢ ball 0 r →
      q ∈ closure {z | GraphAt X z k ∧ L.symm (z-p) ∈ (ball 0 s ∩ D) ×ˢ ball 0 r}

lemma prepare (h : PureGerm p X k) (m : p ∈ X) : Nonempty (Frame X p k) := by
  obtain ⟨L,s,r,d,P,data,near,dense⟩ := p189_l31_preparation h m univ_mem
  exact ⟨⟨L,s,r,d,P,data,fun y j => (near y j).2,dense⟩⟩

namespace Frame
variable (A : Frame X p k)
abbrev U := ball (0:Space k) A.s
abbrev D := ball (0:Space (n-k)) A.r
abbrev axis := ball (0:ℂ) A.r
def decode (z : Space k × Space (n-k)) := p + A.L z
def encode (z : Space n) := A.L.symm (z-p)
def region (V : Set (Space k)) := A.encode ⁻¹' (V ×ˢ A.D)
def π (z : Space n) := (A.encode z).1

@[simp] lemma left (z) : A.decode (A.encode z) = z := by simp [decode,encode,add_comm p]
@[simp] lemma right (z) : A.encode (A.decode z) = z := by simp [decode,encode]
lemma df : Differentiable ℂ A.encode := by unfold encode;fun_prop
lemma dg : Differentiable ℂ A.decode := by unfold decode;fun_prop
lemma dp : Differentiable ℂ A.π := A.df.fst
lemma regionOpen {V : Set (Space k)} (v : IsOpen V) : IsOpen (A.region V) :=
  (v.prod isOpen_ball).preimage A.df.continuous
lemma domain : Chapter00.Domain A.U := ⟨isOpen_ball,isConnected_ball A.data.basePositive⟩

lemma equations {z} (j : z ∈ A.region A.U) : EquationsAt z X ∧
    (z ∈ Reg X → GraphAt X z k) := by
  have e := A.localData (A.encode z) j
  change EquationsAt (A.decode (A.encode z)) X ∧
    (A.decode (A.encode z) ∈ Reg X → GraphAt X (A.decode (A.encode z)) k) at e
  rwa [A.left] at e

lemma constraint (z) (j : z ∈ A.region A.U) (m : z ∈ X) (i) :
    (A.P i (A.π z)).eval ((A.encode z).2 i) = 0 :=
  A.data.equations _ j.1 _ j.2 (show A.decode (A.encode z) ∈ X by rwa [A.left]) i

def sample (i : Fin (n-k)) (y : Space k × ℂ) := (A.P i y.1).eval y.2

lemma discriminant (i) : ∃ m Δ, p178_l09 A.U A.axis (A.sample i) m Δ := by
  have h := (A.data.prepared i).2
  have face : ∀ x ∈ A.U, ∀ t ∈ frontier A.axis,
      (x,t) ∉ closure (fiberZeros A.U A.axis (A.sample i)) := by
    intro x hx t ht
    have off : A.sample i (x,t) ≠ 0 := by
      intro zero
      have inside := A.data.rootsInside x hx i t
        ((Polynomial.mem_roots (h.2.2.1 _ hx).1.ne_zero).mpr zero)
      exact (mem_ball.mp inside).ne (mem_sphere.mp (frontier_ball_subset_sphere ht))
    have cont : ContinuousAt (A.sample i) (x,t) := (weier_diff h univ).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩)
    exact fun mem => (mem_closure_iff_frequently.mp mem)
      ((cont.eventually_ne off).mono fun _ ne b => ne b.2)
  obtain ⟨m,_,disc⟩ := theorem_6_3_3_corrected A.domain
    ⟨isOpen_ball,isConnected_ball A.data.fiberPositive⟩ isBounded_ball (weier_diff h A.axis) face
  exact ⟨m,_,disc⟩

def Counts (B : Set (Space k)) (r : Fin (n-k) → ℕ) :=
  ∀ i, ∀ x ∈ B, (p176_l46 A.axis (fun t => A.sample i (x,t))).Finite ∧
    (p176_l46 A.axis (fun t => A.sample i (x,t))).ncard = r i

lemma diffProd {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (f : ι → E → ℂ) (d : ∀ i, DifferentiableOn ℂ (f i) V) (s : Finset ι) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ s, f i x) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih =>
    simp only [Finset.prod_insert n]
    exact (d i).mul ih

/-- One product of discriminants works for all the vertical coordinates.
Each new factor is nonzero on a dense subset of the base. -/
lemma common : ∃ (g : Space k → ℂ), ∃ r, DifferentiableOn ℂ g A.U ∧ ¬ EqOn g 0 A.U ∧
    A.Counts (regularSet A.U g) r := by
  classical
  choose r Δ d using A.discriminant
  let g := fun x => ∏ i, Δ i x
  have existsGood (s : Finset (Fin (n-k))) : ∃ x ∈ A.U, ∀ i ∈ s, Δ i x ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := A.domain.2.nonempty
      exact ⟨x,hx,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx,h⟩ := ih
      have near (j) (m : j ∈ s) : ∀ᶠ y in 𝓝 x, Δ j y ≠ 0 :=
        ((d j).1.continuousOn.continuousAt (A.domain.1.mem_nhds hx)).eventually_ne (h j m)
      obtain ⟨y,j,b⟩ := mem_closure_iff_nhds.mp ((p178_l08 A.domain (d i).1 (d i).2.1).2 hx)
        _ ((eventually_all_finset s).mpr near)
      exact ⟨y,b.1,fun t l => by
        rcases Finset.mem_insert.mp l with rfl|m
        · exact b.2
        exact j t m⟩
  obtain ⟨x,hx,e⟩ := existsGood Finset.univ
  refine ⟨g,r,diffProd Δ (fun i => (d i).1) _,
    fun eq => Finset.prod_ne_zero_iff.mpr e (eq hx),?_⟩
  intro i y j
  have ne : g y ≠ 0 := j.2
  exact ⟨((d i).2.2 _ j.1).1,((d i).2.2 _ j.1).2.1
    ((Finset.prod_ne_zero_iff.mp ne) i (Finset.mem_univ i))⟩

variable {r : Fin (n-k) → ℕ} {B : Set (Space k)} {x : Space k}

def over (B : Set (Space k)) := X ∩ A.region B

lemma variety : Subvariety (A.region A.U) (A.over A.U) := by
  have op := A.regionOpen A.domain.1
  refine ⟨op,inter_subset_right,?_⟩
  intro z j
  exact LocalElimination.changeSet (A.equations j).1
    ((op.eventually_mem j).mono fun _ i => (and_iff_left i).symm)

lemma coordinates {q} (j : q ∈ A.region A.U) (m : q ∈ X) :
    ∀ i, A.π q ∈ A.U ∧ (A.P i (A.π q)).eval ((A.encode q).2 i) = 0 :=
  fun i => ⟨j.1,A.constraint q j m i⟩

/-- A local branch of the coordinate equations that meets the variety
lies in it throughout its base domain. Near the meeting point the
projection of a regular patch contains an open set. Continue from there
by the identity principle. -/
lemma whole {V : Set (Space k)} (v : Chapter00.Domain V)
    {β : Space k → Space n} (d : DifferentiableOn ℂ β V)
    (into : MapsTo β V (A.region A.U)) {q} (h : q ∈ X)
    (b : A.π q ∈ V) (unique : ∀ᶠ z in 𝓝 q, z ∈ X → β (A.π z) = z) :
    MapsTo β V X := by
  have inRegion : q ∈ A.region A.U := (unique.self_of_nhds h) ▸ into b
  have op := A.regionOpen A.domain.1
  let S := {y ∈ V | β y ∈ X}
  have near : ∀ᶠ z in 𝓝 q, z ∈ X → A.π z ∈ S := by
    filter_upwards [unique,A.dp.continuous.continuousAt.eventually
      (v.1.eventually_mem b)] with z u j
    exact fun m => ⟨j,by rwa [u m]⟩
  obtain ⟨z,⟨a,c,i,l⟩,reg⟩ := mem_closure_iff_nhds.mp
    (regular_accumulates (A.equations inRegion).1 h) _
    ((op.eventually_mem inRegion).and ((A.dp.continuous.continuousAt.eventually
      (v.1.eventually_mem b)).and (near.eventually_nhds.and
        (op.eventually_mem inRegion).eventually_nhds)))
  have chart := (A.equations a).2 reg
  have lim : Tendsto A.decode (𝓝 (A.encode z)) (𝓝 z) := by
    simpa using A.dg.continuous.tendsto (A.encode z)
  have good : ∀ᶠ y in 𝓝 (A.encode z), A.decode y ∈ X → y.1 ∈ S ∧
      ∀ j, y.1 ∈ A.U ∧ (A.P j y.1).eval (y.2 j) = 0 := by
    filter_upwards [lim.eventually (i.and l)] with y t
    intro m
    simpa [π] using And.intro (t.1 m) (A.coordinates t.2 m)
  obtain ⟨W,sub,w,ne⟩ := chartImage (p := p) (V := fun _ => A.U) chart A.L
    (fun i => (A.data.prepared i).2) good
  exact (exercise_6_5_5 v d into A.variety w ne (fun _ j => (sub j).1) (fun _ j =>
    ⟨(sub j).2,into (sub j).1⟩)).mono_right inter_subset_left

lemma chart {V : Set (Space k)} (v : IsOpen V)
    {α : Space k → Space (n-k)} (d : DifferentiableOn ℂ α V)
    (inside : ∀ y ∈ V, A.decode (y,α y) ∈ X)
    (q : Space n) (m : q ∈ X) (b : A.π q ∈ V)
    (unique : ∀ᶠ z in 𝓝 q, z ∈ X → A.decode (A.π z,α (A.π z)) = z) :
    GraphAt X q k := by
  let F (z) := (A.π z - A.π q,(A.encode z).2 - α (A.π z))
  let G (z : Space k × Space (n-k)) := A.decode (z.1 + A.π q,z.2 + α (z.1 + A.π q))
  have le : k ≤ n := by
    have eq := A.L.toLinearEquiv.finrank_eq
    simp [Space,p013_l04,Module.finrank_prod] at eq
    omega
  have height (z) (e : A.decode (A.π z,α (A.π z)) = z) :
      (A.encode z).2 = α (A.π z) := by
    have j := congrArg A.encode e
    rw [A.right] at j
    exact congrArg Prod.snd j.symm
  refine exercise_6_5_8.mpr ⟨F,G,le,by simp [F,height q (unique.self_of_nhds m),Prod.mk_zero_zero],?_,?_⟩
  · filter_upwards [unique,A.dp.continuous.continuousAt.eventually
      (v.eventually_mem b)] with z i j
    have diff := (d.differentiableAt (v.mem_nhds j)).comp z (A.dp z)
    refine ⟨((A.dp z).sub_const _).prodMk ((A.df z).snd.sub diff),?_,?_⟩
    · simp [G,F,π]
    change z ∈ X ↔ (A.encode z).2 - α (A.π z) = 0
    rw [sub_eq_zero]
    refine ⟨fun t => height z (i t),fun eq => ?_⟩
    have t := inside _ j
    rw [← eq] at t
    exact A.left z ▸ t
  have near : ∀ᶠ z : Space k × Space (n-k) in 𝓝 0, z.1 + A.π q ∈ V :=
    (show Continuous (fun z : Space k × Space (n-k) => z.1 + A.π q) by fun_prop).continuousAt.eventually
      (v.eventually_mem (by simpa using b))
  filter_upwards [near] with z i
  have u : DifferentiableAt ℂ (fun z : Space k × Space (n-k) => z.1 + A.π q) z :=
    differentiableAt_fst.add_const _
  exact ⟨(A.dg _).comp _ (u.prodMk
    (differentiableAt_snd.add ((d.differentiableAt (v.mem_nhds i)).comp (f := fun z : Space k × Space (n-k) => z.1 + A.π q) z u))),by simp [F,G,π]⟩

def fiber (C : Set (Space n)) (x : Space k) := {z ∈ C | A.π z = x}

def Ordered (C : Set (Space n)) (V : Set (Space k)) (r : ℕ) :=
  ∃ g : Fin r → Space k → Space n, (∀ i, DifferentiableOn ℂ (g i) V) ∧
    ∀ x ∈ V, Function.Injective (fun i => g i x) ∧ A.fiber C x = range (fun i => g i x)

lemma card {C : Set (Space n)} {V : Set (Space k)} {m : ℕ}
    (h : A.Ordered C V m) (i : x ∈ V) : (A.fiber C x).ncard = m := by
  obtain ⟨g,_,e⟩ := h
  rw [(e x i).2,Set.ncard_range_of_injective (e x i).1,Nat.card_fin]

/-- Split each coordinate polynomial over a common ball in the regular base.
Of the possible tuples of roots, retain precisely those whose value at
the center belongs to the given component. -/
lemma localOrder (op : IsOpen B) (inc : B ⊆ A.U) (count : A.Counts B r)
    (q : Space n) (hx : x ∈ B) :
    let C := connectedComponentIn (A.over B) q
    ∃ V, Chapter00.Domain V ∧ x ∈ V ∧ V ⊆ B ∧
      A.Ordered C V (A.fiber C x).ncard ∧
      ∀ z ∈ C, A.π z ∈ V → GraphAt X z k := by
  classical
  intro C
  choose W T α m f v j sub disjoint roots data using fun i =>
    exercise_6_3_2 (F := A.sample i) op (show IsOpen A.axis from isOpen_ball)
      ((weier_diff (A.data.prepared i).2 _).mono (Set.prod_mono inc Subset.rfl)) hx (count i)
  obtain ⟨s,sp,small⟩ := Metric.mem_nhds_iff.mp
    ((op.eventually_mem hx).and (eventually_all.mpr fun i => (v i).1.eventually_mem (j i)))
  let V := ball x s
  have domain : Chapter00.Domain V := ⟨isOpen_ball,isConnected_ball sp⟩
  have center : x ∈ V := mem_ball_self sp
  have vb : V ⊆ B := fun y h => (small h).1
  let J := ∀ i, Fin (r i)
  let h (l : J) (y : Space k) : Space (n-k) := fun i => α i (l i) y
  let g (l : J) (y : Space k) := A.decode (y,h l y)
  have dh (l) : DifferentiableOn ℂ (h l) V := differentiableOn_pi.mpr fun i =>
    (data i (l i)).2.2.2.1.mono fun _ b => (small b).2 i
  have dg (l) : DifferentiableOn ℂ (g l) V :=
    A.dg.comp_differentiableOn (differentiableOn_id.prodMk (dh l))
  have pos (l) (y) (b : y ∈ V) (i) : h l y i ∈ T i (l i) :=
    (data i (l i)).2.2.1 ((small b).2 i)
  have unique (l t) (y) (b : y ∈ V) (eq : g l y = g t y) : l = t := by
    have same : h l y = h t y := by simpa [g] using congrArg A.encode eq
    funext i
    by_contra ne
    exact disjoint_left.mp (disjoint i ne) (pos l y b i) (same.symm ▸ pos t y b i)
  have into (l) : MapsTo (g l) V (A.region B) := by
    intro y b
    rw [region,mem_preimage,show g l y = A.decode (y,h l y) from rfl,A.right]
    refine ⟨vb b,?_⟩
    rw [D,Metric.mem_ball,dist_pi_lt_iff A.data.fiberPositive]
    exact fun i => (data i (l i)).2.1 (pos l y b i)
  have single (l) (y) (b : y ∈ V) :
      ∀ᶠ z in 𝓝 (g l y), z ∈ X → g l (A.π z) = z := by
    have proj : A.π (g l y) = y := by simp [π,g]
    have near (i) : ∀ᶠ z in 𝓝 (g l y), (A.encode z).2 i ∈ T i (l i) :=
      ((continuous_apply i).comp A.df.continuous.snd).continuousAt.eventually
        ((data i (l i)).1.eventually_mem (by simpa [g] using pos l y b i))
    filter_upwards [(A.regionOpen op).eventually_mem (into l b),eventually_all.mpr near,
      A.dp.continuous.continuousAt.eventually (domain.1.eventually_mem (proj.symm ▸ b))]
      with z kz t a
    intro mem
    have eq : (A.encode z).2 = h l (A.π z) := by
      funext i
      obtain ⟨_,nz,e⟩ := (data i (l i)).2.2.2.2.2 _ ((small a).2 i) _ (t i)
      have root : A.sample i (A.π z,(A.encode z).2 i) = 0 :=
        A.constraint z ⟨inc kz.1,kz.2⟩ mem i
      rw [root] at e
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_left nz))
    unfold g
    rw [← eq]
    exact A.left z
  -- Connectedness keeps each actual graph in a single component.
  have hit (y) (b : y ∈ V) (l) (m : g l y ∈ C) :
      MapsTo (g l) V C ∧ GraphAt X (g l y) k := by
    have mem := (connectedComponentIn_subset _ _ m).1
    have proj : A.π (g l y) ∈ V := by simpa [g,π] using b
    have all := A.whole domain (dg l)
      (fun z i => ⟨inc (into l i).1,(into l i).2⟩) mem proj (single l y b)
    have conn := domain.2.isPreconnected.image _ (dg l).continuousOn
    have lift : g l '' V ⊆ A.over B := image_subset_iff.mpr fun _ i => ⟨all i,into l i⟩
    refine ⟨fun z i => ?_,A.chart domain.1 (dh l) (fun _ t => all t) _ mem proj (single l y b)⟩
    have a := conn.subset_connectedComponentIn (mem_image_of_mem _ b) lift
    rw [← connectedComponentIn_eq m] at a
    exact a (mem_image_of_mem _ i)
  have onSheet {z} (m : z ∈ C) (b : A.π z ∈ V) : ∃ l, g l (A.π z) = z := by
    obtain ⟨mem,pz⟩ := connectedComponentIn_subset _ _ m
    have val (i) : (A.encode z).2 i ∈ range (fun l => α i l (A.π z)) := by
      rw [← roots i _ ((small b).2 i)]
      exact ⟨(dist_pi_lt_iff A.data.fiberPositive).mp pz.2 i,
        A.constraint z ⟨inc pz.1,pz.2⟩ mem i⟩
    choose l eq using val
    have e : h l (A.π z) = (A.encode z).2 := funext eq
    exact ⟨l,by unfold g; rw [e]; exact A.left z⟩
  let I := {l : J | g l x ∈ C}
  let size := Fintype.card I
  let e : Fin size ≃ I := (Fintype.equivFin I).symm
  have ord : A.Ordered C V size := by
    refine ⟨fun i => g (e i),fun i => dg _,?_⟩
    intro y b
    refine ⟨fun i j eq => e.injective (Subtype.ext (unique _ _ _ b eq)),?_⟩
    ext z
    constructor
    · rintro ⟨m,rfl⟩
      obtain ⟨l,eq⟩ := onSheet m b
      have i : l ∈ I := (hit _ b l (by rwa [eq])).1 center
      obtain ⟨t,j⟩ := e.surjective ⟨l,i⟩
      exact ⟨t,by simp [j,eq]⟩
    rintro ⟨t,rfl⟩
    exact ⟨(hit _ center _ (e t).property).1 b,by simp [π,g]⟩
  refine ⟨V,domain,center,vb,by rwa [A.card ord center],?_⟩
  intro z m b
  obtain ⟨l,eq⟩ := onSheet m b
  exact eq ▸ (hit _ b l (by rwa [eq])).2

end Frame
end VectorSheets
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
