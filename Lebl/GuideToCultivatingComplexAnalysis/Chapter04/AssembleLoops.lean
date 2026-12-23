import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Charts
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Reversal

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Set Bornology Filter Chapter03
open scoped Classical Topology
namespace ArcCover

variable {S U W : Set ℂ} {p : ℂ} {a b d e x y : ℝ} {γ η : ℝ → ℂ}

structure Arc (S : Set ℂ) where
  path : ℝ → ℂ
  left : ℝ
  right : ℝ
  regular : RegularPath path left right
  simple : InjOn path (Icc left right)
  inside : MapsTo path (Icc left right) S

def Arc.image (A : Arc S) := A.path '' Icc A.left A.right
def Arc.start (A : Arc S) := A.path A.left
def Arc.stop (A : Arc S) := A.path A.right
lemma Arc.lt (A : Arc S) : A.left < A.right := A.regular.lt
lemma Arc.cont (A : Arc S) : ContinuousOn A.path (Icc A.left A.right) := p052_l28 A.regular
lemma Arc.compact (A : Arc S) : IsCompact A.image :=
  isCompact_Icc.image_of_continuousOn A.cont
lemma Arc.initial (A : Arc S) : A.start ∈ A.image := ⟨_,left_mem_Icc.mpr A.lt.le,rfl⟩
lemma Arc.final (A : Arc S) : A.stop ∈ A.image := ⟨_,right_mem_Icc.mpr A.lt.le,rfl⟩

lemma Arc.coord (A : Arc S) :
    ∃ k : ℂ → ℝ, Continuous k ∧ LeftInvOn k A.path (Icc A.left A.right) := by
  let f := Function.invFunOn A.path (Icc A.left A.right)
  obtain ⟨k,hk⟩ := ContinuousMap.exists_restrict_eq A.compact.isClosed
    (⟨_,continuousOn_iff_continuous_restrict.mp (p056_l19 A.regular A.simple)⟩ : C(A.image,ℝ))
  refine ⟨k,k.continuous,fun t ht => ?_⟩
  have e : k (A.path t) = f (A.path t) := DFunLike.congr_fun hk ⟨_,mem_image_of_mem _ ht⟩
  exact e.trans (A.simple.leftInvOn_invFunOn ht)

lemma onArc {A : Arc S} {k : ℂ → ℝ} (left : LeftInvOn k A.path (Icc A.left A.right)) :
    InjOn k A.image := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩ e
  rw [left ht,left hs] at e
  rw [e]

structure Window (S : Set ℂ) extends Arc S where
  patch : Set ℂ
  opened : IsOpen patch
  chart : patch ∩ S = path '' Ioo left right

lemma Window.toImage (B : Window S) : B.patch ∩ S ⊆ B.toArc.image := by
  rw [B.chart]
  exact image_mono Ioo_subset_Icc_self

lemma windowAt (h : LocalBoundaryCharts U) (hp : p ∈ frontier U) :
    ∃ B : Window (frontier U), p ∈ B.patch := by
  obtain ⟨W,o,point,γ,a,b,reg,simple,chart⟩ := h.2.1 p hp
  have inside : MapsTo γ (Icc a b) (frontier U) := by
    have near : MapsTo γ (Ioo a b) (frontier U) := fun t ht =>
      (chart.symm.subset (mem_image_of_mem _ ht)).2
    have ext := near.closure_of_continuousOn (by rw [closure_Ioo reg.lt.ne]; exact p052_l28 reg)
    rwa [closure_Ioo reg.lt.ne,isClosed_frontier.closure_eq] at ext
  exact ⟨⟨⟨γ,a,b,reg,simple,inside⟩,W,o,chart⟩,point⟩

lemma alongComponent {B : Arc S} {z : ℂ} (hz : z ∈ B.image) :
    B.image ⊆ connectedComponentIn S z :=
  (isPreconnected_Icc.image B.path B.cont).subset_connectedComponentIn hz B.inside.image_subset

/-- Within a local coordinate an injected arc is strictly monotone. Hence
an interior point of that arc has a neighborhood in the frontier on the arc. -/
lemma includesNeighborhood {A : Arc S} (B : Window S) {u : ℝ} (hu : u ∈ Ioo A.left A.right)
    (hit : A.path u ∈ B.patch) :
    A.image ∈ 𝓝[S] (A.path u) := by
  obtain ⟨k,c,left⟩ := B.coord
  have around : A.path ⁻¹' B.patch ∩ Ioo A.left A.right ∈ 𝓝 u :=
    inter_mem ((A.cont.continuousAt (Icc_mem_nhds hu.1 hu.2)) (B.opened.mem_nhds hit))
      (Ioo_mem_nhds hu.1 hu.2)
  obtain ⟨l,r,_,near,part⟩ := exists_Icc_mem_subset_of_mem_nhds around
  have interior : u ∈ Ioo l r := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr near
  have sub : Icc l r ⊆ Icc A.left A.right := fun _ ht => Ioo_subset_Icc_self (part ht).2
  have map : MapsTo A.path (Icc l r) B.toArc.image :=
    fun _ ht => B.toImage ⟨(part ht).1,A.inside (sub ht)⟩
  let f := k ∘ A.path
  have cont : ContinuousOn f (Icc l r) := c.comp_continuousOn (A.cont.mono sub)
  have inj : InjOn f (Icc l r) := (onArc left).comp (A.simple.mono sub) map
  have lr := (interior.1.trans interior.2).le
  have range : f '' Icc l r ∈ 𝓝 (f u) := by
    have lmem := left_mem_Icc.mpr lr
    have rmem := right_mem_Icc.mpr lr
    have umem := Ioo_subset_Icc_self interior
    rcases cont.strictMonoOn_of_injOn_Icc' lr inj with inc|dec
    · exact mem_of_superset (Icc_mem_nhds (inc lmem umem interior.1) (inc umem rmem interior.2))
        (intermediate_value_Icc lr cont)
    exact mem_of_superset (Icc_mem_nhds (dec umem rmem interior.2) (dec lmem umem interior.1))
      (intermediate_value_Icc' lr cont)
  have pre : k ⁻¹' (f '' Icc l r) ∈ 𝓝 (A.path u) := c.continuousAt range
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨_,inter_mem pre (B.opened.mem_nhds hit),?_⟩
  rintro z ⟨⟨⟨t,ht,eq⟩,inPatch⟩,hz⟩
  exact ⟨t,sub ht,onArc left (map ht) (B.toImage ⟨inPatch,hz⟩) eq⟩

lemma loopComponent (localCharts : LocalBoundaryCharts U) {J : Set ℂ}
    (loop : JordanTrace J) (sub : J ⊆ frontier U) {z : ℂ} (hz : z ∈ J) :
    connectedComponentIn (frontier U) z = J := by
  obtain ⟨γ,a,b,simple,rfl⟩ := loop
  let T := γ '' Icc a b
  have near (w : ℂ) (hw : w ∈ T) : w ∉ closure (frontier U \ T) := by
    obtain ⟨B,hit⟩ := windowAt localCharts (sub hw)
    obtain ⟨F,_,outside,η,c,d,reg,inj,e⟩ := loopArc simple hw
    have inner : η '' Ioo c d ⊆ T := e.symm.subset.trans inter_subset_right
    have whole : η '' Icc c d ⊆ T := by
      have closed : IsClosed T := (isCompact_Icc.image_of_continuousOn (p052_l28 simple.1.1)).isClosed
      have m : MapsTo η (Ioo c d) T := fun _ ht => inner (mem_image_of_mem _ ht)
      have more := m.closure_of_continuousOn (by rw [closure_Ioo reg.lt.ne]; exact p052_l28 reg)
      rw [closure_Ioo reg.lt.ne,closed.closure_eq] at more
      exact more.image_subset
    obtain ⟨u,hu,rfl⟩ := e.subset (show w ∈ Fᶜ ∩ T from ⟨outside,hw⟩)
    let A : Arc (frontier U) := ⟨η,c,d,reg,inj,fun _ h => sub (whole (mem_image_of_mem _ h))⟩
    obtain ⟨W,hW,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (includesNeighborhood (A := A) B hu hit)
    intro inside
    obtain ⟨x,hx,hS,notT⟩ := mem_closure_iff_nhds.mp inside W hW
    exact notT (whole (h ⟨hx,hS⟩))
  refine Subset.antisymm ?_ ((isPreconnected_Icc.image γ (p052_l28 simple.1.1)).subset_connectedComponentIn hz sub)
  intro x hx
  by_contra outside
  have closed : IsClosed T := (isCompact_Icc.image_of_continuousOn (p052_l28 simple.1.1)).isClosed
  have cover : connectedComponentIn (frontier U) z ⊆ Tᶜ ∪ (closure (frontier U \ T))ᶜ :=
    fun p _ => (em (p ∈ T)).elim (fun h => Or.inr (near p h)) Or.inl
  obtain ⟨w,hw,no,other⟩ := isPreconnected_connectedComponentIn _ _ closed.isOpen_compl
    isClosed_closure.isOpen_compl cover ⟨x,hx,outside⟩ ⟨z,mem_connectedComponentIn (sub hz),near z hz⟩
  exact other (subset_closure ⟨connectedComponentIn_subset _ _ hw,no⟩)

def Arc.sub (A : Arc S) {u v : ℝ} (l : A.left ≤ u) (lt : u < v) (r : v ≤ A.right) : Arc S :=
  ⟨A.path,u,v,Pieces.sub A.regular l lt r,A.simple.mono (Icc_subset_Icc l r),
    fun _ ht => A.inside (Icc_subset_Icc l r ht)⟩

def Arc.reverse (A : Arc S) : Arc S := by
  let track : Track S := ⟨_,_,_,A.regular,A.inside⟩
  refine ⟨fun t => A.path (-t),-A.right,-A.left,track.back.path,?_,track.back.inside⟩
  intro t ht s hs h
  exact neg_injective (A.simple ⟨le_neg.mpr ht.2,neg_le.mpr ht.1⟩ ⟨le_neg.mpr hs.2,neg_le.mpr hs.1⟩ h)

lemma Arc.reverseStart (A : Arc S) : A.reverse.start = A.stop := by
  simp [Arc.reverse,Arc.start,Arc.stop]

lemma Arc.reverseStop (A : Arc S) : A.reverse.stop = A.start := by
  simp [Arc.reverse,Arc.start,Arc.stop]

/-- In an endpoint chart the final part of an injected path lies on only
one side. Follow the other side toward an endpoint of the chart. -/
lemma depart (A : Arc S) (B : Window S) (hit : A.stop ∈ B.patch) :
    ∃ D : Arc S, D.start = A.stop ∧ (D.stop = B.toArc.start ∨ D.stop = B.toArc.stop) ∧
      ∃ F : Set ℂ, IsCompact F ∧ A.stop ∉ F ∧
      ∀ s ∈ Ioc D.left D.right, D.path s ∈ A.image → D.path s ∈ F := by
  obtain ⟨k,c,inverse⟩ := B.coord
  obtain ⟨u,hu,point⟩ := B.chart.subset
    (show A.stop ∈ B.patch ∩ S from ⟨hit,A.inside.image_subset A.final⟩)
  have value : k A.stop = u := by rw [← point,inverse (Ioo_subset_Icc_self hu)]
  have pre : A.path ⁻¹' B.patch ∈ 𝓝[Icc A.left A.right] A.right :=
    (A.cont _ (right_mem_Icc.mpr A.lt.le)).preimage_mem_nhdsWithin (B.opened.mem_nhds hit)
  obtain ⟨W,near,inside⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp pre
  obtain ⟨t,between,sub⟩ := exists_Ioc_subset_of_mem_nhds' near A.lt
  obtain ⟨v,tv,vb⟩ := exists_between between.2
  have av := between.1.trans_lt tv
  have part := Icc_subset_Icc av.le (le_refl A.right)
  have map : MapsTo A.path (Icc v A.right) B.toArc.image := by
    intro x hx
    exact B.toImage ⟨inside ⟨sub ⟨tv.trans_le hx.1,hx.2⟩,part hx⟩,A.inside (part hx)⟩
  let F := A.path '' Icc A.left v
  have compact : IsCompact F := isCompact_Icc.image_of_continuousOn
    (A.cont.mono (Icc_subset_Icc le_rfl vb.le))
  have off : A.stop ∉ F := by
    rintro ⟨x,hx,e⟩
    exact (hx.2.trans_lt vb).ne (A.simple ⟨hx.1,hx.2.trans vb.le⟩ (right_mem_Icc.mpr A.lt.le) e)
  have only {z : ℂ} (hz : z ∈ A.image) (miss : ∀ x ∈ Icc v A.right, k (A.path x) ≠ k z) :
      z ∈ F := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x,⟨hx.1,le_of_not_gt fun lt => miss x ⟨lt.le,hx.2⟩ rfl⟩,rfl⟩
  have cont := c.comp_continuousOn (A.cont.mono part)
  have inj := (onArc inverse).comp (A.simple.mono part) map
  rcases cont.strictMonoOn_of_injOn_Icc' vb.le inj with inc|dec
  · refine ⟨B.toArc.sub hu.1.le hu.2 le_rfl,point,Or.inr rfl,F,compact,off,?_⟩
    intro s hs hz
    apply only hz
    intro x hx
    have bound : k (A.path x) ≤ k A.stop :=
      inc.monotoneOn hx (right_mem_Icc.mpr vb.le) hx.2
    change k (A.path x) ≠ k (B.path s)
    rw [inverse ⟨hu.1.le.trans hs.1.le,hs.2⟩]
    exact ((bound.trans_eq value).trans_lt hs.1).ne
  let D := B.toArc.sub le_rfl hu.1 hu.2.le
  refine ⟨D.reverse,D.reverseStart.trans point,Or.inl D.reverseStop,F,compact,off,?_⟩
  intro s hs hz
  change s ∈ Ioc (-u) (-B.left) at hs
  apply only hz
  intro x hx
  have bound : k A.stop ≤ k (A.path x) :=
    dec.antitoneOn hx (right_mem_Icc.mpr vb.le) hx.2
  change k (A.path x) ≠ k (B.path (-s))
  have lt := neg_lt.mpr hs.1
  rw [inverse ⟨le_neg.mpr hs.2,lt.le.trans hu.2.le⟩]
  exact (lt.trans_le (value.symm.trans_le bound)).ne'

/-- Stop at the first return to the old path, if there is one. -/
lemma firstReturn (A : Arc S) (B : Window S) (hit : A.stop ∈ B.patch) :
    ∃ D : Arc S, D.start = A.stop ∧ (∀ s ∈ Ioo D.left D.right, D.path s ∉ A.image) ∧
      (D.stop ∈ A.image ∨ D.stop = B.toArc.start ∨ D.stop = B.toArc.stop) := by
  obtain ⟨D,start,last,F,compact,off,old⟩ := depart A B hit
  by_cases meet : (D.image ∩ F ∩ A.image).Nonempty
  · obtain ⟨k,c,inverse⟩ := D.coord
    obtain ⟨t,⟨_,⟨⟨⟨x,hx,rfl⟩,inF⟩,inA⟩,rfl⟩,least⟩ :=
      (((D.compact.inter compact).inter A.compact).image c).exists_isLeast (meet.image k)
    have strict : D.left < x := hx.1.lt_of_ne fun e => by
      apply off
      rw [← start,Arc.start,e]
      exact inF
    refine ⟨D.sub le_rfl strict hx.2,start,?_,Or.inl inA⟩
    intro s hs hsA
    change s ∈ Ioo D.left x at hs
    have sub : s ∈ Ioc D.left D.right := ⟨hs.1,hs.2.le.trans hx.2⟩
    have h := least (mem_image_of_mem k (show D.path s ∈ D.image ∩ F ∩ A.image from
      ⟨⟨mem_image_of_mem _ (Ioc_subset_Icc_self sub),old s sub hsA⟩,hsA⟩))
    rw [inverse hx,inverse (Ioc_subset_Icc_self sub)] at h
    exact hs.2.not_ge h
  refine ⟨D,start,?_,Or.inr last⟩
  exact fun s hs h => meet ⟨_,⟨mem_image_of_mem _ (Ioo_subset_Icc_self hs),
    old s (Ioo_subset_Ioc_self hs) h⟩,h⟩

lemma glue (A D : Arc S) (start : D.start = A.stop)
    (fresh : ∀ s ∈ Ioo D.left D.right, D.path s ∉ A.image)
    (last : D.stop ∉ A.image ∨ D.stop = A.start) :
    (D.stop ∉ A.image ∧ ∃ E : Arc S, E.image = A.image ∪ D.image) ∨ JordanTrace (A.image ∪ D.image) := by
  let δ := A.right - D.left
  let b := D.right + δ
  let path := splice A.path (fun t => D.path (t-δ)) A.right
  have right : A.right < b := by unfold b δ; linarith [D.lt]
  have shift : D.left + δ = A.right := by unfold δ; ring
  have reg : RegularPath path A.left b := by
    have shifted := shiftPath D.regular δ
    rw [shift] at shifted
    exact (exercise_3_1_11 A.regular shifted (by
      rw [show A.right-δ = D.left by unfold δ; ring]; exact start.symm)).1
  have first (t) (ht : t ≤ A.right) : path t = A.path t := if_pos ht
  have second (t) (ht : A.right ≤ t) : path t = D.path (t-δ) := by
    rcases ht.eq_or_lt with eq|h
    · subst t; rw [first _ le_rfl,show A.right-δ = D.left by unfold δ; ring]
      exact start.symm
    exact if_neg h.not_ge
  have atLast : path b = D.stop := by rw [second b right.le]; simp [b,Arc.stop]
  have range : path '' Icc A.left b = A.image ∪ D.image := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      rcases le_total t A.right with h|h
      · exact Or.inl ⟨t,⟨ht.1,h⟩,(first _ h).symm⟩
      exact Or.inr ⟨t-δ,⟨by linarith,by unfold b at ht; linarith [ht.2]⟩,(second _ h).symm⟩
    rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact ⟨t,⟨ht.1,ht.2.trans right.le⟩,first t ht.2⟩
    have ge : A.right ≤ t+δ := by linarith [ht.1]
    exact ⟨t+δ,⟨A.lt.le.trans ge,add_le_add_left ht.2 _⟩,by rw [second _ ge,add_sub_cancel_right]⟩
  have unique {u v : ℝ} (hu : u ∈ Icc A.left b) (hv : v ∈ Icc A.left b)
      (avoid : A.left < u ∨ D.stop ∉ A.image) (lt : u < v) (same : path u = path v) : False := by
    rcases le_or_gt v A.right with l|r
    · rw [first _ (lt.le.trans l),first _ l] at same
      exact lt.ne (A.simple ⟨hu.1,lt.le.trans l⟩ ⟨hv.1,l⟩ same)
    rcases le_or_gt A.right u with l|l
    · rw [second _ l,second _ r.le] at same
      unfold b at hu hv
      have e := D.simple (show u-δ ∈ Icc D.left D.right from ⟨by linarith,by linarith [hu.2]⟩)
        ⟨by linarith,by linarith [hv.2]⟩ same
      linarith
    rw [first _ l.le] at same
    have onA : path v ∈ A.image := ⟨u,⟨hu.1,l.le⟩,same⟩
    rcases hv.2.eq_or_lt with eq|before
    · rw [eq,atLast] at onA same
      have closes := last.resolve_left (fun h => h onA)
      exact (avoid.resolve_right (fun h => h onA)).ne
        (A.simple (left_mem_Icc.mpr A.lt.le) ⟨hu.1,l.le⟩ (same.trans closes).symm)
    rw [second _ r.le] at onA
    unfold b at before
    exact fresh _ ⟨by linarith,by linarith⟩ onA
  rcases last with disjoint|closed
  · refine .inl ⟨disjoint,?_⟩
    have inj : InjOn path (Icc A.left b) := by
      intro u hu v hv same
      exact le_antisymm (le_of_not_gt fun lt => unique hv hu (.inr disjoint) lt same.symm)
        (le_of_not_gt fun lt => unique hu hv (.inr disjoint) lt same)
    exact ⟨⟨path,_,_,reg,inj,fun t ht => union_subset A.inside.image_subset D.inside.image_subset
      (range.subset (mem_image_of_mem _ ht))⟩,range⟩
  right
  refine ⟨path,_,_,⟨⟨reg,by rw [first _ A.lt.le,atLast,closed]; rfl⟩,?_⟩,range⟩
  intro u hu v hv same
  exact le_antisymm (le_of_not_gt fun lt => unique (Ioc_subset_Icc_self hv) (Ioc_subset_Icc_self hu)
    (.inl hv.1) lt same.symm) (le_of_not_gt fun lt =>
      unique (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hv) (.inl hu.1) lt same)

lemma extendOrClose (A : Arc S) (B : Window S) (hit : A.stop ∈ B.patch) :
    (∃ J : Set ℂ, JordanTrace J ∧ A.stop ∈ J ∧ J ⊆ S) ∨
      ∃ E : Arc S, A.image ⊆ E.image ∧
        ∃ p ∈ E.image, p ∉ A.image ∧ (p = B.toArc.start ∨ p = B.toArc.stop) := by
  obtain ⟨D,start,fresh,last⟩ := firstReturn A B hit
  have joined {P : Arc S} (same : P.stop = A.stop)
      (result : JordanTrace (P.image ∪ D.image)) :
      ∃ J : Set ℂ, JordanTrace J ∧ A.stop ∈ J ∧ J ⊆ S :=
    ⟨_,result,Or.inl (same ▸ P.final),union_subset P.inside.image_subset D.inside.image_subset⟩
  by_cases meet : D.stop ∈ A.image
  · obtain ⟨u,hu,endpoint⟩ := meet
    have before : u < A.right := by
      refine hu.2.lt_of_ne fun eq => D.lt.ne (D.simple (left_mem_Icc.mpr D.lt.le)
        (right_mem_Icc.mpr D.lt.le) ?_)
      exact start.trans ((congrArg A.path eq.symm).trans endpoint)
    let P := A.sub hu.1 before le_rfl
    have sub : P.image ⊆ A.image := image_mono (Icc_subset_Icc hu.1 le_rfl)
    have closed : D.stop = P.start := endpoint.symm
    rcases glue P D start (fun s hs h => fresh s hs (sub h)) (Or.inr closed) with bad|loop
    · exact (bad.1 (closed.symm ▸ P.initial)).elim
    exact Or.inl (joined (P := P) rfl loop)
  rcases glue A D start fresh (Or.inl meet) with ⟨_,E,e⟩|loop
  · right
    refine ⟨E,?_,D.stop,?_,meet,last.resolve_left meet⟩
    · rw [e]; exact subset_union_left
    rw [e]; exact Or.inr D.final
  exact Or.inl (joined (P := A) rfl loop)

/-- Choose an injected arc visiting as many endpoints of a finite chart
cover as possible. Following an unused branch must close a loop, since
otherwise the arc would reach one more endpoint. -/
lemma component (bounded : IsBounded U) (charts : LocalBoundaryCharts U) (hp : p ∈ frontier U) :
    JordanTrace (connectedComponentIn (frontier U) p) := by
  let S := frontier U
  let C := connectedComponentIn S p
  have compact : IsCompact S := bounded.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨T,cover⟩ := compact.elim_finite_subcover (fun B : Window S => B.patch)
    (fun B => B.opened) (fun z hz => mem_iUnion.mpr (windowAt charts hz))
  let V := (T.image fun B => B.toArc.start) ∪ (T.image fun B => B.toArc.stop)
  let visited (A : Arc S) := V.filter fun w => w ∈ A.image
  let eligible := V.powerset.filter fun W => ∃ A : Arc S, A.image ⊆ C ∧ W = visited A
  have member (A : Arc S) (sub : A.image ⊆ C) : visited A ∈ eligible :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),A,sub,rfl⟩
  obtain ⟨B,hit⟩ := windowAt charts hp
  have existsArc : eligible.Nonempty :=
    ⟨_,member B.toArc (alongComponent (B.toImage ⟨hit,hp⟩))⟩
  obtain ⟨W,hw,maximal⟩ := eligible.exists_max_image Finset.card existsArc
  obtain ⟨A,inside,rfl⟩ := (Finset.mem_filter.mp hw).2
  have tip := inside A.final
  obtain ⟨D,hd,patch⟩ := mem_iUnion₂.mp (cover (connectedComponentIn_subset _ _ tip))
  rcases extendOrClose A D patch with ⟨J,loop,z,sub⟩|⟨E,inc,q,hq,new,choice⟩
  · rw [connectedComponentIn_eq tip,loopComponent charts loop sub z]
    exact loop
  have more : E.image ⊆ C := by
    unfold C
    rw [connectedComponentIn_eq tip]
    exact alongComponent (inc A.final)
  have selected : q ∈ V := by
    rcases choice with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
  have strict : visited A ⊂ visited E := by
    constructor
    · intro w hw
      obtain ⟨v,h⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨v,inc h⟩
    intro subset
    exact new (Finset.mem_filter.mp (subset (Finset.mem_filter.mpr ⟨selected,hq⟩))).2
  exact ((Finset.card_lt_card strict).not_ge (maximal _ (member E more))).elim

end ArcCover

/-- 121:39–45. Exercise 4.7.7. The boundedness hypothesis makes the frontier compact. -/
theorem exercise_4_7_7 {U : Set ℂ} (bounded : IsBounded U) :
    PiecewiseBoundary U ↔ LocalBoundaryCharts U := by
  refine ⟨exercise_4_7_7_forward,fun charts => ⟨bounded,charts.1,?_,charts.2.2⟩⟩
  let components := exercise_4_7_7_finite bounded charts
  refine ⟨components.toFinset,?_,?_,?_⟩
  · intro S hS
    obtain ⟨p,hp,rfl⟩ := components.mem_toFinset.mp hS
    exact ArcCover.component bounded charts hp
  · intro S hS T hT different
    obtain ⟨x,_,rfl⟩ := components.mem_toFinset.mp hS
    obtain ⟨y,_,rfl⟩ := components.mem_toFinset.mp hT
    exact disjoint_left.mpr fun z hx hy =>
      different ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  apply Subset.antisymm
  · exact fun z hz => mem_iUnion₂.mpr ⟨_,components.mem_toFinset.mpr
      (mem_image_of_mem _ hz),mem_connectedComponentIn hz⟩
  apply iUnion₂_subset
  intro S hS
  obtain ⟨p,_,rfl⟩ := components.mem_toFinset.mp hS
  exact connectedComponentIn_subset _ _

abbrev LocalAndGlobalPiecewiseBoundary := @exercise_4_7_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
