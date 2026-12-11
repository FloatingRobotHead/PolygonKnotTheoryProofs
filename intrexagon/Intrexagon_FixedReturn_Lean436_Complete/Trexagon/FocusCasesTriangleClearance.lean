import TrexagonCompat
import MovingFocusSourcePieces
import Trefoil.SmoothingIsotopy
import PhysicalEventApproximation

namespace Trefoil.FocusCases
open Set Filter
open scoped Topology
noncomputable section

noncomputable def triangleStrip (A X P : Space) : Set Space :=
  range (fun v : Time × Time => edge A (edge X P (v.2:ℝ)) (v.1:ℝ))

theorem triangleStrip_collapse (A P : Space) :
    triangleStrip A P P = edge A P '' Icc (0:ℝ) 1 := by
  have same (u : ℝ) : edge P P u=P := by unfold edge; module
  ext x
  constructor
  · rintro ⟨⟨r,u⟩,rfl⟩
    exact ⟨r,r.property,by dsimp; rw [same]⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨(⟨r,hr⟩,0),by dsimp; rw [same]⟩

theorem triangleStrip_eventually_subset {A P : Space} {U : Set Space}
    (openU : IsOpen U) (segment : edge A P '' Icc (0:ℝ) 1 ⊆ U) :
    ∀ᶠ q : Space × Space × Space in 𝓝 (A,P,P),
      triangleStrip q.1 q.2.1 q.2.2 ⊆ U := by
  let f (q : (Space × Space × Space) × (Time × Time)) : Space :=
    edge q.1.1 (edge q.1.2.1 q.1.2.2 (q.2.2:ℝ)) (q.2.1:ℝ)
  have cont : Continuous f := by unfold f edge; fun_prop
  have central (v : Time × Time) : f ((A,P,P),v) ∈ U := by
    apply segment
    refine ⟨v.1,v.1.property,?_⟩
    dsimp [f]
    congr 1
    unfold edge
    module
  have safe : ∀ᶠ q : Space × Space × Space in 𝓝 (A,P,P),
      ∀ v ∈ (univ : Set (Time × Time)), f (q,v)∈U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro v _
    exact cont.continuousAt.eventually (openU.mem_nhds (central v))
  filter_upwards [safe] with q h
  rintro x ⟨v,rfl⟩
  exact h v (mem_univ _)

theorem triangleStrip_eventually_disjoint {A P : Space} {T : Set Space}
    (closedT : IsClosed T)
    (apart : Disjoint (edge A P '' Icc (0:ℝ) 1) T) :
    ∀ᶠ q : Space × Space × Space in 𝓝 (A,P,P),
      Disjoint (triangleStrip q.1 q.2.1 q.2.2) T := by
  have near := triangleStrip_eventually_subset closedT.isOpen_compl
    (disjoint_left.mp apart)
  filter_upwards [near] with q h
  exact disjoint_left.mpr (fun x hx ht => h hx ht)

theorem triangleStrip_disjoint_of_tendsto {ι : Type*} {l : Filter ι}
    {A P : Space} {outer crossing cut : ι → Space} {T : Set Space}
    (out : Tendsto outer l (𝓝 A)) (cross : Tendsto crossing l (𝓝 P))
    (tip : Tendsto cut l (𝓝 P)) (closedT : IsClosed T)
    (apart : Disjoint (edge A P '' Icc (0:ℝ) 1) T) :
    ∀ᶠ q in l, Disjoint (triangleStrip (outer q) (crossing q) (cut q)) T :=
  (out.prodMk_nhds (cross.prodMk_nhds tip)).eventually
    (triangleStrip_eventually_disjoint closedT apart)

theorem movingStrip_subset_triangleStrip {X A P : Space} {g f : ℝ}
    (terminal : f<1) :
    Tangle.movingStrip X A P g f ⊆ triangleStrip A X P := by
  rintro x ⟨⟨h,y⟩,⟨⟨hh,_⟩,hy⟩,rfl⟩
  have yl : -h≤y := (abs_le.mp hy).1
  have yu : y≤h := (abs_le.mp hy).2
  have h1 : h<1 := hh.2.trans_lt terminal
  let ρ := 1-(h-y)/2
  have rp : 0<ρ := by dsimp [ρ]; linarith
  have r1 : ρ≤1 := by dsimp [ρ]; linarith
  let θ := ((h+y)/2)/ρ
  have t0 : 0≤θ := div_nonneg (by linarith) rp.le
  have t1 : θ≤1 := by apply (div_le_one rp).mpr; dsimp [ρ]; linarith
  refine ⟨(⟨ρ,⟨rp.le,r1⟩⟩,⟨θ,⟨t0,t1⟩⟩),?_⟩
  change edge A (edge X P θ) ρ = Tangle.cornerArc X A P h y
  have same : θ*ρ=(h+y)/2 := div_mul_cancel₀ _ rp.ne'
  have other : ρ*(1-θ)=1-h := by
    calc
      ρ*(1-θ)=ρ-θ*ρ := by ring
      _=1-h := by rw [same]; dsimp [ρ]; ring
  simp only [edge,Tangle.cornerArc,max_eq_right hy,smul_add,smul_sub,smul_smul]
  rw [other,mul_comm ρ θ,same]
  dsimp [ρ]
  module

theorem movingStrip_disjoint_of_tendsto {ι : Type*} {l : Filter ι}
    {A P : Space} {outer crossing cut : ι → Space} {T : Set Space}
    (out : Tendsto outer l (𝓝 A)) (cross : Tendsto crossing l (𝓝 P))
    (tip : Tendsto cut l (𝓝 P)) (closedT : IsClosed T)
    (apart : Disjoint (edge A P '' Icc (0:ℝ) 1) T) :
    ∀ᶠ q in l, ∀ g f : ℝ, f<1 →
      Disjoint (Tangle.movingStrip (crossing q) (outer q) (cut q) g f) T := by
  filter_upwards [triangleStrip_disjoint_of_tendsto out cross tip closedT apart] with q clear
  intro g f terminal
  exact clear.mono_left (movingStrip_subset_triangleStrip terminal)

theorem pairedMovingStrips_disjoint_of_tendsto {ι : Type*} {l : Filter ι}
    {A B P : Space} {outerA outerB crossing cutLeft cutRight : ι → Space} {T : Set Space}
    (outA : Tendsto outerA l (𝓝 A)) (outB : Tendsto outerB l (𝓝 B))
    (cross : Tendsto crossing l (𝓝 P))
    (tipLeft : Tendsto cutLeft l (𝓝 P)) (tipRight : Tendsto cutRight l (𝓝 P))
    (closedT : IsClosed T)
    (apart : Disjoint ((edge A P '' Icc (0:ℝ) 1) ∪
      (edge B P '' Icc (0:ℝ) 1)) T) :
    ∀ᶠ q in l, ∀ g f : ℝ, f<1 →
      Disjoint (Tangle.movingStrip (crossing q) (outerA q) (cutLeft q) g f ∪
        Tangle.movingStrip (crossing q) (outerB q) (cutRight q) g f) T := by
  have first := movingStrip_disjoint_of_tendsto outA cross tipLeft closedT
    (apart.mono_left subset_union_left)
  have second := movingStrip_disjoint_of_tendsto outB cross tipRight closedT
    (apart.mono_left subset_union_right)
  filter_upwards [first,second] with q early late
  intro g f terminal
  exact disjoint_union_left.mpr ⟨early g f terminal,late g f terminal⟩

theorem remote_retained_source_clearance (K : AnalyticKnot) {a t : ℝ}
    {U : Set Space} (openU : IsOpen U)
    (anchor : K.curve a∈U) (terminal : K.curve t∈U)
    (sites : ∀ i∈OneHole.Extraction.physicalSites K a t, K.curve i∈U) :
    IsClosed (K.curve '' Icc a t \ U) ∧
      Disjoint (edge (K.curve a) (K.curve t) '' Icc (0:ℝ) 1)
        (K.curve '' Icc a t \ U) := by
  have compact : IsCompact (K.curve '' Icc a t) :=
    isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous
  refine ⟨compact.isClosed.inter openU.isClosed_compl,?_⟩
  apply disjoint_left.mpr
  rintro x ⟨v,hv,rfl⟩ ⟨⟨s,hs,pointEq⟩,outside⟩
  apply outside
  by_cases v0 : v=0
  · simpa [v0,edge] using! anchor
  by_cases v1 : v=1
  · simpa [v1,edge] using! terminal
  by_cases sa : s=a
  · subst s
    exact pointEq ▸ anchor
  by_cases st : s=t
  · subst s
    exact pointEq ▸ terminal
  exact pointEq ▸ sites s ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm sa),
    lt_of_le_of_ne hs.2 st⟩,v,⟨lt_of_le_of_ne hv.1 (Ne.symm v0),
      lt_of_le_of_ne hv.2 v1⟩,pointEq⟩

theorem divided_segments_subset (A B : Space) {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    (edge A (edge A B p) '' Icc (0:ℝ) 1) ∪
      (edge B (edge A B p) '' Icc (0:ℝ) 1) ⊆ edge A B '' Icc (0:ℝ) 1 := by
  rintro x (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
  · refine ⟨u*p,⟨mul_nonneg hu.1 hp.1,?_⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_left hp.2 hu.1).trans (by simpa using! hu.2)
    · unfold edge
      module
  · refine ⟨1-u+u*p,⟨?_,?_⟩,?_⟩
    · exact add_nonneg (sub_nonneg.mpr hu.2) (mul_nonneg hu.1 hp.1)
    · nlinarith [mul_le_mul_of_nonneg_left hp.2 hu.1]
    · unfold edge
      module

theorem moving_strips_avoid_remote_source (K : AnalyticKnot)
    {a t focus p : ℝ} {U : Set Space} (openU : IsOpen U)
    (anchor : K.curve a∈U) (terminal : K.curve t∈U)
    (sites : ∀ i∈OneHole.Extraction.physicalSites K a t, K.curve i∈U)
    (fraction : p∈Icc (0:ℝ) 1)
    (focal : K.curve focus=edge (K.curve a) (K.curve t) p)
    {ι : Type*} {l : Filter ι} {outerA outerB crossing cutLeft cutRight : ι → Space}
    (outA : Tendsto outerA l (𝓝 (K.curve a)))
    (outB : Tendsto outerB l (𝓝 (K.curve t)))
    (cross : Tendsto crossing l (𝓝 (K.curve focus)))
    (tipLeft : Tendsto cutLeft l (𝓝 (K.curve focus)))
    (tipRight : Tendsto cutRight l (𝓝 (K.curve focus))) :
    ∀ᶠ q in l, ∀ g f : ℝ, f<1 →
      Disjoint (Tangle.movingStrip (crossing q) (outerA q) (cutLeft q) g f ∪
        Tangle.movingStrip (crossing q) (outerB q) (cutRight q) g f)
        (K.curve '' Icc a t \ U) := by
  obtain ⟨closed,apart⟩ := remote_retained_source_clearance K openU anchor terminal sites
  apply pairedMovingStrips_disjoint_of_tendsto outA outB cross tipLeft tipRight closed
  apply apart.mono_left
  rw [focal]
  exact divided_segments_subset _ _ fraction

theorem source_window_ambient_room (K : AnalyticKnot) {a t i : ℝ}
    (short : t<a+1) (inside : i∈Icc a t) {W : Set ℝ}
    (openW : IsOpen W) (center : i∈W) :
    ∃ U : Set Space, IsOpen U ∧ K.curve i∈U ∧
      ∀ s∈Icc a t, K.curve s∈U → s∈W := by
  have inj : InjOn K.curve (Icc a t) := by
    intro s hs u hu eq
    rcases lt_trichotomy s u with before|same|after
    · exact (OneHole.Extraction.curve_distinct_short K before
        (by linarith [hs.1,hu.2]) eq.symm).elim
    · exact same
    · exact (OneHole.Extraction.curve_distinct_short K after
        (by linarith [hu.1,hs.2]) eq).elim
  have compact : IsCompact (K.curve '' (Icc a t \ W)) :=
    (isCompact_Icc.inter_right openW.isClosed_compl).image
      (K.analytic.contDiff (n:=1)).continuous
  refine ⟨(K.curve '' (Icc a t \ W))ᶜ,compact.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨s,⟨hs,outside⟩,eq⟩
    exact outside ((inj inside hs eq.symm) ▸ center)
  · intro s hs room
    exact Classical.byContradiction (fun bad => room ⟨s,⟨hs,bad⟩,rfl⟩)

theorem source_windows_ambient_rooms (K : AnalyticKnot) {a t : ℝ}
    (short : t<a+1) {ι : Type*} (site : ι → ℝ) (W : ι → Set ℝ)
    (inside : ∀ j,site j∈Icc a t) (openW : ∀ j,IsOpen (W j))
    (center : ∀ j,site j∈W j) :
    ∃ U : Set Space, IsOpen U ∧ (∀ j,K.curve (site j)∈U) ∧
      (K.curve '' Icc a t ∩ U) ⊆ ⋃ j,K.curve '' W j := by
  choose room openRoom atRoom controlled using fun j =>
    source_window_ambient_room K short (inside j) (openW j) (center j)
  refine ⟨⋃ j,room j,isOpen_iUnion openRoom,fun j => mem_iUnion.mpr ⟨j,atRoom j⟩,?_⟩
  rintro x ⟨⟨s,hs,rfl⟩,here⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp here
  exact mem_iUnion.mpr ⟨j,s,controlled j s hs hj,rfl⟩

end
end Trefoil.FocusCases
