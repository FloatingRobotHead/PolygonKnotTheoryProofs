import TrexagonCompat
import AlternateWallSurgery
import AlternateWallParametrization

namespace Trefoil.Tangle
open Set
noncomputable section

structure MarkedBandLoop where
  a : ℝ
  s : ℝ
  source : ℝ → Space
  returning : ℝ → Space
  band : Time × Time → Space
  f : Time → ℝ
  g : Time → ℝ
  fs : Continuous source
  gs : Continuous returning
  bs : Topology.IsEmbedding band
  fi : InjOn source (Icc a s)
  gi : InjOn returning (Icc (0:ℝ) 1)
  fc : Continuous f
  gc : Continuous g
  fo : StrictAnti f
  go : StrictMono g
  fx : ∀ z, f z ∈ Ioo a s
  gx : ∀ z, g z ∈ Ioo (0:ℝ) 1
  meet : ∀ t ∈ Icc a s, ∀ u ∈ Icc (0:ℝ) 1,
    source t = returning u ↔ (t=a ∧ u=1) ∨ (t=s ∧ u=0)
  fRail : ∀ z, band (z,0) = source (f z)
  gRail : ∀ z, band (z,1) = returning (g z)
  trace : ∀ p : Time × Time, band p ∈ source '' Icc a s ∪ returning '' Icc 0 1 ↔ p.2=0 ∨ p.2=1

namespace MarkedBandLoop
variable (D : MarkedBandLoop)

noncomputable def knot := D.source '' Icc D.a D.s ∪ D.returning '' Icc 0 1
noncomputable def early := (D.source '' Icc D.a (D.f 1) ∪ D.returning '' Icc (D.g 1) 1) ∪ range (fun u : Time => D.band (1,u))
noncomputable def late := (D.source '' Icc (D.f 0) D.s ∪ D.returning '' Icc 0 (D.g 0)) ∪ range (fun u : Time => D.band (0,u))

private theorem source_on_band {t : ℝ} (ht : t∈Icc D.a D.s) (p : Time × Time) :
    D.source t=D.band p ↔ t=D.f p.1 ∧ p.2=0 := by
  cases p with | mk z u =>
  constructor
  · intro eq
    have h := (D.trace (z,u)).1 (eq ▸ Or.inl ⟨t,ht,rfl⟩)
    rcases h with h|h
    · change u=0 at h; subst u
      rw [D.fRail] at eq
      exact ⟨D.fi ht (Ioo_subset_Icc_self (D.fx _)) eq,rfl⟩
    · change u=1 at h; subst u
      rw [D.gRail] at eq
      rcases (D.meet _ ht _ (Ioo_subset_Icc_self (D.gx z))).1 eq with h|h
      · exact ((D.gx z).2.ne h.2).elim
      · exact ((D.gx z).1.ne' h.2).elim
  · rintro ⟨rfl,hu⟩; change u=0 at hu; subst u; exact (D.fRail z).symm

private theorem return_on_band {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (p : Time × Time) :
    D.returning t=D.band p ↔ t=D.g p.1 ∧ p.2=1 := by
  cases p with | mk z u =>
  constructor
  · intro eq
    have h := (D.trace (z,u)).1 (eq ▸ Or.inr ⟨t,ht,rfl⟩)
    rcases h with h|h
    · change u=0 at h; subst u
      rw [D.fRail] at eq
      rcases (D.meet _ (Ioo_subset_Icc_self (D.fx z)) _ ht).1 eq.symm with h|h
      · exact ((D.fx z).1.ne' h.1).elim
      · exact ((D.fx z).2.ne h.1).elim
    · change u=1 at h; subst u
      rw [D.gRail] at eq
      exact ⟨D.gi ht (Ioo_subset_Icc_self (D.gx z)) eq,rfl⟩
  · rintro ⟨rfl,hu⟩; change u=1 at hu; subst u; exact (D.gRail z).symm

private theorem on_band_iff {t : ℝ} :
    (t∈Icc D.a D.s → (D.source t∈range D.band ↔ t∈Icc (D.f 1) (D.f 0))) ∧
    (t∈Icc (0:ℝ) 1 → (D.returning t∈range D.band ↔ t∈Icc (D.g 0) (D.g 1))) := by
  constructor
  · intro ht
    constructor
    · rintro ⟨p,eq⟩
      obtain ⟨rfl,_⟩ := (D.source_on_band ht p).1 eq.symm
      exact ⟨D.fo.antitone (show p.1≤1 from p.1.property.2),D.fo.antitone (show 0≤p.1 from p.1.property.1)⟩
    · intro h
      obtain ⟨z,rfl⟩ := (isPreconnected_range D.fc).ordConnected.out (mem_range_self 1) (mem_range_self 0) h
      exact ⟨(z,0),D.fRail z⟩
  · intro ht
    constructor
    · rintro ⟨p,eq⟩
      obtain ⟨rfl,_⟩ := (D.return_on_band ht p).1 eq.symm
      exact ⟨D.go.monotone (show 0≤p.1 from p.1.property.1),D.go.monotone (show p.1≤1 from p.1.property.2)⟩
    · intro h
      obtain ⟨z,rfl⟩ := (isPreconnected_range D.gc).ordConnected.out (mem_range_self 0) (mem_range_self 1) h
      exact ⟨(z,1),D.gRail z⟩

theorem smoothing_eq : bandSmoothing D.band D.knot = D.early ∪ D.late := by
  let C := D.band '' {p : Time × Time | p.1=0 ∨ p.1=1}
  have cap (z : Time) (hz : z=0 ∨ z=1) (u : Time) : D.band (z,u) ∈ C := ⟨_,hz,rfl⟩
  ext x
  constructor
  · rintro (⟨(⟨t,ht,rfl⟩|⟨t,ht,rfl⟩),out⟩|⟨⟨z,u⟩,hz,rfl⟩)
    · have ext := mt ((D.on_band_iff).1 ht).2 out
      by_cases h : t≤D.f 1
      · exact Or.inl (Or.inl (Or.inl ⟨t,⟨ht.1,h⟩,rfl⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨t,⟨(le_of_not_ge (fun h' => ext ⟨le_of_not_ge h,h'⟩)),ht.2⟩,rfl⟩))
    · have ext := mt ((D.on_band_iff).2 ht).2 out
      by_cases h : t≤D.g 0
      · exact Or.inr (Or.inl (Or.inr ⟨t,⟨ht.1,h⟩,rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨t,⟨(le_of_not_ge (fun h' => ext ⟨le_of_not_ge h,h'⟩)),ht.2⟩,rfl⟩))
    · rcases hz with h|h
      · change z=0 at h; subst z; exact Or.inr (Or.inr ⟨u,rfl⟩)
      · change z=1 at h; subst z; exact Or.inl (Or.inr ⟨u,rfl⟩)
  · rintro (((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨u,rfl⟩)|((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨u,rfl⟩))
    · rcases ht.2.eq_or_lt with h|h
      · exact Or.inr (h ▸ D.fRail 1 ▸ cap 1 (Or.inr rfl) 0)
      · have tI := And.intro ht.1 (ht.2.trans (D.fx 1).2.le)
        exact Or.inl ⟨Or.inl ⟨t,tI,rfl⟩,fun hr => not_le_of_gt h (((D.on_band_iff).1 tI).1 hr).1⟩
    · rcases ht.1.eq_or_lt with h|h
      · exact Or.inr (h ▸ D.gRail 1 ▸ cap 1 (Or.inr rfl) 1)
      · have tI := And.intro ((D.gx 1).1.le.trans ht.1) ht.2
        exact Or.inl ⟨Or.inr ⟨t,tI,rfl⟩,fun hr => not_le_of_gt h (((D.on_band_iff).2 tI).1 hr).2⟩
    · exact Or.inr (cap 1 (Or.inr rfl) u)
    · rcases ht.1.eq_or_lt with h|h
      · exact Or.inr (h ▸ D.fRail 0 ▸ cap 0 (Or.inl rfl) 0)
      · have tI := And.intro ((D.fx 0).1.le.trans ht.1) ht.2
        exact Or.inl ⟨Or.inl ⟨t,tI,rfl⟩,fun hr => not_le_of_gt h (((D.on_band_iff).1 tI).1 hr).2⟩
    · rcases ht.2.eq_or_lt with h|h
      · exact Or.inr (h ▸ D.gRail 0 ▸ cap 0 (Or.inl rfl) 1)
      · have tI := And.intro ht.1 (ht.2.trans (D.gx 0).2.le)
        exact Or.inl ⟨Or.inr ⟨t,tI,rfl⟩,fun hr => not_le_of_gt h (((D.on_band_iff).2 tI).1 hr).1⟩
    · exact Or.inr (cap 0 (Or.inl rfl) u)

theorem disjoint_components : Disjoint D.early D.late := by
  have fo := D.fo (show (0:Time)<1 by exact zero_lt_one)
  have go := D.go (show (0:Time)<1 by exact zero_lt_one)
  have x1 := D.fx 1; have x0 := D.fx 0; have y1 := D.gx 1; have y0 := D.gx 0
  have ed1 {t : ℝ} (h : t∈Icc D.a (D.f 1)) : t∈Icc D.a D.s := ⟨h.1,h.2.trans x1.2.le⟩
  have ed0 {t : ℝ} (h : t∈Icc (D.f 0) D.s) : t∈Icc D.a D.s := ⟨x0.1.le.trans h.1,h.2⟩
  have rt1 {t : ℝ} (h : t∈Icc (D.g 1) 1) : t∈Icc (0:ℝ) 1 := ⟨y1.1.le.trans h.1,h.2⟩
  have rt0 {t : ℝ} (h : t∈Icc 0 (D.g 0)) : t∈Icc (0:ℝ) 1 := ⟨h.1,h.2.trans y0.2.le⟩
  apply Set.disjoint_left.mpr
  rintro p ((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨z,rfl⟩) ((⟨v,hv,e⟩|⟨v,hv,e⟩)|⟨w,e⟩)
  · have k := D.fi (ed0 hv) (ed1 ht) e; linarith only [fo,k,ht.2,hv.1]
  · rcases (D.meet _ (ed1 ht) _ (rt0 hv)).1 e.symm with h|h
    · linarith only [h.2,y0.2,hv.2]
    · linarith only [h.1,x1.2,ht.2]
  · have k := ((D.source_on_band (ed1 ht) (0,w)).1 e.symm).1
    change t=D.f 0 at k; linarith only [k,fo,ht.2]
  · rcases (D.meet _ (ed0 hv) _ (rt1 ht)).1 e with h|h
    · linarith only [h.1,x0.1,hv.1]
    · linarith only [h.2,y1.1,ht.1]
  · have k := D.gi (rt0 hv) (rt1 ht) e; linarith only [go,k,ht.1,hv.2]
  · have k := ((D.return_on_band (rt1 ht) (0,w)).1 e.symm).1
    change t=D.g 0 at k; linarith only [k,go,ht.1]
  · have k := ((D.source_on_band (ed0 hv) (1,z)).1 e).1
    change v=D.f 1 at k; linarith only [k,fo,hv.1]
  · have k := ((D.return_on_band (rt0 hv) (1,z)).1 e).1
    change v=D.g 1 at k; linarith only [k,go,hv.2]
  · exact zero_ne_one (congrArg Prod.fst (D.bs.injective e) : (0:Time)=1)

theorem component_properties :
    (IsCompact D.early ∧ IsConnected D.early) ∧ (IsCompact D.late ∧ IsConnected D.late) := by
  have ab := (D.fx 0).1.trans (D.fx 0).2
  have uc : Continuous (fun u : Time => D.band (1,u)) := D.bs.continuous.comp (continuous_const.prodMk continuous_id)
  have lc : Continuous (fun u : Time => D.band (0,u)) := D.bs.continuous.comp (continuous_const.prodMk continuous_id)
  have endA : D.source D.a = D.returning 1 :=
    (D.meet _ (left_mem_Icc.mpr ab.le) _ (by simp)).2 (Or.inl ⟨rfl,rfl⟩)
  have endS : D.source D.s = D.returning 0 :=
    (D.meet _ (right_mem_Icc.mpr ab.le) _ (by simp)).2 (Or.inr ⟨rfl,rfl⟩)
  constructor
  · refine ⟨((isCompact_Icc.image D.fs).union (isCompact_Icc.image D.gs)).union (isCompact_range uc),?_,?_⟩
    · exact ⟨_,Or.inr (mem_range_self 0)⟩
    · apply IsPreconnected.union (D.band (1,0)) (Or.inl ⟨D.f 1,right_mem_Icc.mpr (D.fx 1).1.le,(D.fRail 1).symm⟩) (show D.band (1,0) ∈ range (fun u : Time => D.band (1,u)) from ⟨0,rfl⟩) _ (isPreconnected_range uc)
      exact IsPreconnected.union (D.source D.a) ⟨D.a,left_mem_Icc.mpr (D.fx 1).1.le,rfl⟩
        ⟨1,right_mem_Icc.mpr (D.gx 1).2.le,endA.symm⟩
        (isPreconnected_Icc.image _ D.fs.continuousOn) (isPreconnected_Icc.image _ D.gs.continuousOn)
  · refine ⟨((isCompact_Icc.image D.fs).union (isCompact_Icc.image D.gs)).union (isCompact_range lc),?_,?_⟩
    · exact ⟨_,Or.inr (mem_range_self 0)⟩
    · apply IsPreconnected.union (D.band (0,0)) (Or.inl ⟨D.f 0,left_mem_Icc.mpr (D.fx 0).2.le,(D.fRail 0).symm⟩) (show D.band (0,0) ∈ range (fun u : Time => D.band (0,u)) from ⟨0,rfl⟩) _ (isPreconnected_range lc)
      exact IsPreconnected.union (D.source D.s) ⟨D.s,right_mem_Icc.mpr (D.fx 0).2.le,rfl⟩
        ⟨0,left_mem_Icc.mpr (D.gx 0).1.le,endS.symm⟩
        (isPreconnected_Icc.image _ D.fs.continuousOn) (isPreconnected_Icc.image _ D.gs.continuousOn)

end MarkedBandLoop

theorem physical_marked_loop {K : AnalyticKnot} {a L R s i : ℝ} (D : ResolvedSweep K a L R)
    (ha : a∈Ico 0 1) (Ra : R<a+1) (hs : s∈Icc L R) (as : a<s) (regular : s∉D.events)
    (hi : i∈D.sites) {B : Time × Time → Space} (embedded : Topology.IsEmbedding B)
    (rails : OrientedBandRails K a (D.cut i).1 (D.cut i).2 s B)
    (trace : ∀ p, B p∈D.family s ↔ p.2=0 ∨ p.2=1) :
    ∃ M : MarkedBandLoop, M.knot=D.family s ∧ M.band=B ∧ M.source=D.editedSource ∧
      M.returning=edge (K.curve s) (K.curve a) ∧ M.a=a ∧ M.s=s := by
  obtain ⟨f,g,fo,go,fc,gc,marks⟩ := rails
  obtain ⟨al,li,ir,rL⟩ := D.order i hi
  let l := (D.cut i).1
  let r := (D.cut i).2
  let u (z : Time) := l + (f z)*(r-l)
  have lr : l<r := li.trans ir
  have dur := sub_pos.mpr lr
  have pos (z : Time) : u z∈Ioo l r := by
    have h := (marks z).1
    dsimp [u]
    exact ⟨lt_add_of_pos_right _ (mul_pos h.1 dur),by linarith only [mul_lt_of_lt_one_left dur h.2]⟩
  have finj : Function.Injective (edge (K.curve s) (K.curve a)) := by
    have distinct : K.curve a≠K.curve s := Ne.symm (distinct_in_turn K ha le_rfl as (hs.2.trans_lt Ra))
    intro x y eq
    have zero : (x-y) • (K.curve a-K.curve s)=0 := calc
      _ = edge (K.curve s) (K.curve a) x - edge (K.curve s) (K.curve a) y := by unfold edge; module
      _ = 0 := sub_eq_zero.mpr eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr distinct))
  let M : MarkedBandLoop := {
    a := a, s := s, source := D.editedSource, returning := edge (K.curve s) (K.curve a), band := B,
    f := u, g := g, fs := D.editedSource_continuous, gs := by unfold edge; fun_prop,
    bs := embedded, fi := D.editedSource_injOn ha Ra hs, gi := finj.injOn,
    fc := by dsimp [u]; fun_prop, gc := gc,
    fo := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right (fo h) dur) _, go := go,
    fx := fun z => ⟨al.trans (pos z).1,(pos z).2.trans rL |>.trans_le hs.1⟩,
    gx := fun z => (marks z).2.1,
    meet := fun _ ht _ hv => D.edited_return_incidence ha Ra hs as regular ht hv,
    fRail := by
      intro z
      have frac : (u z-l)/(r-l)=f z := by dsimp [u]; field_simp [dur.ne'] <;> ring
      exact (marks z).2.2.1.trans (((D.editedSource_cut hi (Ioo_subset_Icc_self (pos z))).trans (congrArg (edge _ _) frac)).symm)
    gRail := fun z => (marks z).2.2.2,
    trace := by
      intro p
      change B p∈D.editedSource '' Icc a s ∪ returnEdge K a s ↔ _
      rw [← D.family_eq_editedSource hs]
      exact trace p }
  exact ⟨M,(D.family_eq_editedSource hs).symm,rfl,rfl,rfl,rfl,rfl⟩

theorem physical_smoothing_components_at_loss {K : AnalyticKnot} (E : OneHole.Event K) :
    ∃ i∈E.D.sites, E.b ∈ secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
    ∃ (x y : ℝ) (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (k : C(ℝ,ℝ)),
    x∈Ioo E.p E.b ∧ y∈Ioo E.b E.q ∧ IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧
    (∀ s∈({x,y}:Set ℝ), ∃ M : MarkedBandLoop,
      M.source=E.D.editedSource ∧ M.returning=edge (K.curve s) (K.curve E.a) ∧
      M.band=box s ∘ chordBand (k s) ∧ M.knot=E.D.family s ∧
      bandSmoothing M.band (E.D.family s)=M.early ∪ M.late ∧
      Disjoint M.early M.late ∧ (IsCompact M.early ∧ IsConnected M.early) ∧
      (IsCompact M.late ∧ IsConnected M.late) ∧
      bandSmoothing (M.band ∘ Prod.swap) (M.early ∪ M.late)=E.D.family s) ∧
    ∃ A : C(Time,ℂ), A 0=0 ∧ A 1=2*Real.pi*Complex.I ∧
      ∀ z u : Time, Complex.exp (A z)*(chordBand (k x) (z,u)).2=(chordBand (k y) (z,u)).2 := by
  obtain ⟨i,hi,ev,x,y,box,k,hx,hy,ux,ny,bands,twist⟩ := oriented_band_pair_at_loss E
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  refine ⟨i,hi,ev,x,y,box,k,hx,hy,ux,ny,?_,twist⟩
  intro s h
  have inQ : s∈Ioo E.p E.q ∧ s≠E.b := by
    rcases h with h|h
    · change s=x at h; subst s; exact ⟨⟨hx.1,hx.2.trans bq⟩,hx.2.ne⟩
    · change s=y at h; subst s; exact ⟨⟨pb.trans hy.1,hy.2⟩,hy.1.ne'⟩
  obtain ⟨emb,rails,cut⟩ := bands s h
  obtain ⟨M,knot,band,src,ret,_,_⟩ := physical_marked_loop E.D E.anchor Ra
    ⟨(Lp.trans inQ.1.1).le,(inQ.1.2.trans qR).le⟩ ((aL.trans Lp).trans inQ.1.1)
    (fun o => inQ.2 ((E.isolated _ inQ.1).1 o)) hi emb rails cut
  refine ⟨M,src,ret,band,knot,knot ▸ M.smoothing_eq,M.disjoint_components,
    M.component_properties.1,M.component_properties.2,?_⟩
  rw [←M.smoothing_eq,←knot]
  exact (band_surgery_inverse M.bs.injective M.trace).2

end
end Trefoil.Tangle
