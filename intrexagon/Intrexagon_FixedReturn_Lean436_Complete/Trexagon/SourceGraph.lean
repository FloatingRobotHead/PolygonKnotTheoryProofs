import TrexagonCompat
import SourceCube

namespace TrexagonTransfer.SourceText
open Set Filter Topology Trefoil Trefoil.Tangle PlanarBand PlanarBand.Direct
noncomputable section

structure EmbeddedGraph (E : Type) where
  edge : E → Time → Space
  verts : Set Space
  nonemptyEdges : Nonempty E
  embedded : ∀ e, IsEmbedding (edge e)
  ends : ∀ e t, edge e t ∈ verts ↔ t=0 ∨ t=1
  meet : ∀ e f, e ≠ f → range (edge e) ∩ range (edge f) ⊆ verts
  distinct : ∀ e f, {edge e 0,edge e 1} = ({edge f 0,edge f 1} : Set Space) → e=f
  localFinite : ∀ x ∈ verts ∪ ⋃ e, range (edge e), ∃ N ∈ 𝓝 x,
    (verts ∩ N).Finite ∧ {e | (range (edge e) ∩ N).Nonempty}.Finite
  locallyClosed : IsLocallyClosed (verts ∪ ⋃ e, range (edge e))

noncomputable def EmbeddedGraph.carrier {E} (g : EmbeddedGraph E) := g.verts ∪ ⋃ e, range (g.edge e)

noncomputable def CernavskiiGraphRepair : Prop :=
  ∀ (E : Type) (g : EmbeddedGraph E),
    (∀ e t, t ≠ 0 → t ≠ 1 → FlatLineAt (g.edge e) t) →
    ∀ P : Set Space, P.Countable → P ⊆ g.carrier \ g.verts →
    (∀ x ∈ g.carrier, AccPt x (𝓟 P) → x ∈ g.verts) →
    (∀ e t, t ≠ 0 → t ≠ 1 → g.edge e t ∉ P → LinePLAt (g.edge e) univ t) →
    ∀ p ∈ P, ∀ U ∈ 𝓝 p, ∃ H : Space ≃ₜ Space,
      EqOn H id Uᶜ ∧ (∀ y, y ≠ p → FanPLAt H y) ∧
      ∃ N ∈ 𝓝 p, ∀ e t, g.edge e t ∈ N → LinePLAt (H ∘ g.edge e) univ t

private noncomputable def arcGraph (q : Time → Space) (emb : IsEmbedding q) : EmbeddedGraph Unit where
  edge _ := q
  verts := {q 0,q 1}
  nonemptyEdges := inferInstance
  embedded _ := emb
  ends _ t := by simp [emb.injective.eq_iff]
  meet e f ne := False.elim (ne (Subsingleton.elim _ _))
  distinct e f _ := Subsingleton.elim _ _
  localFinite x _ := ⟨univ,univ_mem,((finite_singleton _).insert _).subset inter_subset_left,Set.toFinite _⟩
  locallyClosed := by
    have e : ({q 0,q 1} : Set Space) ⊆ range q := by simp [insert_subset_iff,mem_range_self]
    simpa only [iUnion_const,union_eq_right.mpr e] using!
      (isCompact_range emb.continuous).isClosed.isLocallyClosed

private theorem unpuncture {f : Time → Space} {u t : Time} (ne : t ≠ u)
    (h : LinePLAt f {u}ᶜ t) : LinePLAt f univ t := by
  obtain ⟨l,r,A,B,old,_,_,left,right⟩ := h
  obtain ⟨a,b,nb,lo,hi,sub⟩ := window (inter_mem old (isOpen_compl_singleton.mem_nhds ne))
  refine ⟨a,b,A,B,nb,lo,hi,?_,?_⟩
  · rintro s ⟨⟨as,st⟩,_⟩
    obtain ⟨lr,away⟩ := sub ⟨as,st.trans hi⟩
    exact left s ⟨⟨lr.1,st⟩,away⟩
  · rintro s ⟨⟨ts,sb⟩,_⟩
    obtain ⟨lr,away⟩ := sub ⟨lo.trans ts,sb⟩
    exact right s ⟨⟨ts,lr.2⟩,away⟩

private theorem moveFlat {q : Time → Space} (H : Space ≃ₜ Space) (flat : FlatInterval q) :
    FlatInterval (H ∘ q) := by
  intro t
  obtain ⟨F,a,b,order,ends,nb⟩ := flat t
  refine ⟨H.symm.trans F,a,b,order,by simpa using! ends,?_⟩
  have tr : Tendsto H.symm (𝓝 ((H ∘ q) t)) (𝓝 (q t)) := by
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using! H.symm.continuous.tendsto ((H ∘ q) t)
  filter_upwards [tr.eventually nb] with y hy
  rw [range_comp]
  rw [← H.preimage_symm]
  exact hy

noncomputable def IsolatedArcRepair : Prop :=
  ∀ (f : Time → Space), IsEmbedding f → FlatInterval f →
    (∀ t, t ≠ mid → LinePLAt f univ t) →
    ∀ U : Set Space, IsOpen U → f mid ∈ U →
    ∃ J : Space ≃ₜ Space, EqOn J id Uᶜ ∧
      (∀ y, y ≠ f mid → FanPLAt J y) ∧ LinePLAt (J ∘ f) univ mid

theorem isolated_of_graph_reading (repair : CernavskiiGraphRepair) : IsolatedArcRepair := by
  intro f ef flat pl U op pIn
  let p := f mid
  let g := arcGraph f ef
  have notV : p ∉ g.verts := by
    change f mid ∉ ({f 0,f 1} : Set Space)
    simp [ef.injective.eq_iff,show mid ≠ 0 by intro h; have := congrArg Subtype.val h; norm_num [mid] at this,
      show mid ≠ 1 by intro h; have := congrArg Subtype.val h; norm_num [mid] at this]
  have good : ({p} : Set Space) ⊆ g.carrier \ g.verts := by
    rintro x (rfl : x=p)
    exact ⟨Or.inr (mem_iUnion.mpr ⟨(),mem_range_self mid⟩),notV⟩
  have single (x : Space) (acc : AccPt x (𝓟 ({p} : Set Space))) : False := by
    by_cases eq : x = p
    · obtain ⟨y,hy,ne⟩ := accPt_iff_nhds.mp acc univ univ_mem
      exact ne ((mem_singleton_iff.mp hy.2).trans eq.symm)
    · obtain ⟨y,hy,_⟩ := accPt_iff_nhds.mp acc {p}ᶜ (isOpen_compl_singleton.mem_nhds eq)
      exact hy.1 hy.2
  obtain ⟨J,jfix,jpl,N,nb,localPL⟩ := repair Unit g
    (fun _ t _ _ => flatLine_of_global flat t) {p} (countable_singleton p)
    good (fun x _ acc => False.elim (single x acc))
    (fun _ t _ _ nt => pl t (fun h => nt (congrArg f h))) p (mem_singleton p) U (op.mem_nhds pIn)
  exact ⟨J,jfix,jpl,localPL () mid (mem_of_mem_nhds nb)⟩

theorem interval_of_cube_and_repair (cube : CernavskiiCubeCorollary) (repair : IsolatedArcRepair) :
    LocalIntervalStraightening := by
  intro q emb flat d pos small left right U op inside
  have midIn : q mid ∈ U := inside mid (le_of_lt small) (by change (1:ℝ)/2 ≤ 1-d; linarith)
  have sub : q '' inner d CubeShape.line ⊆ U := by
    rintro x ⟨t,ht,rfl⟩
    exact inside t ht.1 ht.2
  obtain ⟨H,fix,off⟩ := cube CubeShape.line q ⟨emb,flatLine_of_global flat⟩ d pos small
    (collarPL small left right) U (op.mem_nhdsSet.mpr sub)
  let f := H ∘ q
  have ef : IsEmbedding f := H.isEmbedding.comp emb
  have pl (t : Time) (nt : t ≠ mid) : LinePLAt f univ t := unpuncture nt (off t nt)
  let p := f mid
  have pIn : p ∈ U := by
    by_contra bad
    have back : H p = p := fix bad
    exact bad ((H.injective (show H (q mid) = H p from back.symm)) ▸ midIn)
  obtain ⟨J,jfix,jpl,localPL⟩ := repair f ef (moveFlat H flat) pl U op pIn
  refine ⟨H.trans J,fun z hz => by simpa [Homeomorph.trans_apply,fix hz] using! jfix hz,compact_PL (fun t => ?_)⟩
  by_cases eq : t=mid
  · subst t
    exact localPL
  · exact linePL_comp (H := J) (q := f) ef.continuous (pl t eq) (jpl (f t) (fun same => eq (ef.injective same)))

end
end TrexagonTransfer.SourceText
