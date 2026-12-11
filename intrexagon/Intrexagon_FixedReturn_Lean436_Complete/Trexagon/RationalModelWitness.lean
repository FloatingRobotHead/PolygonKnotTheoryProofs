import TrexagonCompat
import CurvedModelClassification
import CompletedPlaneSelection

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

theorem nonplanar_of_cutGeometry {K : AnalyticKnot} {a l r b : ℝ}
    (quad : CutGeometry K a l r b) : ¬LiesInPlane K := by
  obtain ⟨_,_,_,_,_,⟨j,_,ind⟩,_⟩ := quad
  rintro ⟨N,ne,plane⟩
  let v : Fin 3 → Space := ![deriv K.curve j,K.curve r-K.curve l,K.curve b-K.curve a]
  have equal : (fun s => N (K.curve s)) = fun _ : ℝ => N (K.curve 0) := funext plane
  have hd := (N.hasFDerivAt.comp_hasDerivAt j (K.analytic j trivial).differentiableAt.hasDerivAt).deriv
  change deriv (fun s => N (K.curve s)) j = N (deriv K.curve j) at hd
  rw [equal,deriv_const] at hd
  have vanish (i : Fin 3) : N (v i)=0 := by
    fin_cases i
    · exact hd.symm
    · change N (K.curve r-K.curve l)=0; rw [map_sub,plane r,plane l,sub_self]
    · change N (K.curve b-K.curve a)=0; rw [map_sub,plane b,plane a,sub_self]
  have ker : Submodule.span ℝ (range v) ≤ LinearMap.ker N.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact vanish i)
  have full : Submodule.span ℝ (range v)=⊤ := ind.span_eq_top_of_card_eq_finrank
    (by simp [finrank_euclideanSpace_fin])
  rw [full] at ker
  exact ne (ContinuousLinearMap.ext (fun x => ker (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ Space))))

theorem inscribed_model_of_nonsplit_quad {K : AnalyticKnot} {a l r b : ℝ}
    (quad : NonsplitQuad K a l r b) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5 < t 0 + 1 ∧
      Function.Injective (polygonMap (K.curve ∘ t)) ∧ ∃ m : Bool,
      AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (AffineHexagon.mirrorPoint m '' range (polygonMap SideDiagram.standardVertices)) := by
  have np := nonplanar_of_cutGeometry (cutGeometry_of_nonsplit quad)
  have stable := Metric.eventually_nhds_iff.mp (nearby_good_hits_are_nonsplit np quad)
  let mark : PlaneMarks := ![a,l,r,b]
  obtain ⟨_,_,_,_,⟨v,hv,w,hw,meet⟩,⟨u,mem,ind⟩,_⟩ := quad
  obtain ⟨j,hj⟩ : ∃ i : Fin 4, mark i=u := by
    rcases mem with e|e|e|e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e.symm⟩
    · exact ⟨3,(show u=b from e).symm⟩
  have independent : LinearIndependent ℝ ![deriv K.curve (mark j),
      K.curve (mark 2)-K.curve (mark 1),K.curve (mark 3)-K.curve (mark 0)] := by
    simpa only [hj] using! ind
  obtain ⟨δ,dpos,st⟩ := stable
  obtain ⟨G,s,_,near⟩ := good_plane_near_marks np mark j hv hw meet independent dpos
  have ds (i : Fin 4) : dist (s i) (mark i)<δ := by rw [Real.dist_eq]; exact (near i).1
  have close : dist ((s 0,s 1),(s 2,s 3)) ((a,l),(r,b)) < δ :=
    max_lt (max_lt (ds 0) (ds 1)) (max_lt (ds 2) (ds 3))
  have pair := st close G (near 0).2 (near 1).2 (near 2).2 (near 3).2
  obtain ⟨P,⟨x,hx,y,hy,pl,pa⟩,side|curve⟩ :=
    disk_piercing_of_good_cut np pair G (near 0).2 (near 2).2 (near 3).2
  · exact SideDiagram.side_source_mirror_standard np pair G (near 0).2 (near 2).2 (near 3).2 hx hy pl pa side
  · obtain ⟨t,ord,span,emb,T,iso⟩ := CurvedModel.curved_source_isotopic_standard
      np pair G (near 0).2 (near 2).2 (near 3).2 curve
    have regular := SideDiagram.model_embedded SideDiagram.standardShape (q:=1) (h:=1/4)
      (by norm_num) (by norm_num [SideDiagram.standardShape,SideDiagram.Shape.dTime])
    obtain ⟨m,mir⟩ := AffineHexagon.affine_image_type T SideDiagram.standardVertices regular
    exact ⟨t,ord,span,emb,m,iso.trans mir⟩

end Trefoil.OneHole.Extraction
