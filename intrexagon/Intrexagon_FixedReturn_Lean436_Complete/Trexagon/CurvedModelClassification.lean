import TrexagonCompat
import CurvedModelSource
import CurvedModelFrame
import CurvedChamber

namespace Trefoil.OneHole.Extraction.CurvedModel
open Set SideDiagram
noncomputable section

theorem ambient_image (E : Space ≃ₜ Space) {S U : Set Space} (iso : AmbientIsotopic S U) :
    AmbientIsotopic (E '' S) (E '' U) := by
  obtain ⟨H,cf,ci,start,stop⟩ := iso
  let J (t : Time) := (E.symm.trans (H t)).trans E
  have forward : Continuous (fun p : Time × Space => J p.1 p.2) :=
    E.continuous.comp (cf.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  have backward : Continuous (fun p : Time × Space => (J p.1).symm p.2) :=
    E.continuous.comp (ci.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  refine ⟨J,forward,backward,?_,?_⟩
  · intro x; change E (H _ (E.symm x))=x; rw [start,E.apply_symm_apply]
  · rw [←stop,image_image,image_image]
    apply image_congr; intro x _
    change E (H _ (E.symm (E x)))=E (H _ x)
    rw [E.symm_apply_apply]

theorem affine_polygon_range (F : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    F '' range (polygonMap v) = range (polygonMap (F ∘ v)) := by
  rw [←range_comp]; apply congrArg range; funext e
  obtain ⟨i,s⟩ := e
  simpa only [Function.comp_apply,polygonMap,edge,AffineMap.lineMap_apply_module] using!
    F.apply_lineMap (v i) (v (i+1)) s.val

theorem target_from_affine_standard {S : Set Space} (T : Space ≃ᵃ[ℝ] Space)
    (h : AmbientIsotopic S (T '' range (polygonMap standardVertices)))
    (standard : ∃ n, AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil n)) :
    ∃ m, AmbientIsotopic S (torusTrefoil m) := by
  have emb := model_embedded standardShape (q:=1) (h:=1/4) (by norm_num)
    (by norm_num [standardShape,Shape.dTime])
  obtain ⟨m,aff⟩ := AffineHexagon.affine_image_type T standardVertices emb
  obtain ⟨n,iso⟩ := standard
  have mir := ambient_image (AffineHexagon.mirrorHomeomorph m) iso
  change AmbientIsotopic (AffineHexagon.mirrorPoint m '' _) (AffineHexagon.mirrorPoint m '' torusTrefoil n) at mir
  rw [AffineHexagon.mirror_torus] at mir
  exact ⟨_,(h.trans aff).trans mir⟩

private noncomputable def chamberParams {A E L R F B : Space} (g : Chamber A E L R F B) : CurvedChamber.Params :=
  ⟨g.r,g.s,g.t,g.l,g.q,g.u⟩

private theorem valid_params {A E L R F B : Space} (g : Chamber A E L R F B) :
    CurvedChamber.Valid (chamberParams g) :=
  ⟨g.r_pos,g.s_pos,g.t_pos,g.l_pos,g.q_pos,g.u_pos,g.cross_order,g.height_order,g.esum,g.lsum⟩

private theorem params_vertices {A E L R F B : Space} (g : Chamber A E L R F B) :
    CurvedChamber.vertices (chamberParams g)=normalizedVertices g := by
  funext i; fin_cases i <;> rfl

theorem curved_model_of_piercing {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5<t 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ T : Space ≃ᵃ[ℝ] Space, AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (T '' range (polygonMap standardVertices)) := by
  obtain ⟨t,ord,span,emb,E,F,B',⟨g⟩,ind,iso⟩ := curved_chamber_of_piercing pair G ha hr hb curved
  obtain ⟨J,hj⟩ := chamber_frame g ind
  obtain ⟨U,hu⟩ := chamber_frame standardChamber standardFrame_independent
  have normIso := CurvedChamber.chamber_isotopic (valid_params g) (valid_params standardChamber)
  change AmbientIsotopic (range (polygonMap (CurvedChamber.vertices _)))
    (range (polygonMap (CurvedChamber.vertices _))) at normIso
  rw [params_vertices,params_vertices] at normIso
  have world := ambient_image J.toHomeomorphOfFiniteDimensional normIso
  change AmbientIsotopic (J '' _) (J '' _) at world
  rw [affine_polygon_range,hj] at world
  have shift : U ∘ normalizedVertices standardChamber = fun i : Fin 6 => standardVertices (i+1) := by
    rw [hu]; funext i; fin_cases i <;> rfl
  have unit : U '' range (polygonMap (normalizedVertices standardChamber))=range (polygonMap standardVertices) := by
    rw [affine_polygon_range,shift,polygon_range_rotate]
  let T := U.symm.trans J
  have eq : T '' range (polygonMap standardVertices)=J '' range (polygonMap (normalizedVertices standardChamber)) := by
    rw [←unit,image_image]
    apply image_congr; intro x _
    change J (U.symm (U x))=J x
    rw [U.symm_apply_apply]
  exact ⟨t,ord,span,emb,T,eq.symm ▸ (iso.trans world)⟩

theorem curved_source_isotopic_standard {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5<t 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ T : Space ≃ᵃ[ℝ] Space, AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (T '' range (polygonMap standardVertices)) :=
  curved_model_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb curved

theorem curved_target_of_piercing {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b)
    (standard : ∃ n, AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil n)) :
    HasTrefoilHexagon K := by
  obtain ⟨t,ord,span,emb,T,motion⟩ := curved_model_of_piercing pair G ha hr hb curved
  obtain ⟨m,trefoil⟩ := target_from_affine_standard T motion standard
  exact hexagon_of_cyclic_source_order K t ord span emb m trefoil

theorem curved_standard_suffices {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b)
    (standard : ∃ n, AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil n)) :
    HasTrefoilHexagon K :=
  curved_target_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb curved standard

end
end Trefoil.OneHole.Extraction.CurvedModel
