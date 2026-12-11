import TrexagonCompat
import RulingSourceSamples
import NondevelopableTemplate
import CyclicSourceOrder
import Trefoil.Normalize

namespace Trefoil.Nondevelopable
open Set Filter OneHole.Extraction.CurvedModel
open scoped Topology
noncomputable section

private noncomputable def zoom (r : ℝ) : Magnification where
  scale := ![1,if 0 < r then r⁻¹ else 1,if 0 < r then r⁻¹ else 1]
  positive := by intro j; fin_cases j <;> simp <;> split_ifs <;> positivity
  offset := 0
  shear := 0

private theorem sample_limit (f : ℝ → Space) {p step x : ℝ} {v : Space}
    (pos : f p = !₂[x,0,0]) (der : HasDerivAt f v p) :
    Tendsto (fun r : ℝ => (zoom r).map (f (p+step*r))) (𝓝[>] 0)
      (𝓝 (!₂[x,step*(v 1),step*(v 2)] : Space)) := by
  apply (raw_sample_limit f (step:=step) pos der).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  ext j; fin_cases j <;> simp [rawZoom,zoom,Magnification.map,show 0<r from hr]

private theorem affine_trefoil (J : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space)
    (emb : Function.Injective (polygonMap v)) {m : Bool}
    (tor : AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)) :
    ∃ h, AmbientIsotopic (range (polygonMap (J ∘ v))) (torusTrefoil h) := by
  obtain ⟨s,iso⟩ := AffineHexagon.affine_image_type J v emb
  have mir := ambient_image (AffineHexagon.mirrorHomeomorph s) tor
  change AmbientIsotopic (AffineHexagon.mirrorPoint s '' _) (AffineHexagon.mirrorPoint s '' _) at mir
  rw [AffineHexagon.mirror_torus] at mir
  exact ⟨_,(affine_polygon_range J v) ▸ iso.trans mir⟩

theorem trefoil_of_quadrant_frame (K : AnalyticKnot) (J : Space ≃ᵃ[ℝ] Space)
    {a c b d x k wc wb wd : ℝ}
    (ac : a<c) (cb : c<b) (bd : b<d) (span : d<a+1)
    (hx : x ∈ Ioo 0 1) (hk : 0<k) (hc : 0<wc) (hb : 0<wb)
    (A : J (K.curve a)=!₂[0,0,0]) (C : J (K.curve c)=!₂[1,0,0])
    (B : J (K.curve b)=!₂[x,0,0]) (D : J (K.curve d)=!₂[1+2*k,0,0])
    {vC vB vD : Space}
    (derC : HasDerivAt (J ∘ K.curve) vC c) (derB : HasDerivAt (J ∘ K.curve) vB b)
    (derD : HasDerivAt (J ∘ K.curve) vD d)
    (cy : wc*vC 1=1) (cz : vC 2=0) (by' : vB 1=0) (bz : wb*vB 2=1)
    (dy : wd*vD 1=k) (dz : wd*vD 2= -k) : HasTrefoilHexagon K := by
  let f := J ∘ K.curve
  let times (r : ℝ) : Fin 6 → ℝ := ![a,c-wc*r,c+wc*r,b-wb*r,b+wb*r,d+wd*r]
  have conv : Tendsto (fun r : ℝ => (zoom r).map ∘ f ∘ times r) (𝓝[>] 0) (𝓝 (template x k)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · have eq : ∀ r, (zoom r).map (J (K.curve a)) = !₂[0,0,0] := by
        intro r; rw [A]; ext j; fin_cases j <;> simp [zoom,Magnification.map]
      exact (tendsto_const_nhds (x := (!₂[0,0,0] : Space))).congr (fun r => (eq r).symm)
    · simpa [times,template,f,Function.comp_def,neg_mul,cy,cz,sub_eq_add_neg] using!
        (sample_limit f (step := -wc) C derC)
    · simpa [times,template,f,Function.comp_def,cy,cz] using! (sample_limit f (step := wc) C derC)
    · simpa [times,template,f,Function.comp_def,neg_mul,by',bz,sub_eq_add_neg] using!
        (sample_limit f (step := -wb) B derB)
    · simpa [times,template,f,Function.comp_def,by',bz] using! (sample_limit f (step := wb) B derB)
    · simpa [times,template,f,Function.comp_def,dy,dz] using! (sample_limit f (step := wd) D derD)
  have ordered : ∀ᶠ r in 𝓝[>] (0:ℝ), StrictMono (times r) ∧ times r 5 < times r 0+1 :=
    sampleTimes_order ac cb bd span hc hb
  obtain ⟨emb,m,model⟩ := template_trefoil hx hk
  obtain ⟨r,⟨ord,width⟩,he,iso⟩ := (ordered.and (conv.eventually (embedded_hexagon_stable _ emb))).exists
  let v := f ∘ times r
  have he' : Function.Injective (polygonMap v) := by
    intro p q eq
    apply he
    exact ((zoom r).map_polygon v p).symm.trans ((congrArg _ eq).trans ((zoom r).map_polygon v q))
  have heSrc : Function.Injective (polygonMap (K.curve ∘ times r)) := by
    intro p q eq
    apply he'
    have map_point (z : Fin 6 × Ico (0:ℝ) 1) :
        polygonMap v z = J (polygonMap (K.curve ∘ times r) z) := by
      obtain ⟨i,s⟩ := z
      simpa only [v,f,polygonMap,edge,Function.comp_apply,AffineMap.lineMap_apply_module]
        using! (J.apply_lineMap (K.curve (times r i)) (K.curve (times r (i+1))) s.val).symm
    exact (map_point p).trans ((congrArg J eq).trans (map_point q).symm)
  obtain ⟨hand,typed⟩ := affine_trefoil J.symm v he' (((zoom r).polygon_transport v).trans (iso.symm.trans model))
  have back : J.symm ∘ v = K.curve ∘ times r := by funext i; exact J.symm_apply_apply _
  rw [back] at typed
  exact hexagon_of_cyclic_source_order K _ ord width heSrc hand typed

end
end Trefoil.Nondevelopable
