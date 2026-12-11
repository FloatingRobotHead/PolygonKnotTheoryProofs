import TrexagonCompat
import RulingTemplateCoordinates
import CurvedModelClassification
import StandardTorusIdentification

namespace Trefoil.Nondevelopable
open Set OneHole.Extraction OneHole.Extraction.CurvedModel OneHole.Extraction.SideDiagram
noncomputable section

private noncomputable def params {A E L R F B : Space} (g : Chamber A E L R F B) : CurvedChamber.Params :=
  ⟨g.r,g.s,g.t,g.l,g.q,g.u⟩

private theorem valid {A E L R F B : Space} (g : Chamber A E L R F B) :
    CurvedChamber.Valid (params g) :=
  ⟨g.r_pos,g.s_pos,g.t_pos,g.l_pos,g.q_pos,g.u_pos,g.cross_order,g.height_order,g.esum,g.lsum⟩

private theorem normVerts {A E L R F B : Space} (g : Chamber A E L R F B) :
    CurvedChamber.vertices (params g) = normalizedVertices g := by
  funext i; fin_cases i <;> rfl

private theorem affine_map_point (J : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) (z) :
    polygonMap (J ∘ v) z = J (polygonMap v z) := by
  obtain ⟨i,t⟩ := z
  simpa only [polygonMap, edge, Function.comp_apply, AffineMap.lineMap_apply_module]
    using! (J.apply_lineMap (v i) (v (i+1)) t.val).symm

theorem chamber_trefoil {A E L R F B : Space} (g : Chamber A E L R F B)
    (ind : LinearIndependent ℝ ![A-B,R-B,F-B]) :
    let v : Fin 6 → Space := ![A,E,L,R,F,B]
    Function.Injective (polygonMap v) ∧
      ∃ m, AmbientIsotopic (range (polygonMap v)) (torusTrefoil m) := by
  dsimp only
  obtain ⟨J,hj⟩ := chamber_frame g ind
  obtain ⟨U,hu⟩ := chamber_frame standardChamber standardFrame_independent
  have normIso := CurvedChamber.chamber_isotopic (valid g) (valid standardChamber)
  change AmbientIsotopic (range (polygonMap (CurvedChamber.vertices _)))
    (range (polygonMap (CurvedChamber.vertices _))) at normIso
  rw [normVerts,normVerts] at normIso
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
    exact congrArg J (U.symm_apply_apply x)
  refine ⟨?_,target_from_affine_standard T (eq.symm ▸ world) standard_torus_identification⟩
  have he := (CurvedChamber.chamber_gp (params g) (valid g)).embedded
  change Function.Injective (polygonMap (CurvedChamber.vertices (params g))) at he
  rw [normVerts] at he
  rw [←hj]
  intro x y hit
  exact he (J.injective ((affine_map_point J _ x).symm.trans (hit.trans (affine_map_point J _ y))))

theorem template_trefoil {b k : ℝ} (hb : b ∈ Ioo 0 1) (hk : 0 < k) :
    Function.Injective (polygonMap (template b k)) ∧
    ∃ m, AmbientIsotopic (range (polygonMap (template b k))) (torusTrefoil m) := by
  let v := template b k
  have ind : LinearIndependent ℝ ![v 3-v 2,v 0-v 2,v 1-v 2] := by
    apply Fintype.linearIndependent_iff.mpr
    intro c e i
    simp only [Fin.sum_univ_three] at e
    have xyz (j : Fin 3) := congrArg (fun x : Space => x j) e
    have x := xyz 0
    have y := xyz 1
    have z := xyz 2
    change c 0*(b-1)+c 1*(0-1)+c 2*(1-1)=0 at x
    change c 0*(0-1)+c 1*(0-1)+c 2*(-1-1)=0 at y
    change c 0*(-1-0)+c 1*(0-0)+c 2*(0-0)=0 at z
    have a : c 0=0 := by linarith only [z]
    have b' : c 1=0 := by rw [a] at x; linarith only [x]
    have c' : c 2=0 := by rw [a,b'] at y; linarith only [y]
    fin_cases i
    · exact a
    · exact b'
    · exact c'
  have wh := chamber_trefoil (templateChamber b k hb hk) ind
  have rot : (![v 3,v 4,v 5,v 0,v 1,v 2] : Fin 6 → Space) = fun i => v (i+3) := by funext i; fin_cases i <;> rfl
  change Function.Injective (polygonMap (![v 3,v 4,v 5,v 0,v 1,v 2])) ∧ _ at wh
  rw [rot] at wh
  obtain ⟨emb,m,iso⟩ := wh
  refine ⟨?_,m,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ eq
    have back (p : Fin 6) (u : Ico (0:ℝ) 1) :
        polygonMap (fun l => v (l+3)) (p-3,u) = polygonMap v (p,u) := by
      fin_cases p <;> rfl
    have h := emb ((back i s).trans (eq.trans (back j t).symm))
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext (by simpa using! congrArg (fun x : Fin 6 => x+3) h1) h2
  · simpa only [polygon_range_rotate] using! iso

end
end Trefoil.Nondevelopable
