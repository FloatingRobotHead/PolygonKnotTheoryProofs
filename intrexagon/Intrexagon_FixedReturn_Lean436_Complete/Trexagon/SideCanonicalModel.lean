import TrexagonCompat
import SideRegularDiagram
import EmbeddedHexagonMotion

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set Shape
noncomputable section
set_option maxHeartbeats 800000

noncomputable def vertices (g : Shape) (q h : ℝ) : Fin 6 → Space :=
  ![!₂[-g.a,0,0],!₂[g.u,g.v,1],!₂[g.s,g.v,-q],!₂[0,-g.b,0],!₂[0,1,0],!₂[1,0,-h]]

private theorem coordinates (g : Shape) (q h : ℝ) (i : Fin 6) (t : Ico (0:ℝ) 1) :
    let p := polygonMap (vertices g q h) (i,t)
    (p 0,p 1)=strand g i t ∧ p 2=height q h i t := by
  fin_cases i <;> simp [polygonMap,vertices,edge,strand,height,Fin.isValue,PiLp.add_apply,PiLp.smul_apply] <;>
    first | rfl | constructor <;> first | rfl | ring

theorem model_embedded (g : Shape) {q h : ℝ} (qp : 0<q) (hh : h∈Ioo 0 ((1-g.dTime)*q)) :
    Function.Injective (polygonMap (vertices g q h)) := by
  let p := polygonMap (vertices g q h)
  have ordered {i j : Fin 6} (ij : i<j) (t r : Ico (0:ℝ) 1) : p (i,t)≠p (j,r) := by
    intro eq
    obtain ⟨xy,z⟩ := coordinates g q h i t
    obtain ⟨xy',z'⟩ := coordinates g q h j r
    have e := xy.symm.trans ((congrArg (fun w : Space => (w 0,w 1)) eq).trans xy')
    have ez := z.symm.trans ((congrArg (fun w : Space => w 2) eq).trans z')
    obtain ⟨c,d,o⟩ := alternating_heights g qp hh
    rcases (crossings_iff g ij t.property r.property).mp e with ⟨rfl,rfl,t',r'⟩|⟨rfl,rfl,t',r'⟩|⟨rfl,rfl,t',r'⟩
    · rw [t',r'] at ez; exact c.ne' ez
    · rw [t',r'] at ez; exact d.ne ez
    · rw [t',r'] at ez; exact o.ne' ez
  rintro ⟨i,t⟩ ⟨j,r⟩ eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (ordered lt t r eq).elim
  · refine Prod.ext rfl (Subtype.ext ?_)
    apply strand_injective g i
    exact (coordinates g q h i t).1.symm.trans
      ((congrArg (fun w : Space => (w 0,w 1)) eq).trans (coordinates g q h i r).1)
  · exact (ordered gt r t eq.symm).elim

noncomputable def standardShape : Shape := ⟨1,1,1/4,1/2,1/4,by norm_num,by norm_num,by norm_num,
  by norm_num,by norm_num,by norm_num⟩

noncomputable def standardVertices := vertices standardShape 1 (1/4)

private noncomputable def blend (t : Time) (x y : ℝ) := (1-(t:ℝ))*x+t*y

private theorem blend_pos (t : Time) {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<blend t x y :=
  convex_Ioi (0:ℝ) hx hy (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

private noncomputable def toStandard (g : Shape) (t : Time) : Shape where
  a := blend t g.a 1
  b := blend t g.b 1
  u := blend t g.u (1/4)
  s := blend t g.s (1/2)
  v := blend t g.v (1/4)
  ha := blend_pos t g.ha (by norm_num)
  hb := blend_pos t g.hb (by norm_num)
  hu := blend_pos t g.hu (by norm_num)
  hv := blend_pos t g.hv (by norm_num)
  hus := by have p := blend_pos t (sub_pos.mpr g.hus) (show 0<(1:ℝ)/2-1/4 by norm_num)
            unfold blend at *; linarith only [p]
  inside := by have p := blend_pos t (sub_pos.mpr g.inside) (show 0<1-((1:ℝ)/2+1/4) by norm_num)
               unfold blend at *; linarith only [p]

private theorem continuous_xyz (x y z : Time → ℝ) (hx : Continuous x)
    (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t => (!₂[x t,y t,z t] : Space)) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi; intro i; fin_cases i <;> assumption

theorem isotopic_standard (g : Shape) {q h : ℝ} (qp : 0<q) (hh : h∈Ioo 0 ((1-g.dTime)*q)) :
    AmbientIsotopic (range (polygonMap (vertices g q h))) (range (polygonMap standardVertices)) := by
  let scale (G : Shape) (Q : ℝ) := (1-G.dTime)*Q
  have pos (G : Shape) {Q : ℝ} (p : 0<Q) : 0<scale G Q := mul_pos (sub_pos.mpr (visit_order G).2.1.2) p
  let ρ := h/scale g q
  have rhoP : 0<ρ := div_pos hh.1 (pos g qp)
  have rhoL : ρ<1 := (div_lt_one (pos g qp)).mpr hh.2
  let Q (t : Time) := blend t q 1
  let H (t : Time) := blend t ρ (5/16)*scale (toStandard g t) (Q t)
  let path (t : Time) := vertices (toStandard g t) (Q t) (H t)
  have qp' (t : Time) : 0<Q t := blend_pos t qp (by norm_num)
  have emb (t : Time) : Function.Injective (polygonMap (path t)) := by
    apply model_embedded _ (qp' t)
    have z := pos (toStandard g t) (qp' t)
    have lo := blend_pos t rhoP (show 0<(5:ℝ)/16 by norm_num)
    have hi : blend t ρ (5/16)<1 := convex_Iio (1:ℝ) rhoL (show (5:ℝ)/16 < 1 by norm_num)
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
    exact ⟨mul_pos lo z,by change blend t ρ (5/16)*scale _ _ <scale _ _; nlinarith only [mul_pos (sub_pos.mpr hi) z]⟩
  have cc : Continuous path := by
    have den (t : Time) : (toStandard g t).v+(toStandard g t).b≠0 :=
      (add_pos (toStandard g t).hv (toStandard g t).hb).ne'
    apply continuous_pi; intro i
    fin_cases i <;> dsimp [path,vertices] <;> apply continuous_xyz <;>
      (try dsimp only [H,Q,scale,dTime,toStandard,blend]) <;> fun_prop (disch := exact den)
  have start : path 0=vertices g q h := by
    have cancel : ρ*((1-g.v/(g.v+g.b))*q)=h := div_mul_cancel₀ h (pos g qp).ne'
    funext i; fin_cases i <;> simp [path,Q,H,toStandard,vertices,blend,scale,dTime,cancel]
  have stop : path 1=standardVertices := by
    funext i; fin_cases i <;> norm_num [path,standardVertices,standardShape,H,Q,toStandard,vertices,scale,dTime,blend]
  simpa only [start,stop] using! embedded_hexagon_path path cc emb

end
end Trefoil.OneHole.Extraction.SideDiagram
