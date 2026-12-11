import TrexagonCompat
import Trefoil.RulingLateralJets
import Trefoil.StationaryClassifiedOrder
import Trefoil.StationaryVertexSites
import Trefoil.ClassifiedEventSteps

namespace Trefoil.OneHole.Extraction
open Set Filter Cone
open scoped Topology
open private vertexDet_chord from Trefoil.StationaryVertexSites
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

private theorem ContactRuling.stationary_germs (D : ContactRuling K a t)
    (rank : rulingDet K D.tracking.endpoint a=0) (fixed : FixedFocalHits D.tracking)
    (bend : rulingBend K D.tracking.endpoint a≠0) {c m d : ℝ} (nd : d≠0)
    (vel : deriv (rulingAxis K D.tracking.endpoint) a =
      c • deriv K.curve a+m • (K.curve t-K.curve a)) :
    ∃ F : Space ≃ᵃ[ℝ] Space,
      (∀ x : ℝ, F (edge (K.curve a) (K.curve t) x)=toSpace (x,0,0)) ∧
      (∀ u x, K.curve u=edge (K.curve a) (K.curve t) x →
        ¬FocalCoordinate K D.tracking.endpoint a x →
        Nonempty (LateralHit (affineKnot K F) u x (x-(1+c*x)/d))) ∧
      (∀ u ∈ Icc a (a+1), ∀ x, K.curve u=edge (K.curve a) (K.curve t) x →
        FocalCoordinate K D.tracking.endpoint a x → Nonempty (ApexHit (affineKnot K F) u x)) := by
  obtain ⟨L,axis,tangent,normal⟩ := D.tracking.normal_coordinates bend nd
  let F := focalNormalFrame L (K.curve a)
  let J := affineKnot K F
  have offset (x : ℝ) : edge (K.curve a) (K.curve t) x-K.curve a = x • (K.curve t-K.curve a) := by
    unfold edge; module
  have line (x : ℝ) : F (edge (K.curve a) (K.curve t) x)=toSpace (x,0,0) := by
    rw [show F=focalNormalFrame L (K.curve a) from rfl,focalNormalFrame_apply,offset,map_smul,axis]
    ext j; fin_cases j <;> simp [toSpace,Pi.smul_apply,Matrix.cons_val_two]
  refine ⟨F,line,?_,?_⟩
  · intro u x hit reg
    obtain ⟨P⟩ := D.tracking.hit hit
    obtain ⟨Y,Z,W⟩ := P.lateral_coordinate_jets D.anchor rank vel reg L axis tangent normal
    have nz := mt (D.tracking.focal_iff_velocity_zero D.anchor vel x).mpr reg
    have diff : x-(x-(1+c*x)/d)=(1+c*x)/d := by ring
    apply lateralHit_in_focal_frame K L (K.curve a)
    · rw [hit,offset,map_smul,axis]
      funext j; fin_cases j <;> simp [Pi.smul_apply]
    · rw [diff]; exact div_ne_zero nz nd
    · exact Y
    · exact Z
    · rw [diff,W]; field_simp <;> ring
  · intro u hu x hit focal
    obtain ⟨_,_,nonzero⟩ := fixed u hu x hit focal
    have z : L (deriv K.curve u) 2 ≠ 0 := by
      intro zero
      have plane : deriv K.curve u = L (deriv K.curve u) 0 • (K.curve t-K.curve a) +
          L (deriv K.curve u) 1 • deriv K.curve a := by
        apply L.injective
        rw [map_add,map_smul,map_smul,axis,tangent]
        funext j; fin_cases j <;> simp [Pi.smul_apply,Pi.add_apply,zero]
      apply nonzero
      rw [vertexDet_chord hit,plane,map_add,map_smul,map_smul]
      have repeats (v w : Space) : binormalForm v w v=0 ∧ binormalForm v w w=0 := by
        constructor <;> simp [binormalForm] <;> ring
      rw [(repeats _ _).1,(repeats _ _).2]; simp
    have atX : J.curve u=toSpace (x,0,0) := (congrArg F hit).trans (line x)
    have vertical : deriv J.curve u 2≠0 := by
      change deriv (affineKnot K (focalNormalFrame L (K.curve a))).curve u 2≠0
      rw [(focalNormalFrame_derivatives K L (K.curve a)).1]
      exact mul_ne_zero (by norm_num) z
    refine ⟨apexHit_of_vertical_derivative J u x (deriv J.curve u 2)
      (congrArg (fun q : Space => q 0) atX) (congrArg (fun q : Space => q 1) atX)
      (congrArg (fun q : Space => q 2) atX) ?_ vertical⟩
    exact (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).hasFDerivAt.comp_hasDerivAt u
      (J.analytic u trivial).differentiableAt.hasDerivAt

theorem ContactRuling.stationary_models_of_bend (D : ContactRuling K a t)
    (turn : t∈Ioo a (a+1)) (rank : rulingDet K D.tracking.endpoint a=0)
    (fixed : FixedFocalHits D.tracking) (bend : rulingBend K D.tracking.endpoint a≠0) :
    ProofBlocks.StationarySiteModels K a t := by
  obtain ⟨c,m,vel⟩ := D.tracking.axis_velocity_span D.anchor rank
  have atEnd : K.curve t=edge (K.curve a) (K.curve t) 1 := by simp [edge]
  have atStart : K.curve a=edge (K.curve a) (K.curve t) 0 := by simp [edge]
  have iffZero := D.tracking.focal_iff_velocity_zero D.anchor vel
  rcases D.stationary_retained_alternatives rank fixed turn with absent | ⟨u,p,_,position,hit,focal,_⟩
  · obtain ⟨F,line,lateral,_⟩ := D.stationary_germs rank fixed bend one_ne_zero vel
    let J := affineKnot K F
    have original {s x : ℝ} (atX : J.curve s=toSpace (x,0,0)) :
        K.curve s=edge (K.curve a) (K.curve t) x := F.injective (atX.trans (line x).symm)
    have level (x : ℝ) : curvatureLevel 1 c (-2) x=x-(1+c*x)/1 := by unfold curvatureLevel; ring
    have endReg := absent t ⟨turn.1,le_rfl⟩ 1 ⟨one_pos,le_rfl⟩ atEnd
    obtain ⟨terminal⟩ := lateral t 1 atEnd endReg
    refine .inr (.inr ⟨F,1,c,-2,⟨{
      anchor := ?_, curvature_nonzero := by norm_num, anchor_nonfocal := one_ne_zero,
      terminal_nonfocal := ?_, terminal := ?_, ordinary := ?_, retained_nonfocal := ?_ }⟩⟩)
    · change F (K.curve a)=0
      calc
        _ = toSpace (0,0,0) := by simpa [edge] using! line 0
        _ = 0 := by ext j; fin_cases j <;> simp [toSpace,Matrix.cons_val_two]
    · simpa using! mt (iffZero 1).mpr endReg
    · rwa [level]
    · intro s hs x hx atX
      have physical := original atX
      rw [level]; exact lateral s x physical (absent s ⟨hs.1,hs.2.le⟩ x ⟨hx.1,hx.2.le⟩ physical)
    · rintro s ⟨hs,x,hx,atX⟩
      have coord : J.curve s=toSpace (x,0,0) :=
        atX.trans ((edge_affine_frame F _ _ x).trans (line x))
      have missing := absent s ⟨hs.1,hs.2.le⟩ x ⟨hx.1,hx.2.le⟩ (original coord)
      change 1+c*J.curve s 0≠0
      rw [coord]; exact mt (iffZero x).mpr missing
  · have equation := (iffZero p).mp focal
    have cn : c≠0 := by rintro rfl; norm_num at equation
    obtain ⟨F,line,lateral,apex⟩ := D.stationary_germs rank fixed bend cn vel
    let J := affineKnot K F
    have level (x : ℝ) : x-(1+c*x)/c=p := by field_simp [cn]; linarith
    have ordinary {s x : ℝ} (atX : K.curve s=edge (K.curve a) (K.curve t) x) (ne : x≠p) :
        Nonempty (LateralHit J s x p) := by
      have reg : ¬FocalCoordinate K D.tracking.endpoint a x :=
        fun atFoc => ne (D.tracking.unique_focus D.anchor x p atFoc focal)
      exact level x ▸ lateral s x atX reg
    have original {s x : ℝ} (atX : J.curve s=toSpace (x,0,0)) :
        K.curve s=edge (K.curve a) (K.curve t) x := F.injective (atX.trans (line x).symm)
    have positive : 0<p := position.elim (fun pos => pos.2 ▸ one_pos) (fun pos => pos.2.1)
    obtain ⟨anchor⟩ := ordinary atStart positive.ne
    rcases position with ⟨rfl,rfl⟩ | ⟨time,inside⟩
    · obtain ⟨vertex⟩ := apex u ⟨turn.1.le,turn.2.le⟩ 1 hit focal
      exact .inl ⟨F,⟨⟨1,one_pos,anchor,vertex,fun _ _ _ hx atX =>
        ordinary (original atX) hx.2.ne⟩⟩⟩
    · obtain ⟨vertex⟩ := apex u ⟨time.1.1.le,time.1.2.le.trans turn.2.le⟩ p hit focal
      obtain ⟨terminal⟩ := ordinary atEnd inside.2.ne'
      exact .inr (.inl ⟨F,u,⟨⟨1,p,inside,time.1,anchor,terminal,vertex,fun _ _ _ _ ne atX =>
        ordinary (original atX) ne⟩⟩⟩)

end
end Trefoil.OneHole.Extraction
