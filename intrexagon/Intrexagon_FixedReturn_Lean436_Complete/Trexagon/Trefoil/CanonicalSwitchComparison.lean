import TrexagonCompat
import Trefoil.CubeOrdinarySwitch
import Trefoil.CurvedRulingSelection

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Metric Tangle OneHole.Extraction.ProofBlocks
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)

theorem canonical_switch_on_chart (ab : a<t) (i : Fin P.index.m)
    (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i)) :
    let u := before P.color (P.color i) i
    let v := after P.color (P.color i) i
    let A := P.surgery i u
    (M.box ∘ chordBand (signedElbowHeight (u i)) = P.boxes.switchBand (P.index.returned i) (u i)) ∧
    (M.box ∘ chordBand (signedElbowHeight (v i)) = P.boxes.switchBand (P.index.returned i) (v i)) ∧
    bandSmoothing (M.box ∘ chordBand (signedElbowHeight (u i))) (P.resolve u) = A ∧
    bandSmoothing (M.box ∘ chordBand (signedElbowHeight (v i))) (P.resolve v) = A ∧
    ((IsUnknot (P.resolve u) → Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (u i)) A)) →
     (IsUnknot (P.resolve v) → Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (v i)) A)) →
     P.switchStatus i) := by
  dsimp only
  let u := before P.color (P.color i) i
  let v := after P.color (P.color i) i
  let j := P.index.returned i
  have matchBand (b : Bool) : M.box ∘ chordBand (signedElbowHeight b) = P.boxes.switchBand j b :=
    funext (M.material b)
  have ua : bandSmoothing (M.box ∘ chordBand (signedElbowHeight (u i))) (P.resolve u) = P.surgery i u := by
    rw [matchBand]; rfl
  have va : bandSmoothing (M.box ∘ chordBand (signedElbowHeight (v i))) (P.resolve v) = P.surgery i u := by
    rw [matchBand]; exact (P.common_surgery_and_recovery ab i).2.2.1.symm
  refine ⟨matchBand _,matchBand _,ua,va,?_⟩
  intro onU onV
  let su (k : Site (K:=K) (a:=a) (d:=t)) := u (P.index.returned.symm k)
  let sv (k : Site (K:=K) (a:=a) (d:=t)) := v (P.index.returned.symm k)
  have uj : su j=u i := by simp [su,j]
  have vj : sv j=v i := by simp [sv,j]
  have flip : su j≠sv j := by
    rw [uj,vj,show u i = P.color i from (path_flip P.color i).1,
      show v i = !P.color i from (path_flip P.color i).2.1]
    cases P.color i <;> decide
  have away (k) (ne : k≠j) : su k=sv k := by
    apply (path_flip P.color i).2.2
    intro eq; exact ne ((P.index.returned.apply_symm_apply k).symm.trans (congrArg P.index.returned eq))
  constructor
  · intro unk
    obtain ⟨sphere⟩ := (physical_sphere_iff_band_sphere ua).mp (onU unk)
    have actual : TransverseBandSphere M.box (signedElbowHeight (su j)) (P.boxes.resolution P.index su) := uj ▸ sphere
    exact (M.switch_from_sphere su sv flip away actual).symm.trans unk
  · intro unk
    obtain ⟨sphere⟩ := (physical_sphere_iff_band_sphere va).mp (onV unk)
    have actual : TransverseBandSphere M.box (signedElbowHeight (sv j)) (P.boxes.resolution P.index sv) := vj ▸ sphere
    exact (M.switch_from_sphere sv su flip.symm (fun k ne => (away k ne).symm) actual).symm.trans unk

theorem canonical_switch_on_physical_bands (ab : a<t) (i : Fin P.index.m) :
    let u := before P.color (P.color i) i
    let v := after P.color (P.color i) i
    let A := P.surgery i u
    ∃ M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i),
      (M.box ∘ chordBand (signedElbowHeight (u i)) = P.boxes.switchBand (P.index.returned i) (u i)) ∧
      (M.box ∘ chordBand (signedElbowHeight (v i)) = P.boxes.switchBand (P.index.returned i) (v i)) ∧
      bandSmoothing (M.box ∘ chordBand (signedElbowHeight (u i))) (P.resolve u) = A ∧
      bandSmoothing (M.box ∘ chordBand (signedElbowHeight (v i))) (P.resolve v) = A ∧
      ((IsUnknot (P.resolve u) → Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (u i)) A)) →
       (IsUnknot (P.resolve v) → Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (v i)) A)) →
       P.switchStatus i) := by
  obtain ⟨M⟩ := P.boxes.ordinary_cube_chart P.index ab P.short P.lower P.upper (P.index.returned i)
  exact ⟨M,P.canonical_switch_on_chart ab i M⟩

theorem canonical_switch_after_split (ab : a<t) (i : Fin P.index.m) :
    let u := before P.color (P.color i) i
    let v := after P.color (P.color i) i
    let A := P.surgery i u
    ∃ M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i),
      (∃ W : Space ≃ₜ Space, ∃ r>0, SeparatedSmoothing W r A) →
      (∀ W : Space ≃ₜ Space, ∀ r>0, SeparatedSmoothing W r A →
        ∀ w, w=u ∨ w=v → IsUnknot (P.resolve w) →
          Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (w i)) A)) →
      P.switchStatus i := by
  obtain ⟨M,_,_,_,_,status⟩ := P.canonical_switch_on_physical_bands ab i
  refine ⟨M,?_⟩
  rintro ⟨W,r,rp,split⟩ spheres
  exact status (spheres W r rp split _ (.inl rfl)) (spheres W r rp split _ (.inr rfl))

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
