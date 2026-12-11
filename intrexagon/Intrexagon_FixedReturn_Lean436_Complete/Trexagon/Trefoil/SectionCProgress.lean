import TrexagonCompat
import Trefoil.PrivateLinkCompletion
import Trefoil.PrivateMarkedEventSlices
import Trefoil.PrivateCapSlide

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing Tangle Topology
open OneHole.Extraction.ProofBlocks
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}

theorem PreparedPrivate.status_of_fit {j : Fin P.index.m} {m : P.RoomMargin} {z : Marks}
    (A : PreparedPrivate j z m) (B : SplitResolutionSpanningSpheres) (ab : a<t)
    (guard : Guard m) (fit : A.FitsSurgery guard) : P.switchStatus j := by
  obtain ⟨W,r,rp,ins,out⟩ := A.protection
  obtain ⟨H,f,g,ef,eg,link,early,late,near⟩ := A.local_labels_of_fit guard ab fit
  have both := m.splits_from_labels ab j z ins out H f g ef eg link early late near
  exact canonical_status_of_one_split B P ab j ⟨_,r,rp,both.1⟩

theorem status_paths_of_prepared_fits {i : ℝ} (B : SplitResolutionSpanningSpheres)
    (loss : LossAtAllScales K a t i) (m : P.RoomMargin) (guard : Guard m)
    (fits : ∀ j : Fin P.index.m, ∃ (z : Marks) (A : PreparedPrivate j z m), A.FitsSurgery guard) :
    NondevelopableStatusPaths K a t := by
  have ab := loss.in_source_turn.1
  have labels := compatible_private_labels_of_fits m ab guard fits
  exact P.status_paths_of_switches loss (fun j =>
    canonical_status_of_one_split B P ab j (P.split_of_compatible_labels labels j))

end
end Trefoil.Nondevelopable.WallData.ProtectedCube

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Nondevelopable Chunk9 Topology
open Nondevelopable.WallData.ProtectedCube
open scoped Topology
noncomputable section

theorem classified_private_cap_disks {K : AnalyticKnot} {a t i : ℝ}
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t) (P : F.ProtectedCube) (m : P.RoomMargin) (_ : Guard m),
      ∀ j : Fin P.index.m, ∃ᶠ z : Marks in 𝓝 ((a,P.site j),(P.site j,t)),
        ∃ (_ : PreparedPrivate j z m) (C : P.CapData j z) (disk : Bool → capTriangle → Space),
          (∀ b, IsEmbedding (disk b)) ∧ (∀ b (v u : Time),
            disk b (triangleMark (v,u)) = CapData.fiber (P:=P) (i:=j) (z:=z) b (C.level b v) u) ∧
          Disjoint (range (disk false)) (range (disk true)) := by
  obtain ⟨D,rank,_⟩ := nondevelopable_data facts
  obtain ⟨F,_,_⟩ := D.nondevelopable_wallData sel.anchor sel.loss.in_source_turn.2 rank
  obtain ⟨P,m,many⟩ := prepared_links_with_active_caps F kn nh
  obtain ⟨guard⟩ := room_guard m
  refine ⟨F,P,m,guard,fun j => (many j).mono ?_⟩
  rintro z ⟨⟨A⟩,⟨C⟩⟩
  obtain ⟨disk,emb,trace,apart⟩ := C.embedded_cap_disks A.plane A.cut
  exact ⟨A,C,disk,emb,trace,apart⟩

theorem classified_changing_site_without_fit {K : AnalyticKnot} {a t i : ℝ}
    (B : SplitResolutionSpanningSpheres) (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t) (P : F.ProtectedCube) (m : P.RoomMargin) (guard : Guard m) (j : Fin P.index.m),
      ¬P.switchStatus j ∧ (∀ z (A : PreparedPrivate j z m), ¬A.FitsSurgery guard) ∧
      ∃ᶠ z : Marks in 𝓝 ((a,P.site j),(P.site j,t)),
        ∃ (_ : PreparedPrivate j z m) (C : P.CapData j z) (disk : Bool → capTriangle → Space),
          (∀ b, IsEmbedding (disk b)) ∧ (∀ b (v u : Time),
            disk b (triangleMark (v,u)) = CapData.fiber (P:=P) (i:=j) (z:=z) b (C.level b v) u) ∧
          Disjoint (range (disk false)) (range (disk true)) := by
  obtain ⟨F,P,m,guard,many⟩ := classified_private_cap_disks kn nh sel facts
  obtain ⟨j,changes⟩ := P.exists_changing_switch sel.loss
  exact ⟨F,P,m,guard,j,changes,fun _ A fit => changes (A.status_of_fit B sel.loss.in_source_turn.1 guard fit),many j⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
