import TrexagonCompat
import Trefoil.SpectatorTrackClearance

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section

noncomputable def secantAtHeight (f : ℝ → Space) (F : Space →L[ℝ] ℝ) (l r u : ℝ) : Space :=
  edge (f l) (f r) ((F (f u)-F (f l))/(F (f r)-F (f l)))

private theorem height_on_fiber (f : ℝ → Space) (F : Space →L[ℝ] ℝ) {l r : ℝ}
    (gap : F (f l)<F (f r)) (u v : ℝ) :
    F (edge (f u) (secantAtHeight f F l r u) v)=F (f u) := by
  simp only [edge,secantAtHeight,map_add,map_smul,smul_eq_mul]
  field_simp [(sub_pos.mpr gap).ne']
  <;> ring

theorem track_clear_iff_return_section (f : ℝ → Space) (F : Space →L[ℝ] ℝ) {l r : ℝ}
    (lr : l<r) (mono : StrictMonoOn (F ∘ f) (Icc l r)) (A B : Space) (flat : F B=F A) :
    {u∈Icc l r | F (f u)=F A}.Subsingleton ∧
    (Disjoint (Cap.graphChordTrack f F l r) (edge A B '' Icc 0 1) ↔
      ∀ u∈Icc l r, F (f u)=F A →
        Disjoint (edge (f u) (secantAtHeight f F l r u) '' Icc 0 1) (edge A B '' Icc 0 1)) := by
  have gap := mono (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  refine ⟨fun _ h _ k => mono.injOn h.1 k.1 (h.2.trans k.2.symm),?_,?_⟩
  · intro clear u hu _
    exact clear.mono_left (by rintro _ ⟨v,hv,rfl⟩; exact ⟨(u,v),⟨hu,hv⟩,rfl⟩)
  · intro sectionClear
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ ⟨w,hw,eq⟩
    have constant : F (edge A B w)=F A := by simp [edge,flat]; ring
    have h := (height_on_fiber f F gap u v).symm.trans ((congrArg F eq).symm.trans constant)
    exact Set.disjoint_left.mp (sectionClear u hu h)
      (mem_image_of_mem _ hv) ⟨w,hw,eq⟩

noncomputable def SameSideAtReturn (f : ℝ → Space) (F : Space →L[ℝ] ℝ) (l r : ℝ) (A B : Space) : Prop :=
  ∀ u∈Icc l r, F (f u)=F A → ∃ N : Space →L[ℝ] ℝ, N B=N A ∧
    N A<N (f u) ∧ N A<N (secantAtHeight f F l r u)

theorem track_clear_of_same_side (f : ℝ → Space) (F : Space →L[ℝ] ℝ) {l r : ℝ}
    (lr : l<r) (mono : StrictMonoOn (F ∘ f) (Icc l r)) (A B : Space) (flat : F B=F A)
    (side : SameSideAtReturn f F l r A B) :
    Disjoint (Cap.graphChordTrack f F l r) (edge A B '' Icc 0 1) := by
  apply (track_clear_iff_return_section f F lr mono A B flat).2.mpr
  intro u hu height
  obtain ⟨N,level,h₀,h₁⟩ := side u hu height
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨w,_,eq⟩
  have h := congrArg N eq
  simp only [edge,map_add,map_smul,smul_eq_mul,level] at h
  have strict := lt_min h₀ h₁
  have left := mul_le_mul_of_nonneg_left (min_le_left (N (f u)) (N (secantAtHeight f F l r u))) (sub_nonneg.mpr hv.2)
  have right := mul_le_mul_of_nonneg_left (min_le_right (N (f u)) (N (secantAtHeight f F l r u))) hv.1
  nlinarith only [left,right,strict,h]

theorem marked_source_cut_of_spectator_sides (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1) :
    ∃ F : ℝ → ℝ → Space →L[ℝ] ℝ,
      (∀ j, LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve j] →
        F t j (deriv K.curve j)=1 ∧ ∀ b, F b j (K.curve b)=F b j (K.curve a)) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
        Slide.SourceFan K E.a E.b → ∃ C : MarkedCrossingChart E,
        (∀ j∈E.D.sites.erase C.i, LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve j] ∧
          SameSideAtReturn K.curve (F E.b j) (E.D.cut j).1 (E.D.cut j).2 (K.curve E.a) (K.curve E.b)) →
        ConnectorClearance C E.b → ∀ᶠ s in 𝓝 E.b, ConnectorClearance C s → MarkedPrivateRealization C s ρ := by
  classical
  have each (j : ℝ) : ∃ H : ℝ → Space →L[ℝ] ℝ, Continuous H ∧ 0<H t (deriv K.curve j) ∧
      (LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve j] →
        H t (deriv K.curve j)=1 ∧ ∀ b, H b (K.curve b)=H b (K.curve a)) := by
    by_cases tr : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve j]
    · obtain ⟨H,c,atJ,flat⟩ := transverse_return_height K tr
      exact ⟨H,c,atJ ▸ zero_lt_one,fun _ => ⟨atJ,flat⟩⟩
    · obtain ⟨N,_,eq⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr (K.regular j))
      exact ⟨fun _ => N,continuous_const,eq.symm ▸ norm_pos_iff.mpr (K.regular j),fun h => (tr h).elim⟩
  choose H c inc flat using each
  let F (b j : ℝ) := H j b
  refine ⟨F,flat,?_⟩
  filter_upwards [source_cut_of_moving_return_heights K knotted turn F (fun j _ => (c j).continuousAt)
    (fun j _ => inc j)] with ρ use
  obtain ⟨ε,ep,build⟩ := use
  refine ⟨ε,ep,?_⟩
  intro i E loc fan
  obtain ⟨C,realize⟩ := build i E loc fan
  refine ⟨C,fun sides => realize ?_⟩
  intro j hj mono
  have ord := E.D.order j (Finset.mem_of_mem_erase hj)
  obtain ⟨tr,sign⟩ := sides j hj
  have level := (flat j tr).2 E.b
  rw [←loc.anchor] at level
  exact track_clear_of_same_side K.curve _ (ord.2.1.trans ord.2.2.1) mono _ _ level sign

end
end Trefoil.OneHole.Extraction
