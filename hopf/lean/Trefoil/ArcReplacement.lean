import TrexagonCompat
import Trefoil.FiberTrackMotion
import Trefoil.ShortcutCap

namespace Trefoil.Cap
open Set Metric

noncomputable def graphChordTrack (f : ℝ → Space) (p : Space →L[ℝ] ℝ) (a b : ℝ) : Set Space :=
  (fun z : ℝ × ℝ => edge (f z.1) (edge (f a) (f b)
    ((p (f z.1)-p (f a))/(p (f b)-p (f a)))) z.2) '' (Icc a b ×ˢ Icc (0:ℝ) 1)

theorem replace_graph_marked_off_track (f : ℝ → Space) (cf : Continuous f) {a b : ℝ} (ab : a<b)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ f) (Icc a b))
    (o : Space) (ρ : ℝ) (pos : 0<ρ)
    (near : ∀ u ∈ Icc a b, f u ∈ closedBall o (ρ/4))
    {T : Set Space} (closed : IsClosed T) (apart : Disjoint (graphChordTrack f p a b) T) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, (2*ρ≤dist x o ∨ p x≤p (f a) ∨ p (f b)≤p x) ∨ x∈T → H t x=x) ∧
      H 1 '' (f '' Icc a b)=edge (f a) (f b) '' Icc 0 1 ∧
      ∀ u ∈ Icc a b, H 1 (f u)=edge (f a) (f b) ((p (f u)-p (f a))/(p (f b)-p (f a))) := by
  let X := Icc a b
  let l := p (f a)
  let h := p (f b)
  have gap : l<h := mono (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab
  let proj (u : X) : Icc l h := ⟨p (f u),mono.monotoneOn (left_mem_Icc.mpr ab.le) u.property u.property.1,
    mono.monotoneOn u.property (right_mem_Icc.mpr ab.le) u.property.2⟩
  have sur : Function.Surjective proj := by
    intro s
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ab.le (p.continuous.comp cf).continuousOn s.property
    exact ⟨⟨u,hu⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective proj ⟨fun u v eq => Subtype.ext (mono.injOn u.property v.property (congrArg Subtype.val eq)),sur⟩
  have ce : Continuous e := ((p.continuous.comp cf).comp continuous_subtype_val).subtype_mk _
  let E := ce.homeoOfEquivCompactToT2
  let clip := projIcc l h gap.le
  let u (s : ℝ) := E.symm (clip s)
  let v (s : ℝ) : ℝ := ((clip s).val-l)/(h-l)
  let target (s : ℝ) := edge (f a) (f b) (v s)
  have cclip : Continuous clip := (LipschitzWith.projIcc gap.le).continuous
  have cu : Continuous u := E.symm.continuous.comp cclip
  have cv : Continuous v := by dsimp [v]; fun_prop
  let D : C(ℝ,Space) := ⟨fun s => target s-f (u s),by dsimp [target,edge];fun_prop⟩
  have start : ∀ s, p (f (u s))=(clip s).val := fun s => congrArg Subtype.val (E.apply_symm_apply (clip s))
  have frac (s) : v s ∈ Icc 0 1 := by
    obtain ⟨A,B⟩ := (clip s).property
    exact ⟨div_nonneg (sub_nonneg.mpr A) (sub_nonneg.mpr gap.le),
      (div_le_iff₀ (sub_pos.mpr gap)).mpr (by linarith)⟩
  have targetP (s) : p (target s) = (clip s).val := by
    simp only [target,edge,map_add,map_smul,smul_eq_mul]
    change (1-v s)*l+v s*h=_
    dsimp [v]; field_simp [(sub_pos.mpr gap).ne'] <;> ring
  have targetNear (s) : target s∈closedBall o (ρ/4) :=
    convex_closedBall o (ρ/4) (near a (left_mem_Icc.mpr ab.le)) (near b (right_mem_Icc.mpr ab.le))
      (sub_nonneg.mpr (frac s).2) (frac s).1 (sub_add_cancel ..)
  have n (s) : ‖D s‖≤ρ/2 := by
    change ‖target s-f (u s)‖≤_
    rw [←dist_eq_norm]
    have A := mem_closedBall.mp (targetNear s)
    have B := mem_closedBall.mp (near _ (u s).property)
    linarith [dist_triangle_right (target s) (f (u s)) o]
  have atU (z : X) : u (p (f z))=z := by
    change E.symm (clip (E z).val)=z
    rw [show clip (E z).val=E z from projIcc_val _ _,E.symm_apply_apply]
  have end0 (s) (hs : s≤l) : D s=0 := by
    have clipL := projIcc_of_le_left gap.le hs
    have U : u s= (⟨a,left_mem_Icc.mpr ab.le⟩ : X) := E.injective (by change E (E.symm _) = _;rw [E.apply_symm_apply];exact clipL)
    simp [D,target,v,U,clip,clipL,edge]
  have end1 (s) (hs : h≤s) : D s=0 := by
    have clipR := projIcc_of_right_le gap.le hs
    have U : u s= (⟨b,right_mem_Icc.mpr ab.le⟩ : X) := E.injective (by change E (E.symm _) = _;rw [E.apply_symm_apply];exact clipR)
    simp [D,target,v,U,clip,clipR,edge,(sub_pos.mpr gap).ne']
  let S := graphChordTrack f p a b
  have compact : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by unfold edge; fun_prop)
  have room : S ⊆ ball o (2*ρ) := by
    rintro _ ⟨⟨u₀,k⟩,⟨hv,hk⟩,rfl⟩
    have z : p (f u₀)∈Icc l h := (proj ⟨u₀,hv⟩).property
    have eq : target (p (f u₀))=edge (f a) (f b) ((p (f u₀)-p (f a))/(p (f b)-p (f a))) := by
      simp [target,v,clip,projIcc_of_mem gap.le z,l,h]
    have inside := convex_closedBall o (ρ/4) (near u₀ hv) (targetNear (p (f u₀)))
      (sub_nonneg.mpr hk.2) hk.1 (sub_add_cancel 1 k)
    rw [eq] at inside
    exact (mem_closedBall.mp inside).trans_lt (show ρ/4 < 2*ρ by linarith)
  have free : Disjoint S (T ∪ (ball o (2*ρ))ᶜ) :=
    Set.disjoint_union_right.mpr ⟨apart,Set.disjoint_left.mpr (fun _ h out => out (room h))⟩
  obtain ⟨H,cfH,ciH,startH,fixH,act⟩ := fiber_tracks_relative p D
    (fun s => by simp [D,map_sub,targetP,start]) n compact (closed.union isOpen_ball.isClosed_compl) free
  have moves (z : X) : H 1 (f z)=target (p (f z)) := by
    have hz : p (f z)∈Icc l h := (proj z).property
    have eq : target (p (f z))=edge (f a) (f b) ((p (f z)-p (f a))/(p (f b)-p (f a))) := by
      simp [target,v,clip,projIcc_of_mem gap.le hz,l,h]
    have track (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : f z+t • D (p (f z))∈S := by
      refine ⟨(z.val,t),⟨z.property,ht⟩,?_⟩
      change edge (f z) _ t=f z+t • (target (p (f z))-f (u (p (f z))))
      rw [←eq,atU z]; unfold edge; module
    simpa [D,atU z] using! act (f z) track 1
  refine ⟨H,cfH,ciH,startH,?_,?_,?_⟩
  · intro t x safe
    apply fixH
    rcases safe with (far|low|high)|inT
    · exact .inl (.inr (not_lt.mpr far))
    · exact .inr (end0 _ low)
    · exact .inr (end1 _ high)
    · exact .inl (.inl inT)
  · ext z
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      rw [moves ⟨u,hu⟩]
      exact ⟨_,frac _,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      let v₀ := l+s*(h-l)
      have mem : v₀ ∈ Icc l h := by dsimp [v₀]; constructor <;> nlinarith [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr gap.le),mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr gap.le)]
      obtain ⟨u,hu⟩ := sur ⟨v₀,mem⟩
      have eq : p (f u)=v₀ := congrArg Subtype.val hu
      refine ⟨f u,⟨u,u.property,rfl⟩,?_⟩
      rw [moves u]; apply congrArg (edge (f a) (f b))
      simp [v,eq,clip,projIcc_of_mem gap.le mem,v₀,(sub_pos.mpr gap).ne']
  · intro u hu
    rw [moves ⟨u,hu⟩]
    have mem : p (f u) ∈ Icc l h := (proj ⟨u,hu⟩).property
    simp [target,v,clip,projIcc_of_mem gap.le mem,l,h]

theorem replace_graph_marked (f : ℝ → Space) (cf : Continuous f) {a b : ℝ} (ab : a<b)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ f) (Icc a b))
    (o : Space) (ρ : ℝ) (pos : 0<ρ)
    (near : ∀ u ∈ Icc a b, f u ∈ closedBall o (ρ/4)) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, 2*ρ≤dist x o ∨ p x≤p (f a) ∨ p (f b)≤p x → H t x=x) ∧
      H 1 '' (f '' Icc a b)=edge (f a) (f b) '' Icc 0 1 ∧
      ∀ u ∈ Icc a b, H 1 (f u)=edge (f a) (f b) ((p (f u)-p (f a))/(p (f b)-p (f a))) := by
  obtain ⟨H,cfH,ciH,z,fix,im,act⟩ := replace_graph_marked_off_track f cf ab p mono o ρ pos near
    isClosed_empty (Set.disjoint_empty _)
  exact ⟨H,cfH,ciH,z,fun t x safe => fix t x (.inl safe),im,act⟩

theorem replace_graph (f : ℝ → Space) (cf : Continuous f) {a b : ℝ} (ab : a<b)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ f) (Icc a b))
    (o : Space) (ρ : ℝ) (pos : 0<ρ)
    (near : ∀ u ∈ Icc a b, f u ∈ closedBall o (ρ/4))
    (S : Set Space) (safe : ∀ x ∈ S, 2*ρ≤dist x o ∨ p x ≤ p (f a) ∨ p (f b) ≤ p x) :
    AmbientIsotopic (S ∪ f '' Icc a b) (S ∪ edge (f a) (f b) '' Icc 0 1) := by
  obtain ⟨H,cfH,ciH,start,fix,im,_⟩ := replace_graph_marked f cf ab p mono o ρ pos near
  refine ⟨H,cfH,ciH,start,?_⟩
  have fixed : H 1 '' S=S := by
    calc
      _ = id '' S := image_congr (fun x hx => fix 1 x (safe x hx))
      _ = S := image_id _
  change H 1 '' (S ∪ f '' Icc a b)=_
  rw [image_union,fixed,im]

end Trefoil.Cap
