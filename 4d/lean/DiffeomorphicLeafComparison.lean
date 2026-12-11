import SmoothLeafComparison
import SmoothAxisMotion
import SmoothChartTransplant
namespace KnotRemanence.MarkedPlane
open Set Filter Topology CompactChartMotion
open scoped ContDiff
noncomputable section

/-- A globally smooth relative leaf comparison can be iterated on further
smooth edges. It also fixes a neighborhood of the root and of every point of
the previously aligned closed tree at every time. -/
theorem align_leaf_with_tip (f g : ℝ → ProjectionPlane) (fs : ContDiff ℝ ∞ f) (gs : ContDiff ℝ ∞ g)
    {a b : ℝ} (ab : a<b) (fr : ∀ x ∈ Icc a b, deriv f x ≠ 0) (gr : ∀ x ∈ Icc a b, deriv g x ≠ 0)
    (fi : InjOn f (Icc a b)) (gi : InjOn g (Icc a b)) {c : ℝ} (ac : a<c) (cb : c≤b)
    (collar : EqOn f g (Icc a c)) (K : Set ProjectionPlane) (closed : IsClosed K)
    (clearF : ∀ x ∈ Ioc a b, f x ∉ K) (clearG : ∀ x ∈ Ioc a b, g x ∉ K) :
    ∃ (H : AmbientIsotopy ProjectionPlane) (S : Set ProjectionPlane), SmoothEnd H ∧
      IsCompact S ∧ Disjoint S (insert (f a) K) ∧ Supported H S ∧
      (∀ x ∈ Icc a b, H.homeomorph 1 (f x) = g x) ∧
      ∀ᶠ x in 𝓝 b, H.homeomorph 1 (f x) = g x := by
  obtain ⟨C,sc,Ca,cs,ci⟩ := chart_of_arc f fs ab fr fi
  obtain ⟨D,sd,Da,ds,di⟩ := chart_of_arc g gs ab gr gi
  let U := (insert (f a) K)ᶜ
  have uo : IsOpen U := by rw [show U = ({f a} ∪ K)ᶜ by rfl]; exact (isClosed_singleton.union closed).isOpen_compl
  let V := ((C.source ∩ C ⁻¹' U) ∩ (D.source ∩ D ⁻¹' U)) ∩ {z : ProjectionPlane | a < z.1}
  have vo : IsOpen V := ((C.isOpen_inter_preimage uo).inter (D.isOpen_inter_preimage uo)).inter
    (isOpen_lt continuous_const continuous_fst)
  let middle := (a+c)/2
  have amo : a < middle := by dsimp [middle]; linarith
  have moc : middle < c := by dsimp [middle]; linarith
  have mb : middle ≤ b := moc.le.trans cb
  let A := Icc middle b ×ˢ ({0} : Set ℝ)
  have Cinc : A ⊆ V := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl : y=0 := hy
    have h : x∈Ioc a b := ⟨amo.trans_le hx.1,hx.2⟩
    have h' : x ∈ Icc a b := ⟨h.1.le,h.2⟩
    have atA : a ∈ Icc a b := ⟨le_rfl,ab.le⟩
    have zf : f x ≠ f a := fun eq => h.1.ne' (fi h' atA eq)
    have zg : g x ≠ f a := by
      intro e
      exact h.1.ne' (gi h' atA (e.trans (collar (show a∈Icc a c from ⟨le_rfl,ac.le⟩))))
    exact ⟨⟨⟨sc ⟨h',rfl⟩,by change C (x,0) ∈ U; rw [Ca]; exact fun mem => (mem_insert_iff.mp mem).elim zf (clearF x h)⟩,
             ⟨sd ⟨h',rfl⟩,by change D (x,0) ∈ U; rw [Da]; exact fun mem => (mem_insert_iff.mp mem).elim zg (clearG x h)⟩⟩,h.1⟩
  obtain ⟨B,bc,near,inside⟩ := exists_compact_between (show IsCompact A from isCompact_Icc.prod isCompact_singleton) vo Cinc
  have room (t : unitInterval) : B ∈ 𝓝 (((1-(t:ℝ))*b+(t:ℝ)*middle),0) := by
    apply mem_interior_iff_mem_nhds.mp
    apply near
    refine ⟨?_,rfl⟩
    exact (convex_Icc middle b) (right_mem_Icc.mpr mb) (left_mem_Icc.mpr mb)
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  obtain ⟨M,ms,mSup,yfix,tip⟩ := smooth_axis_motion B room
  let t (x : ℝ) := (M.homeomorph 1 (x,0)).1
  have ax (x : ℝ) : M.homeomorph 1 (x,0) = ((t x,0) : ProjectionPlane) :=
    Prod.ext rfl (yfix 1 (x,0))
  have left {x : ℝ} (hx : x ≤ a) : t x = x := congrArg Prod.fst (mSup 1 (x,0) (fun h => (inside h).2.not_ge hx))
  have cont : Continuous t := ((M.homeomorph 1).continuous.comp (continuous_id.prodMk continuous_const)).fst
  have strict : StrictMono t := by
    have inject : Function.Injective t := by
      intro x y eq; apply_fun (fun v => (v,(0:ℝ))) at eq
      rw [←ax,←ax] at eq
      exact congrArg Prod.fst ((M.homeomorph 1).injective eq)
    rcases cont.strictMono_of_inj inject with h | h
    · exact h
    · have z := h (by linarith : a-1<a)
      rw [left le_rfl,left (by linarith)] at z; linarith
  have last : t b = middle := by
    have mv := congrArg Prod.fst tip.self_of_nhds
    simpa [t] using mv
  have covers {x} (hx : x∈Icc a b) : t x ∈ Icc a c :=
    ⟨left le_rfl ▸ strict.monotone hx.1,(last ▸ strict.monotone hx.2).trans moc.le⟩
  have ic : B ⊆ C.source := fun _ h => (inside h).1.1.1
  have id_ : B ⊆ D.source := fun _ h => (inside h).1.2.1
  let F := transplant C M B bc ic mSup
  let G := transplant D M B bc id_ mSup
  let S := (C '' B) ∪ (D '' B)
  have smoothF : SmoothEnd F := smooth_transplant C M B bc ic mSup ms (fun _ _ => cs.contDiffAt) ci
  have smoothG : SmoothEnd G := smooth_transplant D M B bc id_ mSup ms (fun _ _ => ds.contDiffAt) di
  have supF : Supported F S := fun u x hx => transplant_off C M B bc ic mSup u (fun h => hx (Or.inl h))
  have supG : Supported G S := fun u x hx => transplant_off D M B bc id_ mSup u (fun h => hx (Or.inr h))
  have transF (x : ℝ) (hx : x∈Icc a b) : F.homeomorph 1 (f x) = f (t x) := by
    simpa only [ax,Ca] using transplant_on C M B bc ic mSup 1 (sc (show (x,0)∈Icc a b ×ˢ ({0}:Set ℝ) from ⟨hx,rfl⟩))
  have transG (x : ℝ) (hx : x∈Icc a b) : G.homeomorph 1 (g x) = g (t x) := by
    simpa only [ax,Da] using transplant_on D M B bc id_ mSup 1 (sd (show (x,0)∈Icc a b ×ˢ ({0}:Set ℝ) from ⟨hx,rfl⟩))
  refine ⟨F.trans G.symm,S,smoothF.trans smoothG.symm,
    (bc.image_of_continuousOn (C.continuousOn.mono ic)).union (bc.image_of_continuousOn (D.continuousOn.mono id_)),?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro z (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact (inside hx).1.1.2
    · exact (inside hx).1.2.2
  · intro u x hx
    exact (congrArg (G.homeomorph u).symm (supF u x hx)).trans (symm_supported G S supG u x hx)
  · constructor
    · intro x hx
      apply (G.homeomorph 1).symm_apply_eq.mpr
      exact (transF x hx).trans ((collar (covers hx)).trans (transG x hx).symm)
    · have Cb := sc (show (b,0)∈Icc a b ×ˢ ({0}:Set ℝ) from ⟨⟨ab.le,le_rfl⟩,rfl⟩)
      have Db := sd (show (b,0)∈Icc a b ×ˢ ({0}:Set ℝ) from ⟨⟨ab.le,le_rfl⟩,rfl⟩)
      have ins : Continuous (fun x : ℝ => (x,(0:ℝ))) := continuous_id.prodMk continuous_const
      have lo : ∀ᶠ x in 𝓝 b, a<t x := cont.continuousAt.eventually (lt_mem_nhds (last ▸ amo))
      have hi : ∀ᶠ x in 𝓝 b, t x<c := cont.continuousAt.eventually (gt_mem_nhds (last ▸ moc))
      filter_upwards [lo,hi,ins.continuousAt.preimage_mem_nhds (C.open_source.mem_nhds Cb),
        ins.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds Db)] with x hlo hhi hC hD
      apply (G.homeomorph 1).symm_apply_eq.mpr
      calc
        F.homeomorph 1 (f x) = f (t x) := by simpa only [ax,Ca] using transplant_on C M B bc ic mSup 1 hC
        _ = g (t x) := collar ⟨hlo.le,hhi.le⟩
        _ = G.homeomorph 1 (g x) := by simpa only [ax,Da] using (transplant_on D M B bc id_ mSup 1 hD).symm

theorem align_leaf_by_diffeomorphism (f g : ℝ → ProjectionPlane) (fs : ContDiff ℝ ∞ f) (gs : ContDiff ℝ ∞ g)
    {a b : ℝ} (ab : a<b) (fr : ∀ x ∈ Icc a b, deriv f x ≠ 0) (gr : ∀ x ∈ Icc a b, deriv g x ≠ 0)
    (fi : InjOn f (Icc a b)) (gi : InjOn g (Icc a b)) {c : ℝ} (ac : a<c) (cb : c≤b)
    (collar : EqOn f g (Icc a c)) (K : Set ProjectionPlane) (closed : IsClosed K)
    (clearF : ∀ x ∈ Ioc a b, f x ∉ K) (clearG : ∀ x ∈ Ioc a b, g x ∉ K) :
    ∃ (H : AmbientIsotopy ProjectionPlane) (S : Set ProjectionPlane), SmoothEnd H ∧
      IsCompact S ∧ Disjoint S (insert (f a) K) ∧ Supported H S ∧
      ∀ x ∈ Icc a b, H.homeomorph 1 (f x) = g x := by
  obtain ⟨H,S,hs,compact,clear,sup,edge,_⟩ := align_leaf_with_tip f g fs gs ab fr gr fi gi ac cb collar K closed clearF clearG
  exact ⟨H,S,hs,compact,clear,sup,edge⟩
end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.align_leaf_with_tip
#print axioms KnotRemanence.MarkedPlane.align_leaf_by_diffeomorphism
