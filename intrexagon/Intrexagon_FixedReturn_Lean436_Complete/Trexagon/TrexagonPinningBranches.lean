import TrexagonCompat
import TrexagonPinnedLobes

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Filter Topology Metric
noncomputable section

structure SplitEdge where
  point : ℝ → XYZ
  start : ℝ
  active : ℝ
  finish : ℝ
  before : start < active
  after : active < finish
  continuous : ContinuousOn point (Icc start finish)
  injective : InjOn point (Icc start finish)
  centered : point active = 0

namespace SplitEdge
noncomputable def early (F : SplitEdge) := F.point '' Icc F.start F.active
noncomputable def late (F : SplitEdge) := F.point '' Icc F.active F.finish

theorem compact_early (F : SplitEdge) : IsCompact F.early :=
  isCompact_Icc.image_of_continuousOn (F.continuous.mono (Icc_subset_Icc_right F.after.le))

theorem compact_late (F : SplitEdge) : IsCompact F.late :=
  isCompact_Icc.image_of_continuousOn (F.continuous.mono (Icc_subset_Icc_left F.before.le))

theorem own_meeting (F : SplitEdge) {p : XYZ} (h : p ∈ F.early) (k : p ∈ F.late) : p = 0 := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,eq⟩ := k
  have same := F.injective ⟨ht.1.trans' F.before.le,ht.2⟩ ⟨hs.1,hs.2.trans F.after.le⟩ eq
  have ac : s=F.active := le_antisymm hs.2 (same ▸ ht.1)
  rw [ac,F.centered]

theorem opposite_meeting (F G : SplitEdge)
    (start : F.point F.start = G.point G.start)
    (finish : F.point F.finish = G.point G.finish)
    (meet : ∀ s ∈ Ioo F.start F.finish, ∀ t ∈ Ioo G.start G.finish,
      F.point s = G.point t → s = F.active)
    {p : XYZ} (earlySide : p ∈ F.early) (lateSide : p ∈ G.late) : p = 0 := by
  obtain ⟨s,hs,rfl⟩ := earlySide
  obtain ⟨t,ht,eq⟩ := lateSide
  have sf := hs.2.trans_lt F.after
  have gt := G.before.trans_le ht.1
  have sInt : F.start < s := by
    refine lt_of_le_of_ne hs.1 ?_
    rintro rfl
    have same := G.injective ⟨gt.le,ht.2⟩ ⟨le_rfl,G.before.le.trans G.after.le⟩ (eq.trans start)
    exact gt.ne' same
  have tInt : t < G.finish := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    have same := F.injective ⟨hs.1,sf.le⟩ ⟨F.before.le.trans F.after.le,le_rfl⟩ (eq.symm.trans finish.symm)
    exact sf.ne same
  rw [meet s ⟨sInt,sf⟩ t ⟨gt,tInt⟩ eq.symm,F.centered]

theorem height_germs (F : SplitEdge) (H : XYZ → ℝ) (H0 : H 0 = 0)
    {W : Set ℝ} (wo : IsOpen W) (wa : F.active ∈ W)
    (mono : StrictMonoOn (H ∘ F.point) W) :
    (∀ᶠ p in 𝓝 (0 : XYZ), p ∈ F.early → p ≠ 0 → H p < 0) ∧
    (∀ᶠ p in 𝓝 (0 : XYZ), p ∈ F.late → p ≠ 0 → 0 < H p) := by
  have atCenter (u) (hu : u ∈ Icc F.start F.finish) (hz : F.point u=0) : u=F.active :=
    F.injective hu ⟨F.before.le,F.after.le⟩ (hz.trans F.centered.symm)
  constructor
  · refine image_germ isCompact_Icc (F.continuous.mono (Icc_subset_Icc_right F.after.le)) wo ?_ ?_
    · intro u hu hz
      exact (atCenter u ⟨hu.1,hu.2.trans F.after.le⟩ hz) ▸ wa
    · intro u hu hw ne
      have lt := lt_of_le_of_ne hu.2 (fun e => ne (e ▸ F.centered))
      have sg := mono hw wa lt
      simpa [Function.comp_def,F.centered,H0] using! sg
  · refine image_germ isCompact_Icc (F.continuous.mono (Icc_subset_Icc_left F.before.le)) wo ?_ ?_
    · intro u hu hz
      exact (atCenter u ⟨F.before.le.trans hu.1,hu.2⟩ hz) ▸ wa
    · intro u hu hw ne
      have lt := lt_of_le_of_ne hu.1 (fun e => ne (e.symm ▸ F.centered))
      have sg := mono wa hw lt
      simpa [Function.comp_def,F.centered,H0] using! sg

end SplitEdge

noncomputable def flattenHeight (f : Plane → ℝ) (cf : Continuous f) : XYZ ≃ₜ XYZ where
  toFun p := (p.1+f p.2,p.2)
  invFun p := (p.1-f p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.add (cf.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (cf.comp continuous_snd)).prodMk continuous_snd

theorem separated_split_edges (F G : SplitEdge)
    (start : F.point F.start = G.point G.start)
    (finish : F.point F.finish = G.point G.finish)
    (meet : ∀ s ∈ Ioo F.start F.finish, ∀ t ∈ Ioo G.start G.finish,
      F.point s = G.point t → s = F.active ∧ t = G.active)
    (far : (F.point F.start).2 ≠ 0)
    (low : ∀ p ∈ F.early ∪ G.early, p.1 ≤ 0)
    (high : ∀ p ∈ F.late ∪ G.late, 0 ≤ p.1)
    (η : ℝ)
    (monoF : ∃ W : Set ℝ, IsOpen W ∧ F.active ∈ W ∧
      StrictMonoOn (fun s => (F.point s).1 + η * (F.point s).2.1) W)
    (monoG : ∃ W : Set ℝ, IsOpen W ∧ G.active ∈ W ∧
      StrictMonoOn (fun s => (G.point s).1 + η * (G.point s).2.1) W) :
    ∃ r > (0:ℝ), ∃ V : XYZ ≃ₜ XYZ,
      (∀ p, (V p).2 = p.2) ∧
      (∀ p, ‖p.2‖ ≤ r → (V p).1 = p.1 + η * p.2.1) ∧
      (∀ p ∈ F.early ∪ G.early, p ≠ 0 → (V p).1 < 0) ∧
      (∀ p ∈ F.late ∪ G.late, p ≠ 0 → 0 < (V p).1) := by
  let tilt (v : Plane) := η * v.1
  let H (p : XYZ) := p.1 + tilt p.2
  have ct : Continuous tilt := continuous_const.mul continuous_fst
  have t0 : tilt 0 = 0 := by simp [tilt]
  have H0 : H 0 = 0 := by simp [H,t0]
  obtain ⟨WF,of',af,mf⟩ := monoF
  obtain ⟨WG,og,ag,mg⟩ := monoG
  obtain ⟨Fl,Fh⟩ := F.height_germs H H0 of' af mf
  obtain ⟨Gl,Gh⟩ := G.height_germs H H0 og ag mg
  have contact (p) (ep : p ∈ F.early ∪ G.early) (lp : p ∈ F.late ∪ G.late) : p=0 := by
    rcases ep with e|e <;> rcases lp with l|l
    · exact F.own_meeting e l
    · exact F.opposite_meeting G start finish (fun s hs t ht eq => (meet s hs t ht eq).1) e l
    · exact G.opposite_meeting F start.symm finish.symm (fun t ht s hs eq => (meet s hs t ht eq.symm).2) e l
    · exact G.own_meeting e l
  have mem : F.point F.start ∈ F.early := ⟨F.start,⟨le_rfl,F.before.le⟩,rfl⟩
  obtain ⟨r,rp,g,cg,pin,lower,upper⟩ := pinned_lobe_graph
    (F.compact_early.union G.compact_early) (F.compact_late.union G.compact_late)
    low high contact ⟨_,Or.inl mem,far⟩ tilt ct t0
    (by filter_upwards [Fl,Gl] with p hf hg; exact fun h => h.elim hf hg)
    (by filter_upwards [Fh,Gh] with p hf hg; exact fun h => h.elim hf hg)
  let V := flattenHeight (fun v => tilt v - g v) (ct.sub cg)
  refine ⟨r,rp,V,fun _ => rfl,?_,?_,?_⟩
  · intro p hp
    change p.1 + (η*p.2.1 - g p.2) = _
    rw [pin _ hp,sub_zero]
  · intro p hp hn
    change p.1 + (tilt p.2 - g p.2) < 0
    linarith [lower p hp hn]
  · intro p hp hn
    change 0 < p.1 + (tilt p.2 - g p.2)
    linarith [upper p hp hn]

end
end TrexagonTransfer.MarkedBandBall.DirectPin
