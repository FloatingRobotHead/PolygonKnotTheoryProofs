import TrexagonCompat
import Trefoil.DiskCylinderChart
import Trefoil.DiskExitLevels
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

noncomputable def bandFlatDisk : Set (ℝ × ℂ) := {p | p.1=0 ∧ ‖p.2‖≤1}

private noncomputable def normalSq (p : ℝ × ℂ) := p.1^2
private noncomputable def radialExcess (p : ℝ × ℂ) := ‖p.2‖^2-1

private theorem outside_disk {p : ℝ × ℂ} (out : p∉bandFlatDisk) :
    0<max (normalSq p) (radialExcess p) := by
  by_contra! h
  obtain ⟨lo,hi⟩ := max_le_iff.mp h
  apply out
  change p.1^2≤0 at lo
  change ‖p.2‖^2-1≤0 at hi
  exact ⟨by nlinarith,by nlinarith [norm_nonneg p.2]⟩

structure ChartedBandDisk (D : (ℝ × ℂ) ≃ₜ Space) (inside other : Set Space) where
  chart : Space ≃ₜ (ℝ × ℂ)
  enclosed : MapsTo chart inside bandFlatDisk
  clear : ∀ x∈other, chart x∉bandFlatDisk
  attachment : (chart (D (0,0))).1=0 ∧ ‖(chart (D (0,0))).2‖=1
  rail : ∀ z∈Ioc (0:ℝ) 1, chart (D (z,0))∉bandFlatDisk

structure CleanBandDisk (D : (ℝ × ℂ) ≃ₜ Space) (inside other : Set Space)
    extends ChartedBandDisk D inside other where
  regular : ∀ᶠ z in 𝓝[>] (0:ℝ),
    ContDiffAt ℝ 1 (fun p => (chart (D p)).1^2) (z,0) ∧
    ContDiffAt ℝ 1 (fun p => ‖(chart (D p)).2‖^2-1) (z,0)
  direction : (∀ᶠ z in 𝓝[>] (0:ℝ), 0<deriv (fun t : ℝ => (chart (D (t,0))).1^2) z) ∨
    (∀ᶠ z in 𝓝[>] (0:ℝ), 0<deriv (fun t : ℝ => ‖(chart (D (t,0))).2‖^2-1) z)

noncomputable def ChartedBandDisk.ofRightAnalyticModel {D : (ℝ × ℂ) ≃ₜ Space} {S T : Set Space}
    (A : ChartedBandDisk D S T) (P Q : ℝ × ℂ → ℝ)
    (cp : Continuous P) (cq : Continuous Q)
    (ap : AnalyticAt ℝ P (0,0)) (aq : AnalyticAt ℝ Q (0,0))
    (agree : ∀ᶠ z in 𝓝[>] (0:ℝ),
      (fun p => (A.chart (D p)).1^2) =ᶠ[𝓝 (z,(0:ℂ))] P ∧
      (fun p => ‖(A.chart (D p)).2‖^2-1) =ᶠ[𝓝 (z,(0:ℂ))] Q) :
    CleanBandDisk D S T := by
  let axis := fun t : ℝ => (t,(0:ℂ))
  have ca : Continuous axis := by fun_prop
  have ax : AnalyticAt ℝ axis 0 := analyticAt_id.prod analyticAt_const
  have ap' : AnalyticAt ℝ (P ∘ axis) 0 := (show AnalyticAt ℝ P (axis 0) from ap).comp ax
  have aq' : AnalyticAt ℝ (Q ∘ axis) 0 := (show AnalyticAt ℝ Q (axis 0) from aq).comp ax
  let p := fun t : ℝ => (A.chart (D (t,0))).1^2
  let q := fun t : ℝ => ‖(A.chart (D (t,0))).2‖^2-1
  have cp' : Continuous p := by dsimp [p]; fun_prop
  have cq' : Continuous q := by dsimp [q]; fun_prop
  have values := agree.mono fun z h => And.intro h.1.self_of_nhds h.2.self_of_nhds
  have p0 := tendsto_nhds_unique_of_eventuallyEq
    (((cp.comp ca).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((cp'.tendsto 0).mono_left nhdsWithin_le_nhds) (values.mono (fun _ h => h.1.symm))
  have q0 := tendsto_nhds_unique_of_eventuallyEq
    (((cq.comp ca).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((cq'.tendsto 0).mono_left nhdsWithin_le_nhds) (values.mono (fun _ h => h.2.symm))
  have zeroP : (P ∘ axis) 0=0 := p0.trans (by change (A.chart (D (0,0))).1^2=0; rw [A.attachment.1]; norm_num)
  have zeroQ : (Q ∘ axis) 0=0 := q0.trans (by change ‖(A.chart (D (0,0))).2‖^2-1=0; rw [A.attachment.2]; norm_num)
  have escape : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<max ((P ∘ axis) t) ((Q ∘ axis) t) := by
    filter_upwards [values,self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with t h pos lt
    change 0<max (P (t,0)) (Q (t,0))
    rw [←h.1,←h.2]; exact outside_disk (A.rail t ⟨pos,lt.le⟩)
  have germ := (ca.tendsto 0).eventually (ap.eventually_analyticAt.and aq.eventually_analyticAt)
  refine { toChartedBandDisk := A, regular := ?_, direction := ?_ }
  · filter_upwards [agree,germ.filter_mono nhdsWithin_le_nhds] with z h g
    exact ⟨g.1.contDiffAt.congr_of_eventuallyEq h.1,g.2.contDiffAt.congr_of_eventuallyEq h.2⟩
  · rcases analytic_disk_exit_direction (cp.comp ca) (cq.comp ca) ap' aq' zeroP zeroQ escape with hp|hq
    · left
      filter_upwards [agree,hp] with z h pos
      have eq : p =ᶠ[𝓝 z] P ∘ axis := (ca.tendsto z).eventually h.1
      exact (Filter.EventuallyEq.deriv_eq eq).symm ▸ pos
    · right
      filter_upwards [agree,hq] with z h pos
      have eq : q =ᶠ[𝓝 z] Q ∘ axis := (ca.tendsto z).eventually h.2
      exact (Filter.EventuallyEq.deriv_eq eq).symm ▸ pos

noncomputable def ChartedBandDisk.ofAnalytic {D : (ℝ × ℂ) ≃ₜ Space} {S T : Set Space}
    (A : ChartedBandDisk D S T)
    (ap : AnalyticAt ℝ (fun p => (A.chart (D p)).1^2) (0,0))
    (aq : AnalyticAt ℝ (fun p => ‖(A.chart (D p)).2‖^2-1) (0,0)) :
    CleanBandDisk D S T :=
  A.ofRightAnalyticModel _ _ (by fun_prop) (by fun_prop) ap aq
    (Eventually.of_forall (fun _ => ⟨EventuallyEq.rfl,EventuallyEq.rfl⟩))

noncomputable def ChartedBandDisk.ofAffineCollar {D : (ℝ × ℂ) ≃ₜ Space} {S T : Set Space}
    (A : ChartedBandDisk D S T) (L : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (b : ℝ × ℂ)
    (collar : ∀ᶠ z in 𝓝[>] (0:ℝ),
      (fun p => A.chart (D p)) =ᶠ[𝓝 (z,(0:ℂ))] (fun p => L p+b)) :
    CleanBandDisk D S T := by
  let F := fun p => L p+b
  have af : AnalyticAt ℝ F (0,0) := (L.analyticAt _).add analyticAt_const
  have aw := ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt _).comp af
  have ar := (Complex.reCLM.analyticAt _).comp aw
  have ai := (Complex.imCLM.analyticAt _).comp aw
  apply A.ofRightAnalyticModel (fun p => (F p).1^2) (fun p => ‖(F p).2‖^2-1)
  · dsimp [F]; fun_prop
  · dsimp [F]; fun_prop
  · exact (((ContinuousLinearMap.fst ℝ ℝ ℂ).analyticAt _).comp af).pow 2
  · simp only [Complex.sq_norm,Complex.normSq_apply]
    exact ((ar.mul ar).add (ai.mul ai)).sub analyticAt_const
  · filter_upwards [collar] with z eq
    exact ⟨eq.mono (fun p h => congrArg (fun x : ℝ × ℂ => x.1^2) h),
      eq.mono (fun p h => congrArg (fun x : ℝ × ℂ => ‖x.2‖^2-1) h)⟩

private theorem squared_cylinder {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ∃ V : (ℝ × ℂ) ≃ₜ Space, ∀ x,
      ‖V x‖^2=max (normalSq x/a) ((radialExcess x+1)/(b+1)) := by
  have hp : 0<b+1 := by linarith
  obtain ⟨V,chart⟩ := disk_cylinder_chart (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hp)
  refine ⟨V,fun x => ?_⟩
  rw [chart]
  have squ {u v : ℝ} (hu : 0≤u) (hv : 0≤v) : (max u v)^2=max (u^2) (v^2) := by
    rcases le_total u v with h|h
    · rw [max_eq_right h,max_eq_right (by nlinarith [sq_nonneg (v-u)] : u^2≤v^2)]
    · rw [max_eq_left h,max_eq_left (by nlinarith [sq_nonneg (u-v)] : v^2≤u^2)]
  rw [squ (by positivity) (by positivity),div_pow,div_pow,sq_abs,Real.sq_sqrt ha.le,Real.sq_sqrt hp.le]
  simp [normalSq,radialExcess]

private theorem disk_face_regular {f g : ℝ × ℂ → ℝ} {c d k : ℝ}
    (atMark : f (c,0)=1) (nonneg : ∀ p, 0≤f p) (pos : 0<d)
    (ag : ContDiffAt ℝ 1 g (c,0)) (slope : 0<deriv (fun t => g (t,0)) c)
    (face : ∀ᶠ p in 𝓝 (c,(0:ℂ)), f p^2=(g p+k)/d) :
    ∃ L : (ℝ × ℂ) →L[ℝ] ℝ, HasStrictFDerivAt f L (c,0) ∧ L (1,0)≠0 := by
  have nz : (g (c,0)+k)/d≠0 := by rw [←face.self_of_nhds,atMark]; norm_num
  have smooth : ContDiffAt ℝ 1 (fun p => Real.sqrt ((g p+k)/d)) (c,0) :=
    ((ag.add contDiffAt_const).div_const d).sqrt nz
  have der := (smooth.hasStrictFDerivAt_fderiv (by norm_num)).congr_of_eventuallyEq
    (face.mono (fun p h => by change Real.sqrt ((g p+k)/d)=f p; rw [←h,Real.sqrt_sq (nonneg p)]))
  refine ⟨_,der,fun van => ?_⟩
  have axis : HasDerivAt (fun t : ℝ => (t,(0:ℂ))) (1,0) c :=
    (hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℂ))
  have df := der.hasFDerivAt.comp_hasDerivAt c axis
  rw [van] at df
  have line := ((df.pow 2).const_mul d).sub_const k
  have eq : (fun t => d*(f (t,0))^2-k) =ᶠ[𝓝 c] (fun t => g (t,0)) :=
    (axis.continuousAt.tendsto.eventually face).mono (fun t h => by
      have h' := (eq_div_iff pos.ne').mp h; change d*f (t,0)^2-k=g (t,0); linarith [mul_comm d (f (t,0)^2)])
  have zero := (line.congr_of_eventuallyEq eq.symm).deriv
  simp at zero
  linarith

private theorem disk_gap (H : Space ≃ₜ (ℝ × ℂ)) {T : Set Space} (compact : IsCompact T)
    (clear : ∀ x∈T, H x∉bandFlatDisk) :
    ∃ d>0, ∀ x∈T, d≤max (normalSq (H x)) (radialExcess (H x)) := by
  rcases T.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,zero_lt_one,by simp⟩
  have cont : Continuous (fun x => max (normalSq (H x)) (radialExcess (H x))) := by
    unfold normalSq radialExcess; fun_prop
  obtain ⟨y,hy,lower⟩ := compact.exists_isMinOn hne cont.continuousOn
  exact ⟨_,outside_disk (clear y hy),fun x hx => lower hx⟩

theorem band_sphere_of_clean_disk (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) {k : ℝ} (nk : k≠0) (small : |k|<1/4)
    {S T : Set Space} (cover : bandSmoothing (D ∘ chordBand k) (railClosure D O k) ⊆ S∪T)
    (compact : IsCompact T) (A : CleanBandDisk D S T) :
    Nonempty (TransverseBandSphere D k (railClosure D O k)) := by
  let H := A.chart
  let P := fun y => normalSq (H (D y))
  let Q := fun y => radialExcess (H (D y))
  let axis := fun z : ℝ => (z,(0:ℂ))
  have cp : Continuous P := by dsimp [P,H,normalSq]; fun_prop
  have cq : Continuous Q := by dsimp [Q,H,radialExcess]; fun_prop
  obtain ⟨tol,tp,gap⟩ := disk_gap H compact A.clear
  obtain ⟨Z,atP,atQ⟩ := disk_exit_levels_of_increase (cp.comp (by fun_prop : Continuous axis))
    (cq.comp (by fun_prop : Continuous axis))
    (by change (A.chart (D (0,0))).1^2=0; rw [A.attachment.1]; norm_num)
    (by change ‖(A.chart (D (0,0))).2‖^2-1=0; rw [A.attachment.2]; norm_num)
    (fun z hz => outside_disk (A.rail z hz)) A.direction A.regular tp
  have ha := Z.normal.1
  have hb : 0<Z.b+1 := by linarith [Z.radial.1]
  obtain ⟨V,hV⟩ := squared_cylinder ha Z.radial.1
  let W := H.trans V
  let f := fun p => ‖W (D p)‖
  let U := fun p => P p/Z.a
  let J := fun p => (Q p+1)/(Z.b+1)
  have val (p) : f p^2=max (U p) (J p) := hV _
  have low {u v : ℝ} (hu : u<Z.a) (hv : v<Z.b) : max (u/Z.a) ((v+1)/(Z.b+1))<1 :=
    max_lt ((div_lt_one ha).mpr hu) ((div_lt_one hb).mpr (by linarith))
  have high {u v : ℝ} (h : Z.a<u ∨ Z.b<v) : 1<max (u/Z.a) ((v+1)/(Z.b+1)) := by
    rcases h with l|l
    · exact lt_max_of_lt_left ((one_lt_div ha).mpr l)
    · exact lt_max_of_lt_right ((one_lt_div hb).mpr (by linarith))
  have uc : Continuous U := cp.div_const _
  have jc : Continuous J := (cq.add continuous_const).div_const _
  have mark : f (axis Z.c)=1 := by
    have atc := val (axis Z.c)
    rcases Z.face with ⟨l,r,_⟩|⟨l,r,_⟩
    · change P (axis Z.c)=Z.a at l
      change Q (axis Z.c)<Z.b at r
      have le : (Q (axis Z.c)+1)/(Z.b+1)≤1 := (div_le_one hb).mpr (by linarith)
      simp only [U,J,l,div_self ha.ne',max_eq_left le] at atc
      nlinarith [show 0≤f (axis Z.c) from norm_nonneg _]
    · change P (axis Z.c)<Z.a at l
      change Q (axis Z.c)=Z.b at r
      simp only [U,J,r,div_self hb.ne',max_eq_right ((div_le_one ha).mpr l.le)] at atc
      nlinarith [show 0≤f (axis Z.c) from norm_nonneg _]
  apply (band_sphere_iff_single_rail D O outside nk small).mpr
  have smooth : ∃ L : (ℝ × ℂ) →L[ℝ] ℝ, HasStrictFDerivAt f L (axis Z.c) ∧ L (1,0)≠0 := by
    rcases Z.face with ⟨l,r,slope⟩|⟨l,r,slope⟩
    · change P (axis Z.c)=Z.a at l
      change Q (axis Z.c)<Z.b at r
      have lt : J (axis Z.c)<U (axis Z.c) := by
        change (Q (axis Z.c)+1)/(Z.b+1)<P (axis Z.c)/Z.a; rw [l,div_self ha.ne']; exact (div_lt_one hb).mpr (by linarith)
      apply disk_face_regular (k:=0) mark (fun _ => norm_nonneg _) ha atP slope
      filter_upwards [(isOpen_lt jc uc).mem_nhds lt] with p h
      rw [val,max_eq_left h.le,add_zero]; rfl
    · change P (axis Z.c)<Z.a at l
      change Q (axis Z.c)=Z.b at r
      have lt : U (axis Z.c)<J (axis Z.c) := by
        change P (axis Z.c)/Z.a<(Q (axis Z.c)+1)/(Z.b+1); rw [r,div_self hb.ne']; exact (div_lt_one ha).mpr l
      apply disk_face_regular (k:=1) mark (fun _ => norm_nonneg _) hb atQ slope
      filter_upwards [(isOpen_lt uc jc).mem_nhds lt] with p h
      rw [val,max_eq_right h.le]; rfl
  obtain ⟨L,der,trans⟩ := smooth
  refine ⟨W,1,Z.c,L,zero_lt_one,Z.mark,?_,?_,der,trans⟩
  · intro x hx eq
    have sq := hV (H x)
    change ‖W x‖^2=_ at sq
    rw [eq,one_pow] at sq
    rcases cover hx with hs|ht
    · obtain ⟨h₁,h₂⟩ := A.enclosed hs
      change (H x).1=0 at h₁
      change ‖(H x).2‖≤1 at h₂
      have lt := low (u:=normalSq (H x)) (v:=radialExcess (H x))
        (by simpa [normalSq,h₁] using! ha) (by dsimp [radialExcess]; nlinarith [Z.radial.1,norm_nonneg (H x).2])
      linarith
    · have gt := gap x ht
      rcases le_max_iff.mp gt with g|g
      · exact (high (.inl (Z.normal.2.trans_le g)) : 1<max _ ((radialExcess (H x)+1)/(Z.b+1))).ne sq
      · exact (high (.inr (Z.radial.2.trans_le g)) : 1<max (normalSq (H x)/Z.a) _).ne sq
  · intro z
    change f (axis z.val)=1 ↔ z.val=Z.c
    refine ⟨fun h => ?_,fun h => h ▸ mark⟩
    have sq := val (axis z.val)
    rw [h,one_pow] at sq
    rcases lt_trichotomy z.val Z.c with l|eq|r
    · obtain ⟨a,b⟩ := Z.before z.val z.property l
      exact False.elim ((low a b).ne sq.symm)
    · exact eq
    · exact False.elim ((high (Z.after z.val z.property r)).ne sq)

end
end Trefoil.Tangle
