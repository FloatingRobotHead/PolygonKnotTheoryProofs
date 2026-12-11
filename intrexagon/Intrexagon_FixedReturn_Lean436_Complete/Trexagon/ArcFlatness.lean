import TrexagonCompat
import ArcParameters

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Filter Topology Trefoil Trefoil.Tangle
noncomputable section
local instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

noncomputable def FlatInterval (q : Time → Space) : Prop :=
  ∀ t, ∃ (F : Space ≃ₜ ℝ × ℂ) (a b : ℝ), a < b ∧
    (((F (q t)).1 = a ∨ (F (q t)).1 = b) ↔ t=0 ∨ t=1) ∧
    ∀ᶠ y in 𝓝 (q t), y ∈ range q ↔ F y ∈ Icc a b ×ˢ ({0}:Set ℂ)

private noncomputable def flipXY : Space ≃ₜ Space where
  toFun x := Planar.pack (x 1) ⟨x 0,x 2⟩
  invFun x := Planar.pack (x 1) ⟨x 0,x 2⟩
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := Planar.continuous_pack (EuclideanSpace.proj 1).continuous
    (Complex.equivRealProdCLM.symm.continuous.comp ((EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 2).continuous))
  continuous_invFun := Planar.continuous_pack (EuclideanSpace.proj 1).continuous
    (Complex.equivRealProdCLM.symm.continuous.comp ((EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 2).continuous))

private noncomputable def planeChart (h : ℝ → ℝ) (ch : Continuous h) : Space ≃ₜ ℝ × ℂ where
  toFun p := (p 0, Planar.side p - (h (p 0):ℂ))
  invFun v := Planar.pack v.1 (v.2 + (h v.1:ℂ))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (EuclideanSpace.proj 0).continuous.prodMk
    (Planar.side.continuous.sub (Complex.continuous_ofReal.comp (ch.comp (EuclideanSpace.proj 0).continuous)))
  continuous_invFun := Planar.continuous_pack continuous_fst
    (continuous_snd.add (Complex.continuous_ofReal.comp (ch.comp continuous_fst)))

private theorem fits_axis (k : Time → Space) (ck : Continuous k) (t : Time)
    (plane : ∀ v, (k v) 2=0) (unit : ∀ v, (k v 0)^2 + (k v 1)^2 = 1)
    (nz : k t 1 ≠ 0) : ∃ F : Space ≃ₜ ℝ × ℂ, ∀ᶠ v in 𝓝 t, (F (k v)).2=0 := by
  let sign : ℝ := if 0 < k t 1 then 1 else -1
  let h (a : ℝ) := sign * Real.sqrt (1-a^2)
  refine ⟨planeChart h (by unfold h; fun_prop),?_⟩
  have c := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)).continuous.comp ck
  have sq (v : Time) : 1-(k v 0)^2=(k v 1)^2 := by linarith [unit v]
  by_cases pos : 0 < k t 1
  · filter_upwards [c.continuousAt.eventually_const_lt pos] with u hu
    change Planar.side (k u) - (h (k u 0):ℂ) = 0
    apply sub_eq_zero.mpr
    apply Complex.ext
    · change (Planar.side (k u)).re = h (k u 0)
      rw [Planar.side_re,show h (k u 0)=1*Real.sqrt (1-(k u 0)^2) by simp [h,sign,pos],one_mul,sq,Real.sqrt_sq_eq_abs,abs_of_pos (show 0<k u 1 from hu)]
    · exact (Planar.side_im (k u)).trans (plane u)
  · have neg : k t 1 < 0 := lt_of_le_of_ne (le_of_not_gt pos) nz
    filter_upwards [c.continuousAt.eventually_lt_const neg] with u hu
    change Planar.side (k u) - (h (k u 0):ℂ) = 0
    apply sub_eq_zero.mpr
    apply Complex.ext
    · change (Planar.side (k u)).re = h (k u 0)
      rw [Planar.side_re,show h (k u 0)=(-1)*Real.sqrt (1-(k u 0)^2) by simp [h,sign,pos],sq,Real.sqrt_sq_eq_abs,abs_of_neg (show k u 1<0 from hu)]
      ring
    · exact (Planar.side_im (k u)).trans (plane u)

private theorem local_axis (q : Time → Space) (emb : IsEmbedding q) (T : Space ≃ₜ Space)
    (onCircle : MapsTo T (range q) roundCircle) (t : Time) :
    ∃ F : Space ≃ₜ ℝ × ℂ, ∀ᶠ v in 𝓝 t, (F (q v)).2 = 0 := by
  let k := T ∘ q
  have ck := T.continuous.comp emb.continuous
  have eq (v) : (k v) 2 = 0 ∧ (k v 0)^2+(k v 1)^2=1 := by
    obtain ⟨u,hu⟩ := onCircle (mem_range_self v)
    change (!₂[Real.cos u,Real.sin u,(0:ℝ)] : Space) = k v at hu
    rw [←hu]
    exact ⟨rfl,Real.cos_sq_add_sin_sq _⟩
  by_cases nz : k t 1 ≠ 0
  · obtain ⟨F,hF⟩ := fits_axis k ck t (fun v => (eq v).1) (fun v => (eq v).2) nz
    exact ⟨T.trans F,hF⟩
  · have nx : k t 0 ≠ 0 := by
      intro bad
      simpa [bad,not_ne_iff.mp nz] using! (eq t).2
    let p := flipXY ∘ k
    obtain ⟨F,hF⟩ := fits_axis p (flipXY.continuous.comp ck) t (fun v => (eq v).1)
      (fun v => by change (k v 1)^2+(k v 0)^2=1; linarith [(eq v).2]) nx
    exact ⟨(T.trans flipXY).trans F,hF⟩

theorem flat_of_round_arc (q : Time → Space) (emb : IsEmbedding q) (T : Space ≃ₜ Space)
    (onCircle : MapsTo T (range q) roundCircle) : FlatInterval q := by
  intro t
  obtain ⟨F,axis⟩ := local_axis q emb T onCircle t
  obtain ⟨ε,pos,ballSub⟩ := Metric.mem_nhds_iff.mp axis
  let d := ε/2
  have dp : 0 < d := half_pos pos
  let l : Time := ⟨max 0 (t.val-d),le_max_left _ _,max_le zero_le_one (by linarith [t.property.2])⟩
  let r : Time := ⟨min 1 (t.val+d),le_min zero_le_one (by linarith [t.property.1]),min_le_left _ _⟩
  have lt0 : l ≤ t := max_le t.property.1 (by linarith)
  have tr : t ≤ r := le_min t.property.2 (by linarith)
  have left (hn : t ≠ 0) : l < t :=
    max_lt ((lt_of_le_of_ne t.property.1 (fun h => hn (Subtype.ext h.symm)))) (by linarith)
  have right (hn : t ≠ 1) : t < r :=
    lt_min ((lt_of_le_of_ne t.property.2 (fun h => hn (Subtype.ext h)))) (by linarith)
  have lr : l < r := by
    by_cases hz : t=0
    · exact lt0.trans_lt (right (hz.trans_ne zero_ne_one))
    · exact (left hz).trans_le tr
  have allaxis (v) (hv : v ∈ Icc l r) : (F (q v)).2=0 := by
    apply ballSub
    change |v.val - t.val| < ε
    have lo := (le_max_right 0 (t.val-d)).trans (show l.val ≤ v.val from hv.1)
    have hi := (show v.val ≤ r.val from hv.2).trans (min_le_right 1 (t.val+d))
    exact abs_lt.mpr ⟨by dsimp [d] at lo; linarith, by dsimp [d] at hi; linarith⟩
  have nb : Icc l r ∈ 𝓝 t := by
    apply Metric.mem_nhds_iff.mpr
    refine ⟨d,dp,?_⟩
    intro v hv
    change |v.val - t.val| < d at hv
    have bounds := abs_lt.mp hv
    exact ⟨max_le v.property.1 (by linarith [bounds.1]),le_min v.property.2 (by linarith [bounds.2])⟩
  let k (v : Time) := (F (q v)).1
  have ck : Continuous k := continuous_fst.comp (F.continuous.comp emb.continuous)
  have inj : InjOn k (Icc l r) := fun u hu v hv eq =>
    emb.injective (F.injective (Prod.ext eq ((allaxis _ hu).trans (allaxis _ hv).symm)))
  have low : l∈Icc l r := left_mem_Icc.mpr lr.le
  have high : r∈Icc l r := right_mem_Icc.mpr lr.le
  have here : t∈Icc l r := ⟨lt0,tr⟩
  have subrange : k '' Icc l r = uIcc (k l) (k r) := by
    apply Subset.antisymm _ ((isPreconnected_Icc.image k ck.continuousOn).ordConnected.uIcc_subset
      (mem_image_of_mem k low) (mem_image_of_mem k high))
    rintro _ ⟨v,hv,rfl⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' lr.le ck.continuousOn inj with m|m
    · exact mem_uIcc_of_le (m.monotoneOn low hv hv.1) (m.monotoneOn hv high hv.2)
    · exact mem_uIcc_of_ge (m.antitoneOn hv high hv.2) (m.antitoneOn low hv hv.1)
  have different : k l ≠ k r := fun eq => lr.ne (inj low high eq)
  have endpoints : (k t=k l ∨ k t=k r) ↔ t=0 ∨ t=1 := by
    constructor
    · rintro (h|h)
      · exact Or.inl (Classical.byContradiction fun hn => (left hn).ne' (inj here low h))
      · exact Or.inr (Classical.byContradiction fun hn => (right hn).ne (inj here high h))
    · rintro (hz|hz)
      · exact .inl (congrArg k (le_antisymm (hz ▸ bot_le) lt0))
      · exact .inr (congrArg k (le_antisymm tr (hz ▸ le_top)))
  have minmax : (k t=min (k l) (k r) ∨ k t=max (k l) (k r)) ↔ k t=k l ∨ k t=k r := by
    rcases le_total (k l) (k r) with le|le
    · simp only [min_eq_left le,max_eq_right le]
    · rw [min_eq_right le,max_eq_left le]; exact or_comm
  refine ⟨F,min (k l) (k r),max (k l) (k r),?_,minmax.trans endpoints,?_⟩
  · rcases lt_or_gt_of_ne different with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    · rwa [min_eq_right h.le,max_eq_left h.le]
  have closed : IsCompact (q '' (interior (Icc l r))ᶜ) := (isClosed_compl_iff.mpr (isOpen_interior (s:=Icc l r))).isCompact.image emb.continuous
  have avoid : q t ∉ q '' (interior (Icc l r))ᶜ := by
    rintro ⟨u,hu,eq⟩
    have e : u=t := emb.injective eq
    exact hu (e.symm ▸ mem_interior_iff_mem_nhds.mpr nb)
  filter_upwards [closed.isClosed.isOpen_compl.mem_nhds avoid] with y hy
  constructor
  · rintro ⟨u,rfl⟩
    have member : u∈Icc l r := interior_subset (by
      by_contra hn; exact hy (mem_image_of_mem q hn))
    have ra : k u ∈ uIcc (k l) (k r) := subrange ▸ mem_image_of_mem k member
    exact ⟨ra,allaxis _ member⟩
  · rintro ⟨ha,hb⟩
    change (F y).1 ∈ uIcc (k l) (k r) at ha
    rw [←subrange] at ha
    obtain ⟨u,hu,eq⟩ := ha
    exact ⟨u,F.injective (Prod.ext eq ((allaxis _ hu).trans (show (F y).2=0 from hb).symm))⟩

end
end TrexagonTransfer.PlanarBand.Direct
