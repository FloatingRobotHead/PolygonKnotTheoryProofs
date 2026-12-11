import TrexagonCompat
import SingleArcSubinterval

namespace TrexagonTransfer.SourceText.FixedPL
open Set Topology Trefoil Trefoil.Tangle PlanarBand.Direct
noncomputable section

local instance : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩

private noncomputable def unitClip (v : ℝ) : Time := projIcc 0 1 zero_le_one v
private noncomputable def sectionParam (l r a b : Time) (t : Time) : Time :=
  unitClip ((a:ℝ) + ((b:ℝ)-a) * (((t:ℝ)-l) / ((r:ℝ)-l)))

private theorem sectionVal {l r a b t : Time} (lr : l < r) (inT : t ∈ Icc l r) :
    (sectionParam l r a b t : ℝ) = (a:ℝ) + ((b:ℝ)-a) * (((t:ℝ)-l)/((r:ℝ)-l)) := by
  have d : 0 < (r:ℝ)-l := sub_pos.mpr lr
  let v := (((t:ℝ)-l)/((r:ℝ)-l))
  have v₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr inT.1) d.le
  have v₁ : v ≤ 1 := (div_le_one d).mpr (sub_le_sub_right (show (t:ℝ) ≤ r from inT.2) (l:ℝ))
  have bound : (a:ℝ) + ((b:ℝ)-a) * v ∈ Icc (0:ℝ) 1 := by
    have p := mul_nonneg (sub_nonneg.mpr v₁) a.property.1
    have q := mul_nonneg v₀ b.property.1
    have s := mul_nonneg (sub_nonneg.mpr v₁) (sub_nonneg.mpr a.property.2)
    have u := mul_nonneg v₀ (sub_nonneg.mpr b.property.2)
    constructor <;> nlinarith
  change (projIcc 0 1 zero_le_one ((a:ℝ) + ((b:ℝ)-a) * v):ℝ) = _
  rw [projIcc_of_mem _ bound]

private theorem patch_on_interval {X : Type*} [TopologicalSpace X] [T2Space X]
    (f g : Time → X) (ef : IsEmbedding f) (eg : IsEmbedding g) (D : Set X)
    {l r a b : Time} (lr : l < r) (ab : a ≠ b) (attach₀ : g a = f l)
    (attach₁ : g b = f r) (on : ∀ t, g t ∈ D)
    (outside : ∀ t ∉ Icc l r, f t ∉ D) :
    ∃ q : Time → X, IsEmbedding q ∧ EqOn q f (Icc l r)ᶜ ∧
      q l = f l ∧ q r = f r ∧ (∀ t, q t ∈ D ↔ t ∈ Icc l r) := by
  let m := sectionParam l r a b
  have cm : Continuous m := by
    unfold m sectionParam unitClip
    exact continuous_projIcc.comp (by fun_prop)
  have d : (r:ℝ)-l ≠ 0 := (sub_pos.mpr (show (l:ℝ)<r from lr)).ne'
  have ml : m l = a := by
    apply Subtype.ext
    rw [show (m l:ℝ) = _ from sectionVal lr ⟨le_rfl,lr.le⟩]
    ring
  have mr : m r = b := by
    apply Subtype.ext
    rw [show (m r:ℝ) = _ from sectionVal lr ⟨lr.le,le_rfl⟩,div_self d]
    ring
  have inj : InjOn m (Icc l r) := by
    intro t ht u hu same
    have h := congrArg Subtype.val same
    rw [show (m t:ℝ) = _ from sectionVal lr ht,show (m u:ℝ) = _ from sectionVal lr hu] at h
    have nz : (b:ℝ)-a ≠ 0 := sub_ne_zero.mpr (fun h => ab (Subtype.ext h.symm))
    have e := mul_left_cancel₀ nz (add_left_cancel h)
    apply Subtype.ext
    linarith [(div_left_inj' d).mp e]
  let q (t : Time) := if t ∈ Icc l r then g (m t) else f t
  have cq : Continuous q := by
    apply Continuous.if (p:=fun t => t ∈ Icc l r) _ (eg.continuous.comp cm) ef.continuous
    intro t ht
    change t ∈ frontier (Icc l r) at ht
    have incl : t ∈ Icc l r := (isClosed_Icc.frontier_subset) ht
    have h : t = l ∨ t = r := by
      by_contra! neither
      have mid : t ∈ Ioo l r := ⟨lt_of_le_of_ne incl.1 neither.1.symm,lt_of_le_of_ne incl.2 neither.2⟩
      exact ht.2 ((interior_maximal Ioo_subset_Icc_self isOpen_Ioo) mid)
    rcases h with h|h
    · rw [show t=l from h,Function.comp_apply,ml,attach₀]
    · rw [show t=r from h,Function.comp_apply,mr,attach₁]
  have hits (t : Time) : q t ∈ D ↔ t ∈ Icc l r := by
    by_cases h : t ∈ Icc l r <;> simp only [q,if_pos,if_neg,h,iff_true,iff_false]
    · exact on _
    · exact outside _ h
  have inject : Function.Injective q := by
    intro t u h
    have iffIn := (hits t).symm.trans ((by rw [h] : q t ∈ D ↔ q u ∈ D).trans (hits u))
    by_cases ht : t ∈ Icc l r
    · have hu := iffIn.mp ht
      exact inj ht hu (eg.injective (by simpa only [q,if_pos ht,if_pos hu] using! h))
    · have hu := mt iffIn.mpr ht
      exact ef.injective (by simpa only [q,if_neg ht,if_neg hu] using! h)
  exact ⟨q,(cq.isClosedEmbedding inject).isEmbedding,fun t ht => if_neg ht,
    (if_pos (show l ∈ Icc l r from ⟨le_rfl,lr.le⟩)).trans (ml ▸ attach₀),
    (if_pos (show r ∈ Icc l r from ⟨lr.le,le_rfl⟩)).trans (mr ▸ attach₁),hits⟩

theorem rerouted_edge_of_single_arc {K₀ K₁ D : Set S} {b : Sq → S}
    (eb : IsEmbedding b) (att₀ : ∀ x : Time, b (x,0) ∈ K₀)
    (att₁ : ∀ x : Time, b (x,1) ∈ K₁) (sep : Separates D K₀ K₁)
    (closed : IsClosed D) (single : SingleBandArc b D) :
    ∃ (q : Time → Sq) (l r : Time), IsEmbedding q ∧ 0 < l ∧ l ≤ r ∧ r < 1 ∧
      EqOn q (fun t => (0,t)) (Icc l r)ᶜ ∧ q l = (0,l) ∧ q r = (0,r) ∧
      ∀ t, b (q t) ∈ D ↔ t ∈ Icc l r := by
  let f (t : Time) : Sq := (0,t)
  have ef : IsEmbedding f := ((continuous_const.prodMk continuous_id).isClosedEmbedding
    (fun _ _ h => congrArg Prod.snd h)).isEmbedding
  let Z := (b ∘ f) ⁻¹' D
  have zc : IsClosed Z := closed.preimage (eb.continuous.comp ef.continuous)
  have zn : Z.Nonempty := edge_meets_separator sep (b ∘ f) (eb.continuous.comp ef.continuous)
    (att₀ 0) (att₁ 0)
  obtain ⟨l,hl,first⟩ := zc.isCompact.exists_isMinOn zn continuous_id.continuousOn
  obtain ⟨r,hr,last⟩ := zc.isCompact.exists_isMaxOn zn continuous_id.continuousOn
  have lr : l ≤ r := first hr
  have disj (x : S) (inK : x ∈ K₀ ∨ x ∈ K₁) : x ∉ D := by
    obtain ⟨U,V,_,_,_,cover,k₀,k₁⟩ := sep
    have off : x ∈ U ∪ V := inK.elim (fun k => Or.inl (k₀ k)) (fun k => Or.inr (k₁ k))
    rwa [cover] at off
  have lp : 0 < l := lt_of_le_of_ne bot_le (fun h => disj _ (Or.inl (att₀ 0)) (show (0:Time) ∈ Z from h.symm ▸ hl))
  have rp : r < 1 := lt_of_le_of_ne le_top (fun h => disj _ (Or.inr (att₁ 0)) (show (1:Time) ∈ Z from h ▸ hr))
  have away (t : Time) (outside : t ∉ Icc l r) : f t ∉ b ⁻¹' D :=
    fun h => outside ⟨first h,last h⟩
  rcases eq_or_lt_of_le lr with same | more
  · subst r
    exact ⟨f,l,l,ef,lp,le_rfl,rp,fun _ _ => rfl,rfl,rfl,
      fun t => ⟨fun h => ⟨first h,last h⟩,fun h => (le_antisymm h.2 h.1) ▸ hl⟩⟩
  · obtain ⟨g,eg,trace,_⟩ := spanning_subarc_of_single_arc eb att₀ att₁ sep single
    obtain ⟨a,ga⟩ := (trace (f l)).mpr hl
    obtain ⟨c,gc⟩ := (trace (f r)).mpr hr
    have ne : a ≠ c := fun h => more.ne (congrArg Prod.snd (ga.symm.trans ((congrArg g h).trans gc)))
    obtain ⟨q,eq,off,e₀,e₁,contact⟩ := patch_on_interval f g ef eg (b ⁻¹' D) more ne ga gc
      (fun t => (trace _).mp (mem_range_self t)) away
    exact ⟨q,l,r,eq,lp,lr,rp,off,e₀,e₁,contact⟩

end
end TrexagonTransfer.SourceText.FixedPL
