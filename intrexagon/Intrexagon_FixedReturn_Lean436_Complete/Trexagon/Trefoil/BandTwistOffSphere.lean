import TrexagonCompat
import Trefoil.FullBandSpanningArc

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private disk_action_motion from Trefoil.BandTwistLocalization
open private fullStrand from Trefoil.FullBandSpanningArc
open private strand_in_disk normalization_log from CrossingBands

theorem localize_band_twist_off_closed {k m : ℝ} (sk : |k|<1/4) (sm : |m|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand m) 0 (halfTurn true) {0,1})
    (S : Set (ℝ × ℂ)) (closed : IsClosed S) (away : ∀ u : Time, chordBand k (0,u) ∉ S) :
    ∃ H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Continuous (fun p : Time × (ℝ × ℂ) => H p.1 p.2) ∧
      Continuous (fun p : Time × (ℝ × ℂ) => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t s x, s ≤ 0 ∨ 1 ≤ s ∨ 1 ≤ ‖x‖ → H t (s,x)=(s,x)) ∧
      ∀ p : Time × Time, (H 1 (chordBand m p)∈S ↔ chordBand k p∈S) ∧
        (chordBand k p∈S → H 1 (chordBand m p)=chordBand k p) := by
  let v := fullStrand k
  have vf (z : Time) : v z.val=crossingStrand k z := by simp [v,fullStrand,projIcc_val]
  let f (p : ℝ × Time) : ℝ × ℂ := (p.1,(p.2.val:ℂ)*v p.1)
  have cf : Continuous f := by dsimp [f]; fun_prop
  have at0 (u : Time) : f (0,u)∉S := by simpa only [f,←show ((0:Time):ℝ)=0 from rfl,vf,chordBand] using! away u
  have clear : ∀ᶠ s in 𝓝 (0:ℝ), ∀ u : Time, f (s,u)∉S := by
    have h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ u ∈ (univ : Set Time), f (s,u)∉S := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro u _
      exact cf.continuousAt.eventually (closed.isOpen_compl.mem_nhds (at0 u))
    simpa using! h
  have base : ((0:ℝ),(0:ℂ)) ∉ S := by simpa [chordBand] using! away 0
  obtain ⟨δ,dp,safe⟩ := Metric.mem_nhds_iff.mp clear
  obtain ⟨η,ep,disk⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds base)
  let d := min 1 (min δ η) / 4
  have dp' : 0<d := div_pos (lt_min one_pos (lt_min dp ep)) (by norm_num)
  have d1 : d<1 := by dsimp [d]; linarith [min_le_left (1:ℝ) (min δ η)]
  have dδ : d<δ := by dsimp [d]; linarith [(min_le_right 1 (min δ η)).trans (min_le_left ..)]
  have dη : d<η := by dsimp [d]; linarith [(min_le_right 1 (min δ η)).trans (min_le_right ..)]
  let l := d/3
  let r := 2*d/3
  have hl : 0<l := by dsimp [l]; positivity
  have lr : l<r := by dsimp [l,r]; linarith
  have rd : r<d := by dsimp [r]; linarith
  obtain ⟨J,cj,ij,j0,jfix,rot,unchanged⟩ := localize_actual_band_twist sk sm lo hi hl lr (rd.trans d1)
  have dis : Disjoint (Ioo (0:ℝ) d)ᶜ (Icc l r) := Set.disjoint_left.mpr
    (fun _ out h => out ⟨hl.trans_le h.1,h.2.trans_lt rd⟩)
  obtain ⟨v₀,off,on,unit⟩ := exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl isClosed_Icc dis
  let w : C(ℝ,ℝ) := ⟨fun s => 1-v₀ s + v₀ s*d,by fun_prop⟩
  have bounds (s : ℝ) : w s ∈ Ioc (0:ℝ) 1 := by
    have h := convex_Icc d 1 (right_mem_Icc.mpr d1.le) (left_mem_Icc.mpr d1.le)
      (sub_nonneg.mpr (unit s).2) (unit s).1 (sub_add_cancel 1 (v₀ s))
    simpa [w] using! And.intro (dp'.trans_le h.1) h.2
  have wout {s : ℝ} (notin : s∉Ioo (0:ℝ) d) : w s=1 := by simp [w,off notin]
  have win {s : ℝ} (inside : s∈Icc l r) : w s=d := by simp [w,on inside]
  let rad : C(ℝ,ℝ) := ⟨fun s => ‖v s‖,v.continuous.norm⟩
  have bnd (s) : rad s ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨L,eq,_,_⟩ := normalization_log sk lo
    change 0 < ‖crossingStrand k (projIcc 0 1 zero_le_one s)‖ ∧ _
    refine ⟨norm_pos_iff.mpr ?_,strand_in_disk sk _⟩
    intro z
    have m := eq (projIcc 0 1 zero_le_one s)
    change crossingStrand k _=0 at z
    rw [z,mul_zero] at m
    simpa [halfTurn,Complex.exp_ne_zero] using! m.symm
  obtain ⟨M,cm,im,m0,mfix,scale⟩ := disk_action_motion rad (w*rad) 0 bnd (fun s =>
    ⟨mul_pos (bounds s).1 (bnd s).1,(mul_le_mul_of_nonneg_right (bounds s).2 (bnd s).1.le).trans_lt
      (by simpa using! (bnd s).2 : 1*rad s<1)⟩)
  let H (t : Time) := (J t).trans (M t)
  have insideModel (z u : Time) : ‖(chordBand k (z,u)).2‖ ≤ rad z.val := by
    change ‖(u.val:ℂ)*crossingStrand k z‖≤‖v z.val‖
    rw [vf,norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) u.property.2
  let rotator (z : Time) := Complex.exp ((turnAngle l r z.val:ℂ)*Complex.I)
  have rn (z : Time) : ‖rotator z‖=1 := Complex.norm_exp_ofReal_mul_I _
  have act (z u : Time) : H 1 (chordBand m (z,u)) =
      (z.val,(w z.val:ℂ)*(rotator z*(chordBand k (z,u)).2)) := by
    change M 1 (J 1 _) = _
    rw [rot]
    have norm : ‖rotator z*(chordBand k (z,u)).2‖ ≤ rad z.val := by rw [norm_mul,rn,one_mul]; exact insideModel z u
    rw [scale _ _ norm]
    simp [(bnd z.val).1.ne']
  refine ⟨H,cm.comp (continuous_fst.prodMk cj),ij.comp (continuous_fst.prodMk im),?_,?_,?_⟩
  · intro x; change M 0 (J 0 x)=x; rw [j0,m0]
  · intro t s x outside
    change M t (J t (s,x))=(s,x)
    rw [jfix t s x outside]
    apply mfix
    rcases outside with low|high|ext
    · exact Or.inr ⟨by simp [wout (fun h => not_lt_of_ge low h.1)],rfl⟩
    · exact Or.inr ⟨by simp [wout (fun h => not_lt_of_ge (d1.le.trans high) h.2)],rfl⟩
    · exact Or.inl ext
  · rintro ⟨z,u⟩
    by_cases window : z.val∈Ioo (0:ℝ) d
    · have zs : z.val∈ball (0:ℝ) δ := by simpa [mem_ball,Real.dist_eq,abs_of_nonneg z.property.1] using! window.2.trans dδ
      have first : chordBand k (z,u) ∉ S := by simpa only [f,vf,chordBand] using! safe zs u
      have second : H 1 (chordBand m (z,u)) ∉ S := by
        rw [act]
        by_cases turning : z.val∈Icc l r
        · apply disk
          rw [mem_ball,Prod.dist_eq,max_lt_iff]
          simp only [dist_zero_right,Real.norm_of_nonneg z.property.1,win turning,Prod.fst,Prod.snd]
          refine ⟨window.2.trans dη,?_⟩
          rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg dp'.le,norm_mul,rn,one_mul]
          exact (mul_le_of_le_one_right dp'.le ((insideModel z u).trans (bnd z.val).2.le)).trans_lt dη
        · have rot1 : rotator z=1 := by
            rcases lt_or_ge z.val l with h|h
            · simp [rotator,turnAngle_before lr h.le]
            · have after : r≤z.val := le_of_not_ge (fun hr => turning ⟨h,hr⟩)
              simp [rotator,turnAngle_after lr after,Complex.exp_two_pi_mul_I]
          let q : Time := ⟨w z.val*u.val,mul_nonneg (bounds _).1.le u.property.1,
            mul_le_one₀ (bounds _).2 u.property.1 u.property.2⟩
          simpa [f,vf,chordBand,q,rot1,mul_assoc] using! safe zs q
      exact ⟨iff_of_false second first,fun h => (first h).elim⟩
    · have side : z.val≤l ∨ r≤z.val := by
        by_cases h : z.val≤0
        · exact Or.inl (h.trans hl.le)
        · exact Or.inr (rd.le.trans (le_of_not_gt (fun lt => window ⟨lt_of_not_ge h,lt⟩)))
      have equal : H 1 (chordBand m (z,u))=chordBand k (z,u) := by
        change M 1 (J 1 _) = _
        rw [unchanged z u side]
        apply mfix
        exact Or.inr ⟨by simp [wout window],rfl⟩
      exact ⟨equal ▸ Iff.rfl,fun _ => equal⟩

theorem common_spanning_arc_on_crossing_bands (D : (ℝ × ℂ) ≃ₜ Space) {k m r s₀ : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sm : |m|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand m) 0 (halfTurn true) {0,1})
    (rp : 0<r) (interior : s₀ ∈ Ioo (0:ℝ) 1)
    (core : ∀ s ∈ Icc (0:ℝ) 1, D (centeredBand k (0,s)) ∈ sphere 0 r ↔ s=s₀)
    (ends : ∀ w ∈ Icc (-1:ℝ) 1, ∀ s ∈ ({0,1} : Set ℝ), D (centeredBand k (w,s)) ∉ sphere 0 r)
    {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (der : HasStrictFDerivAt (fun p => ‖D (centeredBand k p)‖^2-r^2) L (0,s₀))
    (transverse : L (0,1) ≠ 0) :
    ∃ (H J : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) (g : ℝ → ℝ),
      (∀ F ∈ ({H,J} : Set (Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ))),
        Continuous (fun p : Time × (ℝ × ℂ) => F p.1 p.2) ∧
        Continuous (fun p : Time × (ℝ × ℂ) => (F p.1).symm p.2) ∧ (∀ x, F 0 x=x) ∧
        ∀ t s x, s≤0 ∨ 1≤s ∨ 1≤‖x‖ → F t (s,x)=(s,x)) ∧
      g 0=s₀ ∧ (∀ w ∈ Icc (-1:ℝ) 1, g w∈Ioo (0:ℝ) 1) ∧
      Topology.IsEmbedding (fun w : Icc (-1:ℝ) 1 => D (H 1 (centeredBand k (w.val,g w.val)))) ∧
      ∀ z u : Time,
        (D (H 1 (chordBand k (z,u)))∈sphere 0 r ↔ z.val=g (2*u.val-1)) ∧
        (D (J 1 (chordBand m (z,u)))∈sphere 0 r ↔ z.val=g (2*u.val-1)) ∧
        (z.val=g (2*u.val-1) → J 1 (chordBand m (z,u))=H 1 (chordBand k (z,u))) := by
  obtain ⟨H,cf,ci,z₀,fix,g,g₀,inside,emb,graph⟩ :=
    spanning_arc_on_full_crossing_band D nk sk rp interior core ends der transverse
  let S := (D ∘ H 1) ⁻¹' sphere 0 r
  have cl : IsClosed S := isClosed_sphere.preimage (D.continuous.comp (H 1).continuous)
  have strip (u : Time) : 2*u.val-1 ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
  have atEnd (u : Time) : chordBand k (0,u) ∉ S := by
    change D (H 1 (chordBand k (0,u))) ∉ sphere 0 r
    have fixed := fix 1 0 (chordBand k (0,u)).2 (Or.inl (fun h => (lt_irrefl 0) h.1))
    rw [show H 1 (chordBand k (0,u))=chordBand k (0,u) from fixed,←centeredBand_chordBand]
    exact ends _ (strip u) 0 (by simp)
  obtain ⟨F,ff,fi,fz,fx,pair⟩ := localize_band_twist_off_closed sk sm lo hi S cl atEnd
  let J (t : Time) := (F t).trans (H t)
  have fixH (t s x) (out : s≤0 ∨ 1≤s ∨ 1≤‖x‖) : H t (s,x)=(s,x) := by
    apply fix
    rcases out with h|h|h
    · exact Or.inl (fun v => not_lt_of_ge h v.1)
    · exact Or.inl (fun v => not_lt_of_ge h v.2)
    · exact Or.inr h
  refine ⟨H,J,g,?_,g₀,inside,D.isEmbedding.comp ((H 1).isEmbedding.comp emb),?_⟩
  · intro G hG
    rcases hG with h|h
    · obtain rfl : G=H := h; exact ⟨cf,ci,z₀,fixH⟩
    · obtain rfl : G=J := h
      refine ⟨cf.comp (continuous_fst.prodMk ff),fi.comp (continuous_fst.prodMk ci),?_,?_⟩
      · intro x; change H 0 (F 0 x)=x; rw [fz,z₀]
      · intro t s x out; change H t (F t (s,x))=(s,x); rw [fx t s x out,fixH t s x out]
  · intro z u
    have first := graph _ (strip u) _ z.property
    rw [centeredBand_chordBand] at first
    obtain ⟨same,equal⟩ := pair (z,u)
    exact ⟨first,same.trans first,fun h => congrArg (H 1) (equal (first.mpr h))⟩

end
end Trefoil.Tangle
