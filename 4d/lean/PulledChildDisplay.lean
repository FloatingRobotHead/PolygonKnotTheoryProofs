import GPVPullMarks
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set GPVPositionedWord GPVPositionedWord.ChordSplit GPVPositionedWord.PullRule PullValue FreshPackets
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

private def ix (E : Selected S) := Fintype.equivFinOfCardEq (card_pull_label E)

private theorem role_visit {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) (k : PullLabel E) (b : Bool) :
    (roleShadow B L hr hw hs).visit ((ix E) k,b) =
      Int.fract (raw B L ρ k (flipBit (roleFlip E k) b)) := by
  change Int.fract (raw B L ρ ((ix E).symm ((ix E) k)) (flipBit (roleFlip E ((ix E).symm ((ix E) k))) b)) = _
  simp

private theorem role_sign {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) (k : PullLabel E) :
    detBit (roleShadow B L hr hw hs) ((ix E) k) = flipBit (roleFlip E k) (rawDetBit B L ρ k) := by
  let f := pulled B L ρ
  have d (b : Bool) : deriv f (Int.fract (raw B L ρ k b))=deriv f (raw B L ρ k b) :=
    (timeEq_deriv (pulled_periodic B L ρ) (timeEq_fract _)).symm
  unfold detBit
  simp only [role_visit B L hr hw hs]
  change decide (0<pullPlaneDet (deriv f _) (deriv f _)) = _
  simp only [d]
  cases h : roleFlip E k
  · rfl
  · change decide (0<tangentDet f (raw B L ρ k true) (raw B L ρ k false)) = !decide (0<tangentDet f (raw B L ρ k false) (raw B L ρ k true))
    have nz : tangentDet f (raw B L ρ k false) (raw B L ρ k true)≠0 := raw_transverse B L hr hw hs k
    simp only [det_antisym f (raw B L ρ k true) (raw B L ρ k false)]
    rcases lt_or_gt_of_ne nz with h|h <;> simp [h,not_lt_of_gt h]

private theorem packet_name (k : PullLabel E) : wordLabel E k=packetLabel E k := by
  rcases k with k|(_|(_|_)) <;> rfl

private theorem packet_slot (p : Fin n × Bool→ℕ) (o : ∀ q r, p q<p r ↔ S.visit q<S.visit r)
    (k : PullLabel E) (b : Bool) : packetEnd E p k (flipBit (roleFlip E k) b) = b := by
  have h : decide (p (E.i,!E.e)<p (E.j,true)) = decide (E.remote<E.other) := by simp only [o]
  rcases k with k|(_|f)
  · rfl
  · cases b <;> cases he : E.e <;> simp [packetEnd,flipBit,roleFlip,he]
  · cases b <;> cases hh : decide (E.remote<E.other) <;> simp [packetEnd,flipBit,roleFlip,h,hh]

variable {W : GPVPositionedWord} {sg : ℕ → Bool} (I : W.ActiveLabel ≃ Fin n) {a c : ℕ}
variable (ha : a∈W.arrows) (hc : c∉W.arrows)
variable (hi : (I.symm E.i).val=a) (hj : (I.symm E.j).val=c)

private theorem named_index (k : PullLabel E) :
    childShadowIndex W sg ha c E.e I E (geometricChildNames W sg ha c E.e I k) = ix E k := by
  simp [childShadowIndex,ix]

private theorem old_fresh (j : W.ActiveLabel) (v : ℕ) : j.val≠W.fresh+v :=
  fun h => W.fresh_not_mem v (h ▸ j.property)

include ha in
private theorem old_mark (k : W.ActiveLabel) (f : (child W sg a c E.e).ActiveLabel) (eq : f.val=k.val) :
    ((child W sg a c E.e).mixed (childSigns W sg c E.e)).mark f = (W.mixed sg).mark k := by
  have non₀ : k.val ≠ W.fresh := old_fresh k 0
  have non₁ := old_fresh k 1
  have member : (k.val∈(W.arrows.erase a ∪ packet W a)) ↔ k.val∈W.arrows := by
    simp only [Finset.mem_union,Finset.mem_erase,packet,Finset.mem_insert,Finset.mem_singleton]
    by_cases same : k.val=a
    · simp [same,ha]
    · simp [same,non₀,non₁]
  simp only [mixed,eq]
  change (if k.val∈W.arrows.erase a ∪ packet W a then some (GaussMark.arrow _ _) else some (GaussMark.chord _)) = _
  simp [member,child,ChordSplit.branch,GPVPositionedWord.pull,childSigns,branchSigns,pullSign,non₀,non₁]

private theorem fresh_mark (b : Bool) :
    ((child W sg a c E.e).mixed (childSigns W sg c E.e)).mark
      (geometricChildNames (E:=E) W sg ha c E.e I (.inr (some b))) =
    some (.arrow (decide (W.pos (a,!E.e)<W.pos (c,true)) == E.e)
      (if b then secondSign E.e (sg c) else firstSign E.e (sg c))) := by
  simp only [mixed,geometricChildNames_fresh (E:=E) W sg ha c E.e I b]
  cases b <;> simp [child,ChordSplit.branch,GPVPositionedWord.pull,packet,childSigns,branchSigns,pullSign]

include hc hi hj in
/-- The actual geometric output displays the exact signed GPV child, including
all position comparisons and the signs of all ordinary and singular labels. -/
theorem child_display {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4)
    (room : VisitRoom S 0 B.width) (D : Display W sg S I) (fwd : W.forward a=true) :
    Display (child W sg a c E.e) (childSigns W sg c E.e) (roleShadow B L hr hw hs)
      (childShadowIndex W sg ha c E.e I E) := by
  let G := geometricChildNames (E:=E) W sg ha c E.e I
  let p := fun q : Fin n × Bool => W.pos ((I.symm q.1).val,q.2)
  have po (q r) : p q<p r ↔ S.visit q<S.visit r := by
    simpa [p] using D.order (I.symm q.1) (I.symm r.1) q.2 r.2
  have signs := gpv_raw_signs B L D ha hc hi hj fwd hr hw hs
  have cname (k : PullLabel E) (b : Bool) := child_position (E:=E) W sg ha c E.e I hi hj k b
  have nidx (k : PullLabel E) := named_index (E:=E) (sg:=sg) I ha (c:=c) k
  constructor
  · intro v w b d
    obtain ⟨k,rfl⟩ := G.surjective v
    obtain ⟨j,rfl⟩ := G.surjective w
    change (child _ _ _ _ _).pos ((geometricChildNames _ _ _ _ _ _ k).val,b) < _ ↔ _
    rw [cname,cname,nidx,nidx,role_visit,role_visit,signs.1,packet_name,packet_name]
    have result := packet_order B L p po hr hw room k j (flipBit (roleFlip E k) b) (flipBit (roleFlip E j) d)
    simpa only [packet_slot p po,add_zero] using result
  · intro v
    obtain ⟨k,rfl⟩ := G.surjective v
    change correctMark (detBit _ (childShadowIndex _ _ _ _ _ _ _ (geometricChildNames _ _ _ _ _ _ k))) _
    rw [nidx,role_sign]
    rcases k with k|(_|b)
    · rw [old_mark (E:=E) (sg:=sg) ha (I.symm k.val) _ (geometricChildNames_old W sg ha c E.e I k),rawDet_survivor B L hr hw hs]
      simpa [roleFlip,flipBit] using D.sign (I.symm k.val)
    · rw [old_mark (E:=E) (sg:=sg) ha (I.symm E.i) _ (geometricChildNames_pivot (E:=E) W sg ha c E.e I)]
      simp only [mixed,hi,ha,ite_true,correctMark,fwd,Bool.true_beq]
      rw [signs.2.1]
      cases h : E.e <;> cases δ : rawDetBit B L ρ (.inr none) <;> simp [roleFlip,flipBit,h]
    · rw [fresh_mark (E:=E) (sg:=sg) I ha]
      have pr := po (E.i,!E.e) (E.j,true)
      change (W.pos ((I.symm E.i).val,!E.e)<W.pos ((I.symm E.j).val,true)) ↔ E.remote<E.other at pr
      rw [hi,hj] at pr
      change _ = (_ == _)
      simp only [pr]
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,signs.2.2.1,signs.2.2.2]
      all_goals cases h : E.e <;> cases q : decide (E.remote < E.other) <;> simp [roleFlip,flipBit,q]
end
end KnotRemanence.Oriented.EdgeStrip.Selected
