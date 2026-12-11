module

public import KnotRemanence.PolygonEdgeSubdivision
public import KnotRemanence.PolygonCrossing

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {k : ℕ}

def trianglePlaneValue (A B C x : Point3) : ℝ := scalarTriple (B-A) (C-A) (x-A)

theorem trianglePlaneValue_lineMap (A B C x y : Point3) (s : ℝ) :
    trianglePlaneValue A B C (AffineMap.lineMap x y s) =
      (1-s)*trianglePlaneValue A B C x+s*trianglePlaneValue A B C y := by
  simp only [trianglePlaneValue,AffineMap.lineMap_apply_module,scalarTriple,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem trianglePlaneValue_vertices (A B C : Point3) :
    trianglePlaneValue A B C A = 0 ∧ trianglePlaneValue A B C B = 0 ∧
      trianglePlaneValue A B C C = 0 := by
  simp only [trianglePlaneValue,scalarTriple,Pi.sub_apply]
  constructor
  · ring
  constructor <;> ring

theorem closingTriangle_controlled (A B C : Point3) (s : unitInterval) :
    let m := AffineMap.lineMap A B (1/2 : ℝ)
    let q := AffineMap.lineMap m C (s:ℝ)
    trianglePlaneValue A B C q = 0 ∧
    ∀ z ∈ segment ℝ A q ∪ segment ℝ q B,
      ∃ z' ∈ segment ℝ A B, ‖z-z'‖ ≤ ‖C-A‖ := by
  let m := AffineMap.lineMap A B (1/2 : ℝ)
  let q := AffineMap.lineMap m C (s:ℝ)
  let q' := AffineMap.lineMap m A (s:ℝ)
  have hAB := trianglePlaneValue_vertices A B C
  change trianglePlaneValue A B C q = 0 ∧ _
  constructor
  · unfold q m
    rw [trianglePlaneValue_lineMap,trianglePlaneValue_lineMap,hAB.1,hAB.2.1,hAB.2.2]
    ring
  have hm : m ∈ segment ℝ A B := lineMap_mem_segment ℝ _ _ (by norm_num)
  have hq' : q' ∈ segment ℝ A B :=
    (convex_segment A B).segment_subset hm (left_mem_segment ℝ _ _) (lineMap_mem_segment ℝ _ _ s.property)
  have hdiff : q-q' = (s:ℝ) • (C-A) := by
    unfold q q'
    simp only [AffineMap.lineMap_apply_module,smul_sub]
    abel
  intro z hz
  rcases hz with hz | hz
  · rw [segment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    refine ⟨AffineMap.lineMap A q' t,
      (convex_segment A B).segment_subset (left_mem_segment ℝ _ _) hq'
        (lineMap_mem_segment ℝ _ _ ht),?_⟩
    have he : AffineMap.lineMap A q t-AffineMap.lineMap A q' t = t • (q-q') := by
      simp only [AffineMap.lineMap_apply_module,smul_sub]; abel
    rw [he,hdiff,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht.1,abs_of_nonneg s.property.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (mul_nonneg s.property.1 (norm_nonneg _))).trans
      (by simpa using mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg (C-A)))
  · rw [segment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    refine ⟨AffineMap.lineMap q' B t,
      (convex_segment A B).segment_subset hq' (right_mem_segment ℝ _ _)
        (lineMap_mem_segment ℝ _ _ ht),?_⟩
    have he : AffineMap.lineMap q B t-AffineMap.lineMap q' B t = (1-t) • (q-q') := by
      simp only [AffineMap.lineMap_apply_module,smul_sub]; abel
    rw [he,hdiff,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg s.property.1]
    exact (mul_le_mul_of_nonneg_right (by linarith [ht.1] : 1-t ≤ 1)
      (mul_nonneg s.property.1 (norm_nonneg _))).trans
      (by simpa using mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg (C-A)))

theorem trianglePlaneValue_on_segment {A B C x y z : Point3}
    (hx : trianglePlaneValue A B C x = 0) (hy : trianglePlaneValue A B C y = 0)
    (hz : z ∈ segment ℝ x y) : trianglePlaneValue A B C z = 0 := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s,_,rfl⟩ := hz
  rw [trianglePlaneValue_lineMap,hx,hy,mul_zero,mul_zero,add_zero]

theorem trianglePlaneValue_segment_hits_endpoint {A B C x y z : Point3}
    (hx : trianglePlaneValue A B C x = 0) (hy : trianglePlaneValue A B C y ≠ 0)
    (hz : z ∈ segment ℝ x y) (hzero : trianglePlaneValue A B C z = 0) : z = x := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s,_,rfl⟩ := hz
  rw [trianglePlaneValue_lineMap,hx,mul_zero,zero_add,mul_eq_zero] at hzero
  rw [hzero.resolve_right hy,AffineMap.lineMap_apply_zero]

/-- The old closing edge is uniformly separated from every nonincident edge. -/
theorem closingEdge_uniform_separation (hn : 3 ≤ k+1) (p : Fin (k+1) → Point3)
    (hs : (numberedPolygon hn p).HasSimpleEdges) :
    ∃ ε > 0, ∀ i : Fin (k+1), i ≠ Fin.last k → i ≠ 0 →
      finRotate (k+1) i ≠ Fin.last k →
      ∀ z ∈ segment ℝ (p (Fin.last k)) (p 0),
      ∀ w ∈ segment ℝ (p i) (p (finRotate (k+1) i)), ε ≤ ‖z-w‖ := by
  classical
  let a := Fin.last k
  let far (i : Fin (k+1)) := i ≠ a ∧ i ≠ 0 ∧ finRotate (k+1) i ≠ a
  have hdist (i : Fin (k+1)) : ∃ ε > 0, far i →
      ∀ z ∈ segment ℝ (p a) (p 0), ∀ w ∈ segment ℝ (p i) (p (finRotate (k+1) i)), ε ≤ ‖z-w‖ := by
    by_cases hi : far i
    · let f (x : unitInterval × unitInterval) : Point3 :=
        AffineMap.lineMap (p a) (p 0) x.1.val - AffineMap.lineMap (p i) (p (finRotate (k+1) i)) x.2.val
      have hA : Continuous (AffineMap.lineMap (p a) (p 0) : ℝ → Point3) :=
        AffineMap.lineMap_continuous
      have hI : Continuous (AffineMap.lineMap (p i) (p (finRotate (k+1) i)) : ℝ → Point3) :=
        AffineMap.lineMap_continuous
      have hcon : Continuous f := (hA.comp (continuous_subtype_val.comp continuous_fst)).sub
        (hI.comp (continuous_subtype_val.comp continuous_snd))
      have hnz (x : unitInterval × unitInterval) : f x ≠ 0 := by
        intro hz
        have hxy := sub_eq_zero.mp hz
        have hA := lineMap_mem_segment ℝ (p a) (p 0) x.1.property
        have hI := lineMap_mem_segment ℝ (p i) (p (finRotate (k+1) i)) x.2.property
        rw [← hxy] at hI
        have hold : (numberedPolygon hn p).next a = 0 := finRotate_old_last k
        change AffineMap.lineMap (p a) (p 0) x.1.val ∈ segment ℝ
          ((numberedPolygon hn p).point a) ((numberedPolygon hn p).point 0) at hA
        have he := hs.2 a i hi.1.symm (AffineMap.lineMap (p a) (p 0) x.1.val)
          (by simpa only [hold] using hA) hI
        rcases he with he | he
        · exact hi.2.1 (he.1.symm.trans hold)
        · exact hi.2.2 he.1
      obtain ⟨ε,hε,hmin⟩ := continuous_norm_lower_bound f hcon hnz
      refine ⟨ε,hε,fun _ z hz w hw => ?_⟩
      rw [segment_eq_image_lineMap] at hz hw
      obtain ⟨s,hs,rfl⟩ := hz
      obtain ⟨t,ht,rfl⟩ := hw
      exact hmin (⟨s,hs⟩,⟨t,ht⟩)
    · exact ⟨1,one_pos,fun h => (hi h).elim⟩
  choose ε hε hb using hdist
  obtain ⟨i,_,hi⟩ := (Finset.univ : Finset (Fin (k+1))).exists_min_image ε (by simp)
  exact ⟨ε i,hε i,fun j h₁ h₂ h₃ z hz w hw =>
    (hi j (Finset.mem_univ _)).trans (hb j ⟨h₁,h₂,h₃⟩ z hz w hw)⟩

/-- The new vertex splits the closing edge without reversing either piece. -/
structure ProperEdgeSplit (A M B : Point3) : Prop where
  left_ne : M ≠ A
  right_ne : M ≠ B
  left_avoids : B ∉ segment ℝ A M
  right_avoids : A ∉ segment ℝ M B
  intersection : ∀ z ∈ segment ℝ A M, z ∈ segment ℝ M B → z = M

theorem midpoint_segment_pieces (A B : Point3) :
    let M := AffineMap.lineMap A B (1/2 : ℝ)
    segment ℝ A M = (AffineMap.lineMap A B : ℝ → Point3) '' Icc 0 (1/2) ∧
    segment ℝ M B = (AffineMap.lineMap A B : ℝ → Point3) '' Icc (1/2) 1 := by
  let M := AffineMap.lineMap A B (1/2 : ℝ)
  have hleft (t : ℝ) : AffineMap.lineMap A M t = AffineMap.lineMap A B (t/2) := by
    unfold M
    simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul]
    module
  have hright (t : ℝ) : AffineMap.lineMap M B t = AffineMap.lineMap A B ((1+t)/2) := by
    unfold M
    simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul]
    module
  constructor
  · rw [segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,(hleft t).symm⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨2*t,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      rw [hleft]
      congr 1
      ring
  · rw [segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(1+t)/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,(hright t).symm⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨2*t-1,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      rw [hright]
      congr 1
      ring

theorem midpoint_properEdgeSplit (A B : Point3) (h : A ≠ B) :
    ProperEdgeSplit A (AffineMap.lineMap A B (1/2 : ℝ)) B := by
  let F : ℝ → Point3 := AffineMap.lineMap A B
  let M := F (1/2)
  have hi : Function.Injective F := AffineMap.lineMap_injective ℝ h
  have hA : F 0 = A := AffineMap.lineMap_apply_zero A B
  have hB : F 1 = B := AffineMap.lineMap_apply_one A B
  obtain ⟨L,R⟩ := midpoint_segment_pieces A B
  change ProperEdgeSplit A M B
  constructor
  · intro he
    have hh := hi (he.trans hA.symm)
    norm_num at hh
  · intro he
    have hh := hi (he.trans hB.symm)
    norm_num at hh
  · intro hz
    rw [L] at hz
    obtain ⟨t,ht,he⟩ := hz
    have h := hi (he.trans hB.symm)
    linarith [ht.2]
  · intro hz
    rw [R] at hz
    obtain ⟨t,ht,he⟩ := hz
    have h := hi (he.trans hA.symm)
    linarith [ht.1]
  · intro z hz hw
    rw [L] at hz
    rw [R] at hw
    obtain ⟨s,hs,rfl⟩ := hz
    obtain ⟨t,ht,hst⟩ := hw
    have he := hi hst
    have hm : s = 1/2 := by linarith [hs.2,ht.1]
    exact congrArg F hm

theorem independent_properEdgeSplit (A M B : Point3)
    (h : AffineIndependent ℝ ![A,M,B]) : ProperEdgeSplit A M B := by
  have hl := h.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hr := h.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hB : AffineIndependent ℝ ![B,A,M] := by
    let e : Fin 3 ≃ Fin 3 := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
    convert h.comp_embedding (e.toEmbedding) using 1
    funext i
    fin_cases i <;> rfl
  refine ⟨hl,hr,three_point_vertex_avoids_edge _ hB,three_point_vertex_avoids_edge _ h,?_⟩
  exact fun z hz hw => independent_adjacent_edges_meet_only_at ![A,M,B] h
    (a := 0) (b := 1) (c := 2) (by decide) hz hw

theorem closingTriangle_volume_scale (A B C z : Point3) (s : ℝ) :
    trianglePlaneValue A B (AffineMap.lineMap (AffineMap.lineMap A B (1/2 : ℝ)) C s) z =
      s*trianglePlaneValue A B C z := by
  simp only [trianglePlaneValue,AffineMap.lineMap_apply_module,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,scalarTriple,Pi.sub_apply]
  ring

/-- The midpoint and moved vertices are always proper splits of the two branches. -/
theorem closingTriangle_split (A B C z : Point3) (hAB : A ≠ B)
    (hz : trianglePlaneValue A B C z ≠ 0) (s : unitInterval) :
    ProperEdgeSplit A (AffineMap.lineMap (AffineMap.lineMap A B (1/2 : ℝ)) C (s:ℝ)) B := by
  let M := AffineMap.lineMap (AffineMap.lineMap A B (1/2 : ℝ)) C (s:ℝ)
  change ProperEdgeSplit A M B
  by_cases hs : (s:ℝ) = 0
  · simpa [M,hs] using midpoint_properEdgeSplit A B hAB
  have hv : trianglePlaneValue A B M z ≠ 0 := by
    unfold M
    rw [closingTriangle_volume_scale]
    exact mul_ne_zero hs hz
  have hdet : crossProduct (M-A) (B-A) ≠ 0 := by
    intro h
    apply hv
    have he : scalarTriple (M-A) (B-A) (z-A) = -trianglePlaneValue A B M z := by
      simp only [trianglePlaneValue,scalarTriple]; ring
    have hz' : scalarTriple (M-A) (B-A) (z-A) = 0 := by
      rw [← normalValue_cross_eq_scalarTriple,h]
      simp [normalValue]
    linarith
  exact independent_properEdgeSplit A M B (affineIndependent_of_triple_normal_ne_zero A M B hdet)

theorem numberedPolygon_midpoint_trace (hn : 3 ≤ k+1) (p : Fin (k+1) → Point3) :
    (numberedPolygon (show 3 ≤ k+2 by omega)
      (Fin.snoc p (AffineMap.lineMap (p (Fin.last k)) (p 0) (1/2 : ℝ)))).trace =
      (numberedPolygon hn p).trace := by
  rw [numberedPolygon_snoc_trace hn]
  have hm := midpoint_segment_pieces (p (Fin.last k)) (p 0)
  dsimp only at hm
  rw [hm.1,hm.2,← image_union]
  have he : Icc (0:ℝ) (1/2) ∪ Icc (1/2:ℝ) 1 = Icc 0 1 := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact ⟨hx.1,by linarith [hx.2]⟩
      · exact ⟨by linarith [hx.1],hx.2⟩
    · intro hx
      rcases le_total x (1/2) with h | h
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨h,hx.2⟩
  rw [he,← segment_eq_image_lineMap]
  ext z
  constructor
  · rintro (⟨i,_,hi⟩ | h)
    · exact ⟨i,hi⟩
    · refine ⟨Fin.last k,?_⟩
      simpa only [numberedPolygon,finRotate_old_last] using h
  · rintro ⟨i,hi⟩
    by_cases h : i = Fin.last k
    · subst i
      exact Or.inr (by simpa only [numberedPolygon,finRotate_old_last] using hi)
    · exact Or.inl ⟨i,h,hi⟩

/-- A point sufficiently close to the last vertex can be inserted across
an empty triangle. The whole motion is ambient and retains all old vertices. -/
theorem closingEdge_padding_radius (hn : 3 ≤ k+1) (p : Fin (k+1) → Point3)
    (hs : (numberedPolygon hn p).HasSimpleEdges) :
    ∃ ε > 0, ∀ c : Point3, ‖c-p (Fin.last k)‖ < ε →
      (∀ i : Fin (k+1), i ≠ Fin.last k → i ≠ 0 →
        trianglePlaneValue (p (Fin.last k)) (p 0) c (p i) ≠ 0) →
      (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p c)).HasSimpleEdges ∧
      TraceAmbientRelated (numberedPolygon hn p).trace
        (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p c)).trace := by
  obtain ⟨ε,hε,sep⟩ := closingEdge_uniform_separation hn p hs
  refine ⟨ε,hε,?_⟩
  intro c hc hplane
  let a := Fin.last k
  let A := p a
  let B := p 0
  let M := AffineMap.lineMap A B (1/2 : ℝ)
  let C (s : unitInterval) := AffineMap.lineMap M c (s:ℝ)
  let q (s : unitInterval) : Fin (k+2) → Point3 := Fin.snoc p (C s)
  let N := numberedPolygon (show 3 ≤ k+2 by omega) (q 0)
  have hA0 : a ≠ (0 : Fin (k+1)) := by
    intro h
    have h₂ := congrArg Fin.val h
    simp [a] at h₂
    omega
  have hNext0 : finRotate (k+1) 0 ≠ a := by
    intro h
    have h' := congrArg Fin.val h
    have h01 : (finRotate (k+1) 0).val = 1 := by simp [Nat.mod_eq_of_lt (show 1<k+1 by omega)]
    rw [h01] at h'
    change 1 = k at h'
    omega
  have hNextNe0 (i : Fin (k+1)) (hi : i ≠ a) : finRotate (k+1) i ≠ 0 := by
    intro h
    exact hi ((finRotate _).injective (h.trans (finRotate_old_last k).symm))
  have hB0 : A ≠ B := hs.1.ne hA0
  have hother := hplane _ hNext0 (hNextNe0 0 hA0.symm)
  have allsimple (s : unitInterval) : (N.withPoints (q s)).HasSimpleEdges := by
    let H := C s
    obtain ⟨hH,hnear⟩ := closingTriangle_controlled A B c s
    have hp : ProperEdgeSplit A H B := closingTriangle_split A B c _ hB0 hother s
    have hzv := trianglePlaneValue_vertices A B c
    have hh (i : Fin (k+1)) (hi : i ≠ a) (z : Point3)
        (hz : z ∈ segment ℝ A H ∪ segment ℝ H B)
        (hz' : z ∈ segment ℝ (p i) (p (finRotate (k+1) i))) :
        (finRotate (k+1) i = a ∧ z = A) ∨ (i = 0 ∧ z = B) := by
      have heq : trianglePlaneValue A B c z = 0 := by
        rcases hz with h | h
        · exact trianglePlaneValue_on_segment hzv.1 hH h
        · exact trianglePlaneValue_on_segment hH hzv.2.1 h
      by_cases hi0 : i = 0
      · subst i
        exact Or.inr ⟨rfl,trianglePlaneValue_segment_hits_endpoint hzv.2.1 hother hz' heq⟩
      by_cases hin : finRotate (k+1) i = a
      · rw [hin,segment_symm] at hz'
        exact Or.inl ⟨hin,trianglePlaneValue_segment_hits_endpoint hzv.1
          (hplane i hi hi0) hz' heq⟩
      obtain ⟨z',hzNear,hnorm⟩ := hnear z hz
      exact ((not_le_of_gt hc) ((sep i hi hi0 hin z' hzNear z hz').trans
        (by simpa [norm_sub_rev z' z] using hnorm))).elim
    change (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p H)).HasSimpleEdges
    refine numberedPolygon_snoc_simple hn p H hs ?_ hp.intersection ?_ ?_
    · intro i he
      by_cases hi : i = a
      · exact hp.left_ne (he.trans (congrArg p hi))
      by_cases hi0 : i = 0
      · exact hp.right_ne (he.trans (congrArg p hi0))
      have hz : p i ∈ segment ℝ A H := he ▸ right_mem_segment ℝ A H
      rcases hh i hi (p i) (Or.inl hz) (left_mem_segment ℝ _ _) with h | h
      · exact hi (hs.1 h.2)
      · exact hi0 h.1
    · intro i hi z hz hz'
      rcases hh i hi z (Or.inl hz) hz' with h | h
      · exact h
      · exact (hp.left_avoids (h.2 ▸ hz)).elim
    · intro i hi z hz hz'
      rcases hh i hi z (Or.inr hz) hz' with h | h
      · exact (hp.right_avoids (h.2 ▸ hz)).elim
      · exact h
  have hq (i : Fin (k+2)) : Continuous (fun s => q s i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [q,Fin.snoc_last,C]
      exact (AffineMap.lineMap_continuous : Continuous (AffineMap.lineMap M c : ℝ → Point3)).comp
        (continuous_subtype_val : Continuous (fun t : unitInterval => t.val))
    · simp only [q,Fin.snoc_castSucc]
      exact continuous_const
  have hone : C 1 = c := AffineMap.lineMap_apply_one _ _
  have hzero : C 0 = M := AffineMap.lineMap_apply_zero _ _
  obtain ⟨F,hF⟩ := N.simple_motion_extends_ambient q hq allsimple
  have hrel : AmbientRelated ((N.withPoints (q 0)).realization)
      ((N.withPoints (q 1)).realization) := ⟨F,hF 1⟩
  have ht := N.motionTraceAmbientRelated (q 0) (q 1) hrel
  have he0 : (N.withPoints (q 0)).trace = (numberedPolygon hn p).trace := by
    change (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p (C 0))).trace = _
    rw [hzero]
    exact numberedPolygon_midpoint_trace hn p
  have he1 : (N.withPoints (q 1)) =
      numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p c) := by
    change numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p (C 1)) = _
    rw [hone]
  rw [he0,he1] at ht
  exact ⟨he1 ▸ allsimple 1,ht⟩

end
end KnotRemanence
