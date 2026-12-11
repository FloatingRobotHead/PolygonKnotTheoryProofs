import TrexagonCompat
import Trefoil.B07ExteriorCaps

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

private noncomputable def path (k : ℝ) (e : Bool) (t : Time) : Plane :=
  if e then (2*t.val,k*t.val) else (1+t.val,0)

private theorem path_cont (k : ℝ) (e : Bool) : Continuous (path k e) := by
  cases e <;> unfold path <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

private theorem path_inj (k : ℝ) (e : Bool) : Function.Injective (path k e) := by
  intro t s eq
  have h := congrArg Prod.fst eq
  apply Subtype.ext
  cases e <;> simp [path] at h <;> linarith only [h]

private theorem path_zero (k : ℝ) (e : Bool) : path k e 0=((face e).val,0) := by
  cases e <;> norm_num [path,face]

private theorem path_one (k : ℝ) (e : Bool) : path k e 1=(2,capLevel k e) := by
  cases e <;> norm_num [path,capLevel]

private theorem path_inside {k : ℝ} (kp : 0<k) (ks : k<1) (e : Bool) {t : Time} (h : t≠1) :
    ‖path k e t‖<2 := by
  have ht : t.val<1 := lt_of_le_of_ne t.property.2 (fun eq => h (Subtype.ext eq))
  have lo := t.property.1
  have prod0 := mul_nonneg kp.le lo
  have prod1 := (mul_le_of_le_one_right kp.le t.property.2).trans ks.le
  cases e
  · change max |1+t.val| |(0:ℝ)|<2; rw [max_lt_iff,abs_lt,abs_lt]; constructor <;> constructor <;> linarith
  · change max |2*t.val| |k*t.val|<2; rw [max_lt_iff,abs_lt,abs_lt]; constructor <;> constructor <;> linarith

private theorem paths_apart {k : ℝ} (kp : 0<k) (t s : Time) : path k false t≠path k true s := by
  intro eq
  have hy : 0=k*s.val := congrArg Prod.snd eq
  have hx : 1+t.val=2*s.val := congrArg Prod.fst eq
  have z := (mul_eq_zero.mp hy.symm).resolve_left kp.ne'
  linarith [t.property.1]

structure TubeDisks (P : TubeChart) where
  map : Bool → RoundDisk → Space
  emb : ∀ e, IsEmbedding (map e)
  disjoint : Disjoint (range (map false)) (range (map true))
  boundary : ∀ e w, map e (boundaryPoint w)=track P (face e).val w
  contact : ∀ e (t : Time) w, track P t.val w∈range (map e) ↔ t=face e

theorem disks_in_split_tube (dehn : NeatDehnLemma) (P : TubeChart) (ep : IsOpenEmbedding P)
    (split : SphereSeparated (range (track P 1)) (range (track P 0))) : Nonempty (TubeDisks P) := by
  obtain ⟨D⟩ := dehn P ep (exterior_filling_of_split P ep split)
  obtain ⟨C⟩ := caps_of_neat_disk P ep D
  let k := C.width
  have kp : 0<k := C.positive
  have ks : k<1 := C.small
  let strip (e : Bool) (p : Cylinder) := P (path k e p.1,p.2)
  let cap := C.map
  have ee (e : Bool) : IsEmbedding (strip e) := by
    have ct : Continuous (strip e) := ep.continuous.comp (((path_cont k e).comp continuous_fst).prodMk continuous_snd)
    apply (ct.isClosedEmbedding ?_).isEmbedding
    intro p q eq
    have pp := ep.injective eq
    exact Prod.ext (path_inj k e (congrArg Prod.fst pp)) (congrArg (fun q : Plane × Angle => q.2) pp)
  have ce (e : Bool) : IsEmbedding (cap e) := C.emb e
  have endeq (e : Bool) (w : Angle) : strip e (1,w)=cap e (boundaryPoint w) := by
    change P (path k e 1,w)=_
    rw [path_one]; exact (C.boundary e w).symm
  have cap_out (e : Bool) (z : RoundDisk) : cap e z∉tubeInterior P := C.exterior e z
  have only (e h : Bool) (z : RoundDisk) (p : Cylinder) (eq : cap e z=strip h p) : p.1=1 := by
    by_cases ht : p.1=1
    · exact ht
    · have hit : strip h p∈tubeInterior P := (interior_iff P ep _).mpr (path_inside kp ks h ht)
      exact False.elim (cap_out e z (eq.symm ▸ hit))
  have caps_disjoint : Disjoint (range (cap false)) (range (cap true)) := C.separate
  have strip_cap_apart (e h : Bool) (ne : e≠h) : Disjoint (range (strip e)) (range (cap h)) := by
    rw [disjoint_left]
    rintro x ⟨⟨t,w⟩,rfl⟩ ⟨z,eq⟩
    have ht : t=1 := only h e z (t,w) eq
    subst t
    have hit : cap h z=cap e (boundaryPoint w) := eq.trans (endeq e w)
    cases e <;> cases h
    · exact ne rfl
    · exact disjoint_left.mp caps_disjoint (mem_range_self (boundaryPoint w)) ⟨z,hit⟩
    · exact disjoint_left.mp caps_disjoint (mem_range_self z) ⟨boundaryPoint w,hit.symm⟩
    · exact ne rfl
  have strips_disjoint : Disjoint (range (strip false)) (range (strip true)) := by
    rw [disjoint_left]
    rintro x ⟨p,rfl⟩ ⟨q,eq⟩
    exact paths_apart kp p.1 q.1 (congrArg Prod.fst (ep.injective eq.symm))
  choose d ed dr db using fun e => cap_annulus (cap e) (ce e) (strip e) (ee e) (endeq e) (only e e)
  have bd (e : Bool) (w : Angle) : d e (boundaryPoint w)=track P (face e).val w := by
    rw [db]; change P (path k e 0,w)=_; rw [path_zero]; rfl
  refine ⟨⟨d,ed,?_,bd,?_⟩⟩
  · rw [dr,dr,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨caps_disjoint,(strip_cap_apart true false (by decide)).symm⟩,
      strip_cap_apart false true (by decide),strips_disjoint⟩
  · intro e t w
    constructor
    · rw [dr]; rintro (⟨z,hz⟩|⟨⟨s,v⟩,hs⟩)
      · exfalso; apply cap_out e z; rw [hz]
        apply (interior_iff P ep _).mpr
        change max |t.val| |(0:ℝ)|<2
        rw [abs_of_nonneg t.property.1,abs_zero,max_lt_iff]; constructor <;> linarith [t.property.2]
      · have eq : path k e s=(t.val,0) := congrArg Prod.fst (ep.injective hs)
        cases e
        · have hx : 1+s.val=t.val := congrArg Prod.fst eq
          exact Subtype.ext (by change t.val=1; linarith [s.property.1,t.property.2])
        · have hy : k*s.val=0 := congrArg Prod.snd eq
          have sz : s=0 := Subtype.ext ((mul_eq_zero.mp hy).resolve_left kp.ne')
          rw [sz,path_zero] at eq
          exact Subtype.ext (congrArg Prod.fst eq.symm)
    · rintro rfl; exact ⟨_,bd e w⟩

end
end TrexagonTransfer.BandAnnulus
