import PullTransport
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit FreshPackets
noncomputable section
variable {G : Type*} [AddCommGroup G]

def read (f : Node → G) (W : GPVPositionedWord) (sg : ℕ → Bool) : G := by
  classical exact if ho : W.Ordered then f (⟨W,ho⟩,sg) else 0

@[simp] theorem read_ordered (f : Node → G) (W : OrderedWord) (sg : ℕ → Bool) :
    read f W.1 sg = f (W,sg) := by simp [read,W.2]

theorem total_step (rule : Rule) (d : ℕ) (all : Bool) (X : Node) (m : FirstMove X.1.1)
    (F : GPVPositionedWord → (ℕ → Bool) → G) :
    total (children rule d all X m) (fun Y => F Y.1.1 Y.2) =
      stepValue d all (fun _ a => if X.2 a then 1 else -1) (fun _ _ _ _ => (chart rule X.2 m).pairing)
        X.1 (fun P => F P (outputSigns m X.1.1 X.2 (chart rule X.2 m).leftSign (chart rule X.2 m).rightSign)) := by
  unfold total children stepValue
  rw [reduction_step_of_firstMove m]
  simp only [List.map_map]; rfl

def Natural (f : Node → G) : Prop :=
  ∀ (X Y : Node) (r : Equiv.Perm ℕ), Rel X.1.1 Y.1.1 X.2 Y.2 r → f X = f Y

theorem read_congr {f : Node → G} (nf : Natural f) {W V : GPVPositionedWord} (ho : W.Ordered)
    (hv : V.Ordered) {sg tg : ℕ → Bool} {r : Equiv.Perm ℕ} (h : Rel W V sg tg r) :
    read f W sg = read f V tg := by
  simpa [read,ho,hv] using nf (⟨W,ho⟩,sg) (⟨V,hv⟩,tg) r h

private theorem packet_image (r : Equiv.Perm ℕ) (all : Bool) (a u v : ℕ) :
    (packetChoices all a u v).image (Finset.image r) = packetChoices all (r a) (r u) (r v) := by
  cases all
  · simp [packetChoices]
  · ext t
    simp only [packetChoices,ite_true,mem_image,mem_erase,mem_powerset]
    constructor
    · rintro ⟨s,⟨hne,hs⟩,rfl⟩
      exact ⟨by simpa,by simpa using image_mono (f := ⇑r) hs⟩
    · rintro ⟨hne,ht⟩
      refine ⟨t.image r.symm,⟨by simpa,?_⟩,?_⟩
      · simpa using image_mono (f := ⇑r.symm) ht
      · ext; simp

theorem total_natural {f : Node → G} (nf : Natural f) (rule : Rule) (d : ℕ) (all : Bool)
    (X Y : Node) {r : Equiv.Perm ℕ} (rel : Rel X.1.1 Y.1.1 X.2 Y.2 r) (m : FirstMove X.1.1) :
    total (children rule d all X m) f = total (children rule d all Y (rel.move m)) f := by
  classical
  obtain ⟨⟨W,ho⟩,sg⟩ := X
  obtain ⟨⟨V,hv⟩,tg⟩ := Y
  change Rel W V sg tg r at rel
  change FirstMove W at m
  have cap : W.chordLabels.card = V.chordLabels.card := by rw [← rel.ch_image,card_image_of_injective _ r.injective]
  cases m with
  | arrow a ha back first =>
    let rwNode : Node := (⟨W.reverse a,reverse_ordered ho a⟩,BackwardSplit.changedSigns sg a)
    let rvNode : Node := (⟨V.reverse (r a),reverse_ordered hv _⟩,BackwardSplit.changedSigns tg (r a))
    have hr := nf rwNode rvNode r (rel.reverse_pair ha)
    have hs := nf (⟨W.singularize a,singularize_ordered ho ha⟩,BackwardSplit.changedSigns sg a)
      (⟨V.singularize (r a),singularize_ordered hv ((rel.arr _).mp ha)⟩,BackwardSplit.changedSigns tg (r a)) r
      (rel.singular_pair ha)
    dsimp [rwNode,rvNode] at hr
    simp only [total,children,Rel.move,FirstMove.branches,chart,outputSigns,cap,rel.sign a (.inl ha)]
    split <;> simp [hr,hs]
  | chord a c e ha hc hb hi hf =>
    obtain ⟨q,h,old,hz,hw⟩ := rel.align_fresh
    have ea := old a (.inl ha)
    have ec := old c (.inr hc)
    let chartW := rule (germ W sg a c e)
    have chartEq : rule (germ V tg (r a) (r c) e) = chartW := congrArg rule (rel.germ_eq ha hc e).symm
    let X : Node := (⟨W,ho⟩,sg)
    let Y : Node := (⟨V,hv⟩,tg)
    let m : FirstMove W := .chord a c e ha hc hb hi hf
    have read_eq : (fun Z : Node => read f Z.1.1 Z.2) = f := funext (fun Z => read_ordered _ _ _)
    rw [← read_eq,total_step rule d all X m (read f),total_step rule d all Y (rel.move m) (read f)]
    unfold m
    simp only [Rel.move,chart,outputSigns,chartEq]
    rw [chord_stepValue ho ha hc hb hi hf,chord_stepValue hv ((rel.arr _).mp ha)
      ((rel.ch _).mp hc) ((rel.lt _ (.inl ha) _ (.inr hc) e false).mp hb) _ (rel.first (.inr hc) hf)]
    · have packets := packet_image q all a W.fresh (W.fresh+1)
      rw [ea,hz,hw] at packets
      rw [← packets,sum_image (Finset.image_injective q.injective).injOn]
      apply sum_congr rfl
      intro t ht
      have sub := mem_packetChoices_subset ht
      have hrel := h.pull_pair ha hc hz hw e chartW.pairing chartW.leftSign chartW.rightSign t sub
      rw [ea,ec] at hrel
      have left := pull_ordered (pairing := chartW.pairing) W ho ha hc (W.fresh_not_mem 0) (W.fresh_not_mem 1) (by omega) sub hb
        (fun he => by subst e; exact ho.tail_remote_after ha hc hb hi)
      have hsub := mem_packetChoices_subset (packets ▸ mem_image_of_mem (Finset.image q) ht)
      dsimp only [X,Y]
      rw [chartEq]
      apply read_congr nf left _ hrel
      apply pull_ordered V hv ((rel.arr _).mp ha) ((rel.ch _).mp hc) (V.fresh_not_mem 0) (V.fresh_not_mem 1)
        (by omega) hsub ((rel.lt _ (.inl ha) _ (.inr hc) e false).mp hb)
      intro he; subst e
      exact (rel.lt _ (.inr hc) _ (.inl ha) false true).mp (ho.tail_remote_after ha hc hb hi)
    · intro j hj u hh
      obtain ⟨k,rfl⟩ := r.surjective j
      have hk := (rel.active k).mpr hj
      exact hi k hk u ⟨(rel.lt a (.inl ha) k hk e u).mpr hh.1,(rel.lt k hk c (.inr hc) u false).mpr hh.2⟩

/-- Finite iterations commute with renaming and arbitrary increasing spacing.
Well-foundedness then identifies their eventual value with the recursive weight. -/
def iter (rule : Rule) (d : ℕ) (tbl : SignedDiagram → G) : ℕ → Node → G
  | 0, _ => 0
  | n+1, X => by
    classical
    exact if h : X.1.1.Terminal then boundary tbl X else
      total (children rule d true X (Classical.choice (X.1.1.exists_firstMove h))) (iter rule d tbl n)

theorem iter_natural (rule : Rule) (d : ℕ) (tbl : SignedDiagram → G) (n : ℕ) :
    Natural (iter rule d tbl n) := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih =>
    intro X Y r h
    by_cases term : X.1.1.Terminal
    · have vt := h.terminal.mp term
      simp only [iter,term,vt,dite_true,boundary]
      have eq : X.1.1.arrows = ∅ ↔ Y.1.1.arrows = ∅ := by rw [← h.arr_image]; simp
      simp only [eq,bare,h.bare_eq]
    · have vt := mt h.terminal.mpr term
      simp only [iter,term,vt,dite_false]
      have hs := firstMove_subsingleton Y.1.2
      exact (total_natural ih rule d true X Y h _).trans (by rw [hs.elim (h.move _) (Classical.choice _)])

theorem iter_stable (rule : Rule) (d : ℕ) (tbl : SignedDiagram → G) (X : Node) :
    ∃ N, ∀ n ≥ N, iter rule d tbl n X = rawWeight rule d tbl X := by
  classical
  induction X using (wf d).induction with
  | h X ih =>
    by_cases ht : X.1.1.Terminal
    · refine ⟨1,?_⟩; intro n hn; cases n with
      | zero => omega
      | succ n => simp [iter,ht,raw_terminal rule d tbl X ht]
    · let m := Classical.choice (X.1.1.exists_firstMove ht)
      let kids := children rule d true X m
      choose N hN using fun z : kids.toFinset => ih z.val.2 (child_prior (List.mem_toFinset.mp z.property))
      let bound := Finset.univ.sup N
      refine ⟨bound+1,?_⟩
      intro n hn
      cases n with
      | zero => omega
      | succ n =>
        rw [raw_step rule d tbl X m]
        simp only [iter,ht,dite_false]
        unfold total
        apply congrArg List.sum
        apply List.map_congr_left
        intro y hy
        let z : kids.toFinset := ⟨y,List.mem_toFinset.mpr hy⟩
        have leB : N z ≤ bound := Finset.le_sup (mem_univ z)
        rw [hN z n (by omega)]

theorem raw_natural (rule : Rule) (d : ℕ) (tbl : SignedDiagram → G) :
    Natural (rawWeight rule d tbl) := by
  intro X Y r h
  obtain ⟨a,ha⟩ := iter_stable rule d tbl X
  obtain ⟨b,hb⟩ := iter_stable rule d tbl Y
  rw [← ha (max a b) (le_max_left ..),← hb (max a b) (le_max_right ..)]
  exact iter_natural rule d tbl _ X Y r h

end
end KnotRemanence.GPVPositionedWord.Weight
