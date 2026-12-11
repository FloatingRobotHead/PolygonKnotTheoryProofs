import UniformWeights
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit
noncomputable section
variable {G : Type*} [AddCommGroup G]

/-- Erase the ordinary arrows before comparing terminal values. The remaining
class retains every chord sign and the full order of the chord endpoints. -/
def DescendingLaw (real : Node → G → Prop) : Prop :=
  ∀ X Y x y, real X x → real Y y → X.1.1.Terminal → Y.1.1.Terminal → bare X = bare Y → x = y

def reversal (X : Node) (a : ℕ) : Node :=
  (⟨X.1.1.reverse a,reverse_ordered X.1.2 a⟩,BackwardSplit.changedSigns X.2 a)
def singularization (X : Node) {a : ℕ} (ha : a ∈ X.1.1.arrows) : Node :=
  (⟨X.1.1.singularize a,singularize_ordered X.1.2 ha⟩,BackwardSplit.changedSigns X.2 a)

/-- At the first backward arrow, switching and singularizing give the signed
skein difference below capacity. At capacity, switching preserves the value. -/
def BackwardLaw (real : Node → G → Prop) (d : ℕ) : Prop :=
  ∀ X z, real X z → X.1.1.chordLabels.card ≤ d → ∀ a (ha : a ∈ X.1.1.arrows),
    X.1.1.forward a = false → (∀ n, X.1.1.BadPosition n → X.1.1.pos (a,false) ≤ n) →
    if X.1.1.chordLabels.card < d then
      ∃ x y, real (reversal X a) x ∧ real (singularization X ha) y ∧
        x + (if X.2 a then (1:ℤ) else -1) • y = z
    else real (reversal X a) z

def fullPull (rule : Rule) (X : Node) {a c : ℕ} {e : Bool} (ha : a ∈ X.1.1.arrows)
    (hc : c ∈ X.1.1.chordLabels) (hb : X.1.1.pos (a,e) < X.1.1.pos (c,false))
    (hi : ∀ i, X.1.1.Active i → ∀ f, ¬(X.1.1.pos (a,e)<X.1.1.pos (i,f) ∧ X.1.1.pos (i,f)<X.1.1.pos (c,false))) :
    Node :=
  let C := rule (germ X.1.1 X.2 a c e)
  let W := X.1.1
  (⟨branch W a c e C.pairing (packet W a),pull_ordered W X.1.2 ha hc (W.fresh_not_mem 0)
    (W.fresh_not_mem 1) (by omega) (Finset.Subset.refl _) hb
    (fun h => by subst e; exact X.1.2.tail_remote_after ha hc hb hi)⟩,
    branchSigns W X.2 C.leftSign C.rightSign)

/-- A physical strand pull must realize the full three-arrow branch with the
same singular value. It makes no geometric demand on the seven virtual subsets. -/
def PullLaw (real : Node → G → Prop) (rule : Rule) (d : ℕ) : Prop :=
  ∀ X z, real X z → X.1.1.chordLabels.card ≤ d → ∀ a c e (ha : a ∈ X.1.1.arrows)
    (hc : c ∈ X.1.1.chordLabels) (hb : X.1.1.pos (a,e) < X.1.1.pos (c,false))
    (hi : ∀ i, X.1.1.Active i → ∀ f, ¬(X.1.1.pos (a,e)<X.1.1.pos (i,f) ∧ X.1.1.pos (i,f)<X.1.1.pos (c,false))),
    (∀ n, X.1.1.BadPosition n → X.1.1.pos (c,false) ≤ n) →
      real (fullPull rule X ha hc hb hi) z

theorem geometry_of_local_laws {real : Node → G → Prop} {rule : Rule} {d : ℕ}
    (desc : DescendingLaw real) (back : BackwardLaw real d) (pull : PullLaw real rule d) :
    Geometry real rule d := by
  classical
  refine ⟨desc,?_⟩
  intro X z rz cap m
  cases m with
  | arrow a ha hb hf =>
    have law := back X z rz cap a ha hb hf
    split at law
    · rename_i low
      obtain ⟨x,y,rx,sy,val⟩ := law
      let F := fun Z : Node => if a ∈ Z.1.1.arrows then x else y
      have hr : F (reversal X a) = x := ite_eq_left ha
      have hs : F (singularization X ha) = y := ite_eq_right (notMem_erase a X.1.1.arrows)
      refine ⟨F,?_,?_⟩
      · intro u hu
        simp only [children,FirstMove.branches,low,ite_true,List.map_cons,List.map_nil,
          List.mem_cons,List.not_mem_nil,or_false,outputSigns] at hu
        rcases hu with rfl|rfl
        · change real (reversal X a) (F (reversal X a)); rwa [hr]
        · change real (singularization X ha) (F (singularization X ha)); rwa [hs]
      · simpa [children,total,FirstMove.branches,low,outputSigns,F,reverse,singularize,ha] using val
    · rename_i high
      refine ⟨fun _ => z,?_,?_⟩
      · intro u hu
        simp [children,FirstMove.branches,high,outputSigns] at hu
        subst u; exact law
      · simp [children,total,FirstMove.branches,high]
  | chord a c e ha hc hb hi hf =>
    let Y := fullPull rule X ha hc hb hi
    have result : real Y z := pull X z rz cap a c e ha hc hb hi hf
    let m := FirstMove.chord a c e ha hc hb hi hf
    have single : children rule d false X m = [(1,Y)] := by
      unfold children FirstMove.branches
      simp [m,packetChoices,fullPull,Y,branch,packet,chart,outputSigns]
      ext q
      simp [Subtype.ext_iff]
      exact Finset.mem_singleton.mp q.property
    refine ⟨fun _ => z,?_,?_⟩
    · intro u hu; rw [single] at hu
      obtain rfl := List.mem_singleton.mp hu; exact result
    · rw [single]; simp [total]

#print axioms geometry_of_local_laws
end
end KnotRemanence.GPVPositionedWord.Weight
