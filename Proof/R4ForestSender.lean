import BTBMS.Plan.U2
import R4ForestFiber

/-! Reach a selected sender by following consecutive physical responses. -/
set_option autoImplicit false
namespace R4Forest
open BTBMS BTBMS.Scan BTBMS.Closure

/-- A one-slot change. The query is computed from the actual keys of the full prefix. -/
structure Exit where
  E : Forest
  src : InL E
  c : ColAddr
  col : c ∈ E.colAddrs
  k : Nat
  m : Nat
  before : (parents E c)[k]? = some m

namespace Exit
variable (F : Exit)

def query := cutQuery (actualKeys F.E F.c) (F.k + 1)
def target := (parents F.E F.c)[F.k + 1]?
def reply := respEdge F.E (actualKeys F.E) F.c F.query
abbrev reaches := Path F.E (actualKeys F.E) F.c F.query
abbrev emptyPath := Path F.E (actualKeys F.E) F.c []

theorem path {z : Nat} (hz : F.target = some z) : F.reaches F.m z := by
  have h := F.src.2.2.2.1 F.c F.col (F.k + 1) z hz
  simpa only [reaches, query, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, F.before, Option.getD_some]
    using h

theorem nest {y : Nat} (h : F.reaches F.m y) : F.emptyPath F.m y :=
  path_nesting_path F.src.1 F.src.2.2.2.1 F.c (by constructor)
    (cutQuery_noninc _ _) (nil_le_list _) h

/-- If the desired target is strictly earlier and we have not sent to it yet,
the very next genuine response still reaches it. -/
theorem follow {x y : Nat} (next : F.reply x = some y)
    (more : F.reply x ≠ F.target)
    (inside : ∀ z, F.target = some z → z < x ∧ F.reaches x z) :
    ∀ z, F.target = some z → z < y ∧ F.reaches y z := by
  intro z hz
  obtain ⟨lt, hz'⟩ := inside z hz
  rcases Relation.ReflTransGen.cases_head hz' with rfl | ⟨w, e, rest⟩
  · exact (lt_irrefl _ lt).elim
  have out : F.reply x = some w := (edge_iff ..).mp e
  obtain rfl := Option.some.inj (next.symm.trans out)
  exact ⟨(path_le F.src.1 rest).lt_of_ne (by rintro rfl; exact more (next.trans hz.symm)), rest⟩

variable {I R L K S : Type} [LinearOrder I] [OrderBot I] [LinearOrder L]
  [LinearOrder K] [LinearOrder S]

/-- Local data on one frozen history. `mark` only tracks selected records.
`ordered` is required just for the target and actual response on this history. -/
structure Track (T : Table R L K S) (D : Tails I R) (b a : L) (t : R) where
  label : Option Nat → L
  old : label (some F.m) = a
  current : label F.target = T.name t
  mark : Nat → R → Prop
  mother : ∃ r, mark F.m r
  chosen : ∀ x r, mark x r → T.selected D r
  aligned : ∀ x r, mark x r → T.name r = label (F.reply x)
  earlier : ∀ x r y, mark x r → F.reply x = some y → b < T.name r → ∃ s, mark y s
  ordered : ∀ x r y, mark x r → F.reply x = some y →
    (∀ z, F.target = some z → z < y) → label F.target < label (some y)

variable {F} {T : Table R L K S} {D : Tails I R} {b a : L} {t : R}

theorem Track.sender (h : F.Track T D b a t) (lo : b ≤ T.name t) (drop : T.name t < a) :
    ∃ x r, h.mark x r ∧ F.reaches F.m x ∧ F.reply x = F.target := by
  suffices ∀ x, F.reaches F.m x → (∃ r, h.mark x r) →
      (∀ z, F.target = some z → z < x ∧ F.reaches x z) →
      ∃ y s, h.mark y s ∧ F.reaches F.m y ∧ F.reply y = F.target by
    apply this F.m .refl h.mother
    intro z hz
    refine ⟨(path_le F.src.1 (F.path hz)).lt_of_ne ?_, F.path hz⟩
    rintro rfl
    rw [← h.current, hz, h.old] at drop
    exact lt_irrefl _ drop
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rintro route ⟨r, marked⟩ inside
    by_cases done : F.reply x = F.target
    · exact ⟨x, r, marked, route, done⟩
    cases nxt : F.reply x with
    | none =>
      cases eq : F.target with
      | none => exact (done (nxt.trans eq.symm)).elim
      | some z =>
        obtain ⟨lt, path⟩ := inside z eq
        rcases Relation.ReflTransGen.cases_head path with rfl | ⟨y, e, _⟩
        · exact (lt_irrefl _ lt).elim
        have eq' : F.reply x = some y := (edge_iff ..).mp e
        rw [nxt] at eq'
        contradiction
    | some y =>
      have e : Edge F.E (actualKeys F.E) F.c F.query x y := (edge_iff ..).mpr nxt
      have rem := F.follow nxt done inside
      have lt : b < T.name r := by
        rw [h.aligned x r marked, nxt]
        exact lt_of_le_of_lt lo (h.current ▸ h.ordered x r y marked nxt fun z hz => (rem z hz).1)
      exact ih y (edge_lt F.src.1 e) (route.tail e) (h.earlier x r y marked nxt lt) rem

/-- The remaining forest comparisons are kept separate: physical size uses the
empty-query path, while the same-exit lemma uses the entire consumed query. -/
structure Comparison (T : Table R L K S) (D : Tails I R) (b a : L) (t : R) where
  exit : Exit
  track : exit.Track T D b a t
  nested : ∀ x r, track.mark x r → exit.emptyPath exit.m x → T.size t < T.size r
  sameExit : ∀ x r, track.mark x r → exit.reaches exit.m x → exit.reply x = exit.target →
    T.key t < T.key r

theorem special_physical {d : I → R} (m : T.Moved D a d) (least : T.leastBad D b)
    (localData : ∀ i, T.name (d i) < a → Nonempty (Comparison T D b a (d i))) :
    T.candidate D a d := by
  apply m.special least
  intro i lo drop
  obtain ⟨data⟩ := localData i drop
  obtain ⟨x, r, mark, route, out⟩ := data.track.sender lo drop
  exact ⟨r, data.track.chosen x r mark,
    (data.track.aligned x r mark).trans (by rw [out, data.track.current]),
    data.sameExit x r mark route out, data.nested x r mark (data.exit.nest route)⟩

#print axioms path
#print axioms Track.sender
#print axioms special_physical
end Exit
end R4Forest
