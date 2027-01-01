import R5ZSiteRunLift

/-! 任意下闭截断及全族的双向实头配对。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSiteRun
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5ZHeadWF (yFace bFace)

def HY (h : Word) := R5ZZoneYRun.RealHead h ∧ ∃ n, h = y n
def HB (h : Forest) := R5ZZoneBTRun.RealHead h ∧ ∃ n, h = b n

def send : WeakMap := fun h _ =>
  let n := h.length - 1
  if h = y n then some (b n) else none

def back : OrdinaryMap := fun h _ =>
  let n := h.cols.length - 1
  if h = b n then some (y n) else none

theorem send_eq (n : ℕ) : ∀ f, weak.applyBlock send f (y n) = some (b n) := by
  intro f
  rw [applyBlock,emptyY];change send (y n) [] = _
  simp [send,y]

theorem back_eq (n : ℕ) : ∀ f, ordinary.applyBlock back f (b n) = some (y n) := by
  intro f
  rw [applyBlock,emptyB];change back (b n) [] = _
  simp [back,b,BTBMS.Tree.cols]

section
variable {α β : Type} [LinearOrder α] [LinearOrder β] {p : ℕ → α} {t : ℕ → β}
  {H : α → Prop} {K : β → Prop} {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
  {g : BlockMap α β}

private theorem indexed (i : StrictMono p) (j : StrictMono t) (v : ∀ n, K (t n))
    (z : ∀ n, r.support (t n) = []) (a : ∀ n f, q.applyBlock g f (p n) = some (t n)) :
    BlockLaw q N (fun h => H h ∧ ∃ n, h = p n) r M (fun h => K h ∧ ∃ n, h = t n) g where
  valid := by
    rintro _ ⟨_,n,rfl⟩ f _
    exact ⟨_,a n f,⟨v n,n,rfl⟩,by rw [z];simp⟩
  lt := by
    rintro _ _ ⟨_,n,rfl⟩ ⟨_,m,rfl⟩ l f _ _ _ u w
    obtain rfl := Option.some.inj (u.symm.trans (a n f))
    obtain rfl := Option.some.inj (w.symm.trans (a m f))
    exact j (i.lt_iff_lt.mp l)
end

variable {g : WeakMap} {j : OrdinaryMap}

theorem pair_of_values (l : ∀ n f, weak.applyBlock g f (y n) = some (b n))
    (r : ∀ n f, ordinary.applyBlock j f (b n) = some (y n)) :
    Pair weak Y HY ordinary B HB g j := by
  refine ⟨indexed monoY monoB (fun n => (realB n).1) emptyB l,indexed monoB monoY realY emptyY r,?_⟩
  rintro _ ⟨_,n,rfl⟩ f _ _ e k _
  obtain rfl := Option.some.inj (e.symm.trans (l n f));exact r n k

theorem headPair : Pair weak Y HY ordinary B HB send back := pair_of_values send_eq back_eq

theorem on_runs {f : Heads.Forward} {k : Heads.Backward}
    (l : ∀ n, f (y n) = some (b n)) (r : ∀ n, k (b n) = some (y n)) :
    Pair weak Y HY ordinary B HB (yFace.alphabet bFace f) (bFace.alphabet yFace k) :=
  pair_of_values
    (fun n => LiftRun.empty_head Heads.weak_model Heads.ordinary_model (realY n) (realB n).1
      (emptyY n) (emptyB n) (l n))
    (fun n => LiftRun.empty_head Heads.ordinary_model Heads.weak_model (realB n).1 (realY n)
      (emptyB n) (emptyY n) (r n))

theorem beforeY {h : Word} (v : R5ZZoneYRun.RealHead h) (n : ℕ) :
    h < y n ↔ ∃ m < n, h = y m := by
  refine ⟨fun l => ?_,by rintro ⟨m,t,rfl⟩;exact monoY t⟩
  obtain ⟨m,rfl⟩ := (headsY v).mpr (l.trans ((headsY (realY n)).mp ⟨n,rfl⟩))
  exact ⟨m,monoY.lt_iff_lt.mp l,rfl⟩

theorem beforeB {h : Forest} (v : R5ZZoneBTRun.RealHead h) (n : ℕ) :
    h < b n ↔ ∃ m < n, h = b m := by
  refine ⟨fun l => ?_,by rintro ⟨m,t,rfl⟩;exact monoB t⟩
  obtain ⟨m,rfl⟩ := (headsB v).mpr (l.trans ((headsB (realB n).1).mp ⟨n,rfl⟩))
  exact ⟨m,monoB.lt_iff_lt.mp l,rfl⟩

open LiftRun (ClosedHead cap_pair)

theorem pair_through (l : ∀ n f, weak.applyBlock g f (y n) = some (b n))
    (r : ∀ n f, ordinary.applyBlock j f (b n) = some (y n)) (n : ℕ) :
    Pair weak Y (ClosedHead R5ZZoneYRun.RealHead (y n)) ordinary B
      (ClosedHead R5ZZoneBTRun.RealHead (b n)) g j := by
  induction n with
  | zero =>
    have p : Pair weak Y (fun _ => False) ordinary B (fun _ => False) g j :=
      ⟨⟨fun _ h => h.elim,fun _ _ h => h.elim⟩,⟨fun _ h => h.elim,fun _ _ h => h.elim⟩,fun _ h => h.elim⟩
    apply cap_pair p _ _ (realY 0) (realB 0).1 (emptyY 0) (emptyB 0) (l 0) (r 0)
    · exact fun _ => iff_false_intro (by rintro ⟨v,h⟩;obtain ⟨_,a,_⟩ := (beforeY v 0).mp h;omega) |>.symm
    · exact fun _ => iff_false_intro (by rintro ⟨v,h⟩;obtain ⟨_,a,_⟩ := (beforeB v 0).mp h;omega) |>.symm
  | succ n ih =>
    apply cap_pair ih _ _ (realY _) (realB _).1 (emptyY _) (emptyB _) (l _) (r _)
    · intro d;apply and_congr_right;intro v
      refine ⟨fun h => h.trans_lt (monoY (Nat.lt_succ_self _)),fun h => ?_⟩
      obtain ⟨m,k,rfl⟩ := (beforeY v _).mp h
      exact monoY.monotone (Nat.le_of_lt_succ k)
    intro d;apply and_congr_right;intro v
    refine ⟨fun h => h.trans_lt (monoB (Nat.lt_succ_self _)),fun h => ?_⟩
    obtain ⟨m,k,rfl⟩ := (beforeB v _).mp h
    exact monoB.monotone (Nat.le_of_lt_succ k)
end R5ZSiteRun
