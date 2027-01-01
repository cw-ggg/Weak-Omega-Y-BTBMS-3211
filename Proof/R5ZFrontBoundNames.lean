import R5ZCantorLiftBridge
import R5ZTipDescentNative

/-! 按实际旧表还原升层词的下标。新号可以稀疏，先后由高头顺序决定。 -/
namespace R5ZFrontBound
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDescent (change change_on change_tag changed plain)
open Named (Books)
set_option maxHeartbeats 2000000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {b c : Books X X}
  {l : List X} {f : ℕ → ℕ} {i : ℕ} {x : X}

structure Fresh (F : Face X) (l : List X) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  above : ∀ i, F.c.tag i ∈ l → i < f 0

def spread (F : Face X) (l : List X) (f : ℕ → ℕ) (i : ℕ) :=
  if i < l.length then (l[i]?.bind F.c.index).getD 0 else f (i-l.length)

abbrev restore (F : Face X) (b : Books X X) (f : ℕ → ℕ) := change F (spread F b.old f)

omit [LinearOrder X] in
theorem Fresh.sub (r : Fresh F l f) {t : List X} (m : t ⊆ l) : Fresh F t f :=
  ⟨r.mono,fun _ h => r.above _ (m h)⟩

variable (a : F.Model N)
include a

theorem fresh (l : List X) : ∃ f, Fresh F l f := by
  suffices ∃ n : ℕ, ∀ i, F.c.tag i ∈ l → i < n by
    obtain ⟨n,h⟩ := this
    exact ⟨fun j => n+j,⟨fun _ _ p => Nat.add_lt_add_left p _,h⟩⟩
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max n ((F.c.index x).getD 0 + 1),?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|e
    · rw [a.ready.index];exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact lt_of_lt_of_le (h _ e) (le_max_left _ _)

theorem old (t : Tagged F.c l) (e : l[i]? = some x) :
    F.c.tag (spread F l f i) = x := by
  obtain ⟨p,rfl⟩ := t x (List.mem_of_getElem? e)
  rw [spread,if_pos (List.getElem?_eq_some_iff.mp e).choose,e,Option.bind_some,a.ready.index];rfl

theorem spread_mono (p : l.Pairwise (· < ·)) (t : Tagged F.c l) (r : Fresh F l f) :
    StrictMono (spread F l f) := by
  intro i j h
  by_cases y : j < l.length
  · have z : i < l.length := h.trans y
    apply a.ready.tag_order.lt_iff_lt.mp
    rw [old a t (List.getElem?_eq_getElem z),old a t (List.getElem?_eq_getElem y)]
    exact (Table.lookup_lt p (List.getElem?_eq_getElem z) (List.getElem?_eq_getElem y)).mp h
  rw [show spread F l f j = f (j-l.length) from if_neg y]
  by_cases z : i < l.length
  · refine lt_of_lt_of_le (r.above _ ?_) (r.mono.monotone (Nat.zero_le _))
    rw [old a t (List.getElem?_eq_getElem z)];exact List.getElem_mem _
  rw [spread,if_neg z];exact r.mono (by omega)

theorem high (j : ℕ) :
    restore F b f (F.c.tag (b.old.length + j)) = some (F.c.tag (f j)) := by
  rw [restore,change_tag a,spread,if_neg (by omega),Nat.add_sub_cancel_left]

theorem low (t : Tagged F.c b.old) (e : b.old[i]? = some x) :
    restore F b f (F.c.tag i) = some x := by rw [restore,change_tag a,old a t e]

theorem agree (t : Tagged F.c c.old)
    (p : b.high.Pairwise (· < ·)) (o : b.old ⊆ c.old) (s : b.high = [] ∨ b.high = c.high)
    (u : Tagged F.c b.old) (j : i < b.old.length + b.high.length) :
    (reprice F b c (F.c.tag i)).bind (restore F c f) = restore F b f (F.c.tag i) := by
  rw [reprice,a.ready.index,Option.bind_some,slot]
  split
  · next h =>
      have m := o (List.getElem_mem h)
      rw [List.getElem?_eq_getElem h,Option.bind_some,Table.number,if_pos m,Option.map_some,
        Option.bind_some,low a t (List.getElem?_idxOf m),low a u (List.getElem?_eq_getElem h)]
  next h =>
    have k : i - b.old.length < b.high.length := by omega
    rcases s with g|g
    · simp [g] at k
    have e := (Table.lookup p).mpr (List.getElem?_eq_getElem k)
    rw [← g,List.getElem?_eq_getElem k,Option.bind_some,e,Option.map_some,Option.map_some,
      Option.bind_some,high a,restore,change_tag a,spread,if_neg h]

theorem dense_restore (v : F.Fin x) {d : X} (e : F.dense x = some d)
    (r : Fresh F (F.q.support x) f) : F.rename (restore F (plain F x) f) d = some x := by
  have t := a.law.valid _ v.1
  have l := Reletter.indexed a.ready.toCorrect t
  obtain ⟨_,p,g,_⟩ := R5ZHeadNatural.lower a v
  obtain rfl := Option.some.inj (e.symm.trans p)
  have s := change_on a (spread_mono a t.order v.2 r) g.2
  obtain ⟨y,m,_⟩ := a.law.run _ g.1 _ s
  have w := a.law.compose _ v.1 _ l _ p _ s _ m some (by
    intro z i
    rw [Reletter.indexed_tag F.c i,Option.bind_some]
    exact low a (b:=plain F x) v.2 (List.getElem?_idxOf i))
  have eq := Option.some.inj (w.symm.trans (a.law.identity _ v.1 some (fun _ _ => rfl)))
  exact m.trans (congrArg some eq)
end R5ZFrontBound
