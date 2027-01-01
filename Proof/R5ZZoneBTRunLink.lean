import R5ZZoneBTRunHead

/-! 非空替换可以改变长度。活动位置的对应严格递增。 -/
set_option maxHeartbeats 1600000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial

structure Link (s t : Forward) (f : ℕ → ℕ) : Prop where
  get : ∀ p, Live s p → t[f p]? = s[p]?
  lt : ∀ p q, Live s p → Live s q → p < q → f p < f q

def extend (s t : Forward) (f : ℕ → ℕ) (p : ℕ) := if p < s.length then f p else t.length

def first : Column → Option ℕ
  | [] => none
  | e::_ => some e.1

def front (cs : List Column) := cs.head?.bind first

structure Same (f : ℕ → ℕ) (cs ds : List Column) : Prop where
  empty : ds = [] ↔ cs = []
  head : front ds = (front cs).map f

variable {s t : Forward} {f : ℕ → ℕ} {p q n : ℕ} {c : Column} {cs ds : List Column}

theorem Live.lt (l : Live s p) : p < s.length := by
  obtain ⟨_,e⟩ := l;exact (List.getElem?_eq_some_iff.mp e).1

theorem Link.live (a : Link s t f) (l : Live s p) : Live t (f p) := by
  unfold Live;rw [a.get _ l];exact l

theorem Link.key (a : Link s t f) (l : Live s p) : key t (f p) = key s p := by
  unfold R5ZZoneBTRun.key;rw [a.get _ l]

theorem Live.split (l : Live (s ++ [some n]) p) : Live s p ∨ p = s.length := by
  have h := l.lt
  rw [List.length_append,List.length_singleton] at h
  by_cases g : p < s.length
  · unfold Live at l;rw [List.getElem?_append_left g] at l;exact .inl l
  exact .inr (by omega)

theorem Link.push (a : Link s t f) (n : ℕ) :
    Link (s ++ [some n]) (t ++ [some n]) (extend s t f) := by
  constructor
  · intro p l
    rcases l.split with h|rfl
    · rw [extend,if_pos h.lt,List.getElem?_append_left h.lt,
        List.getElem?_append_left (a.live h).lt,a.get _ h]
    simp [extend]
  intro p q u v l
  have k := v.lt
  simp only [List.length_append,List.length_singleton] at k
  have g := u.split.resolve_right (by omega)
  rw [extend,if_pos g.lt,extend]
  rcases v.split with h|rfl
  · rw [if_pos h.lt];exact a.lt p q g h l
  rw [if_neg (lt_irrefl _)];exact (a.live g).lt

theorem unskip (l : Live (skip s n) p) : Live s p := by
  by_cases h : p < s.length
  · unfold Live skip at l;rw [List.getElem?_append_left h] at l;exact l
  obtain ⟨q,e⟩ := l
  rw [skip,List.getElem?_append_right (not_lt.mp h)] at e
  simp [List.getElem?_replicate] at e

theorem Link.skip (a : Link s t f) (i j : ℕ) : Link (R5ZZoneBTRun.skip s i) (R5ZZoneBTRun.skip t j) f := by
  refine ⟨?_,fun _ _ u v => a.lt _ _ (unskip u) (unskip v)⟩
  intro p l
  have v := unskip l
  rw [R5ZZoneBTRun.skip,R5ZZoneBTRun.skip,List.getElem?_append_left v.lt,
    List.getElem?_append_left (a.live v).lt,a.get _ v]

def Exit (p : ℕ) (cs : List Column) := ∀ q, front cs = some q → q < p

theorem exit_drop (p : ℕ) (cs : List Column) : Exit p (cs.dropWhile (stays p)) := by
  intro q l
  cases h : cs.dropWhile (stays p) with
  | nil => rw [h] at l;contradiction
  | cons c ds =>
    rw [h] at l
    cases c with
    | nil => contradiction
    | cons e es =>
      obtain rfl := Option.some.inj l
      exact lt_of_not_ge (fun g => head_lower h (decide_eq_true g))

theorem Safe.front_live {m : Bool} (u : Safe m s n cs) (h : front cs = some p) : Live s p := by
  cases u with
  | nil => contradiction
  | gap g l _ _ =>
    rcases trigger_iff.mp g with rfl|⟨_,rfl⟩ <;> obtain rfl := Option.some.inj h <;> exact l
  | @keep _ _ a _ _ l _ _ =>
    cases a with
    | nil => contradiction
    | cons e es => obtain rfl := Option.some.inj h;exact l _ (.head _)

theorem shifted_exit {m : Bool} (h : Link s t f) (l : Live s p) (e : Exit p cs)
    (a : Safe m s n cs) (z : Same f cs ds) : Exit (f p) ds := by
  intro q r
  rw [z.head] at r
  obtain ⟨u,w,rfl⟩ := Option.map_eq_some_iff.mp r
  exact h.lt _ _ (a.front_live w) l (e _ w)
end R5ZZoneBTRun
