import CoverCut
import LetterCopy

set_option autoImplicit false
namespace LetterBridge
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw LetterHeight WordPrice
open WeakE.Cover (Reads Valid Key code Hop)
variable {u p D : Nat} {c : Column} {s t : Row} {a : Letter} {w : List Letter} {X : WeakE.Segment}

theorem height_eq (u : Nat) (a : Letter) : WeakE.Cover.height u a = height u a :=
  (height_as_cols u a).symm

theorem valid_iff : Valid u a ↔ Legal u a := Iff.rfl

theorem physical_snoc (u : Nat) (s : Row) (p : Nat) (a : Letter) :
    physical u (s ++ [(p,a)]) = (physical u s).snoc (p+1) (WeakE.Cover.height u a) := by
  rw [height_eq, physical, List.map_append, Column.ofEntries, List.foldl_append]; rfl

structure Readable (u : Nat) (s : Row) : Prop where
  good : Good u s
  parent : ∀ h ∈ s, h.1 < u
  read : ∀ t : Row, t <+: s → Reads u (physical u t) (letters t)

private theorem prev {x : LetterHeight.Head} (e : t <+: s ++ [x]) : t <+: s ∨ t = s ++ [x] := by
  by_cases h : t.length ≤ s.length
  · left
    have eq : (s ++ [x]).take t.length = t := by
      obtain ⟨l, hl⟩ := e
      rw [← hl, List.take_left]
    rw [List.take_append_of_le_length h] at eq
    exact eq ▸ List.take_prefix t.length s
  · right
    have l := e.length_le
    simp only [List.length_append, List.length_singleton] at l
    exact e.eq_of_length (by simp; omega)

theorem decompose (h : Reads u c w) : ∃ s, c = physical u s ∧ w = letters s ∧ Readable u s := by
  induction h with
  | nil =>
    refine ⟨[],rfl,rfl,⟨by simp [Good],by simp,?_⟩⟩
    intro t ht
    simp at ht
    subst t
    exact .nil
  | @add c w p a h hp fst ok ih =>
    obtain ⟨s,rfl,rfl,r⟩ := ih
    refine ⟨s ++ [(p,a)], (physical_snoc ..).symm, by simp [letters], ⟨?_,?_,?_⟩⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact r.good _ hx
      · obtain rfl := List.mem_singleton.mp hx; exact ok
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact r.parent _ hx
      · obtain rfl := List.mem_singleton.mp hx; exact hp
    · intro t ht
      rcases prev ht with ht | rfl
      · exact r.read t ht
      · rw [physical_snoc, letters, List.map_append]
        exact .add h hp fst ok

theorem reads_iff : Reads u c w ↔ ∃ s, c = physical u s ∧ w = letters s ∧ Readable u s := by
  refine ⟨decompose, ?_⟩
  rintro ⟨s,rfl,rfl,h⟩
  exact h.read s (List.prefix_refl _)

theorem prefix_of_entries (ht : Good u t) (hs : Good u s)
    (h : t.map (entry u) <+: s.map (entry u)) : t <+: s := by
  induction t generalizing s with
  | nil => simp
  | cons x xs ih =>
    cases s with
    | nil => simp at h
    | cons y ys =>
      rw [List.map_cons, List.map_cons, List.cons_prefix_cons] at h
      have e := h.1
      simp only [entry, Prod.mk.injEq, Nat.add_right_cancel_iff] at e
      have eq := (cmp_eq_iff _ _).mpr e.2
      rw [cmp_height (ht x List.mem_cons_self) (hs y List.mem_cons_self), compare_eq_iff_eq] at eq
      exact List.cons_prefix_cons.mpr ⟨Prod.ext e.1 eq, ih
        (fun z hz => ht z (List.mem_cons_of_mem _ hz))
        (fun z hz => hs z (List.mem_cons_of_mem _ hz)) h.2⟩

def Qualifies (s : Row) (p : Nat) (w : List Letter) : Prop :=
  ∃ t : Row, ∃ a, t ++ [(p,a)] <+: s ∧ w ≤ ν (letters t ++ [a])

theorem head_iff (r : Readable u s) (e : X.val.columns[u]? = some (physical u s)) :
    WeakE.Cover.Head X u p w ↔ Qualifies s p w := by
  constructor
  · rintro ⟨_,c,b,v,a,hc,hb,ha,h,le⟩
    obtain rfl := Option.some.inj (hc.symm.trans e)
    obtain ⟨t,rfl,rfl,rt⟩ := decompose hb
    rw [← physical_snoc, entries_physical, entries_physical] at h
    refine ⟨t,a,prefix_of_entries ?_ r.good h,le⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact rt.good _ hx
    · obtain rfl := List.mem_singleton.mp hx; exact ha
  · rintro ⟨t,a,h,le⟩
    have mem : (p,a) ∈ s := h.subset (by simp)
    refine ⟨r.parent _ mem,_,_,_,a,e,r.read t ((List.prefix_append _ _).trans h),r.good _ mem,?_,le⟩
    rw [← physical_snoc, entries_physical, entries_physical]
    exact h.map _

theorem hop_iff (r : Readable u s) (e : X.val.columns[u]? = some (physical u s)) (q : Key D) :
    Hop X u p q ↔ Qualifies s p (code q) := head_iff r e

/-- The cursor is the first position whose inclusive boundary strictly exceeds the query. -/
theorem cursor_boundary (s : Row) (q : List Letter) (i : Nat) (hi : i < s.length) :
    cursor (letters s) q ≤ i ↔ ν q < ν ((letters s).take (i+1)) := by
  rw [← not_lt, raw_skip_donor_iff _ _ _ (by simpa [letters] using hi), not_le]

theorem head_of_index (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (i : Nat) (hi : i < s.length)
    (hw : w ≤ ν ((letters s).take (i+1))) : WeakE.Cover.Head X u s[i].1 w := by
  rw [head_iff r e]
  refine ⟨s.take i,s[i].2,?_,?_⟩
  · simpa only [List.take_succ_eq_append_getElem hi, Prod.mk.eta] using List.take_prefix (i+1) s
  · simp only [letters, ← List.map_take, List.take_succ_eq_append_getElem hi,
      List.map_append, List.map_singleton] at hw
    exact hw

theorem first_head (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (q : List Letter) (i : Nat) (hi : i < s.length) (hc : cursor (letters s) q = i) :
    WeakE.Cover.Head X u s[i].1 (ν q) ∧ ν q < ν ((letters s).take (i+1)) ∧
      ∀ j < i, ν ((letters s).take (j+1)) ≤ ν q := by
  have lt := (cursor_boundary s q i hi).mp hc.le
  refine ⟨head_of_index r e i hi lt.le,lt,?_⟩
  intro j hj
  exact (raw_skip_donor_iff _ _ _ (by simpa [letters] using hj.trans hi)).mp (hj.trans_eq hc.symm)

theorem retain_reads {d : Nat} {b : Column} {v : List Letter}
    (hs : Reads u c w) (hq : Reads (u+d) b v) :
    retain (u+1) d c.entries b.entries = c.entries.drop (cursor w v) := by
  obtain ⟨s,rfl,rfl,rs⟩ := decompose hs
  obtain ⟨q,rfl,rfl,rq⟩ := decompose hq
  rw [entries_physical, entries_physical, retain_cursor rs.good rq.good, List.map_drop]

theorem code_slide (x c b : Nat) (q : Key D) :
    code (WeakE.Cover.rename (WeakE.Cover.slide x c b) q) =
      (code q).map (move c (b*(x-c))) := by
  rw [code, code, List.map_ofFn]
  rfl

/-- First actual retained entry, its head, and the sharp comparison at the cursor. -/
theorem first_retained {d : Nat} {b : Column} {v : List Letter}
    (hs : Reads u c w) (hq : Reads (u+d) b v) (e : X.val.columns[u]? = some c)
    (h : cursor w v < w.length) :
    ∃ p, (retain (u+1) d c.entries b.entries)[0]? = some (p+1,height u w[cursor w v]) ∧
      WeakE.Cover.Head X u p (ν v) ∧ ν v < ν (w.take (cursor w v + 1)) ∧
      ∀ j < cursor w v, ν (w.take (j+1)) ≤ ν v := by
  rw [retain_reads hs hq]
  obtain ⟨s,rfl,rfl,r⟩ := decompose hs
  have hi : cursor (letters s) v < s.length := by simpa [letters] using h
  refine ⟨_,?_,first_head r e v _ hi rfl⟩
  rw [entries_physical, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem
    (by simpa using hi), List.getElem_map]
  simp only [entry, letters, List.getElem_map]

theorem map_mono (c d : Nat) {v : List Letter} (h : w ≤ v) :
    w.map (move c d) ≤ v.map (move c d) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  apply le_of_lt
  induction w generalizing v with
  | nil => cases v with
    | nil => exact (lt_irrefl _ h).elim
    | cons => exact List.nil_lt_cons _ _
  | cons x xs ih =>
    cases v with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      exact (List.cons_lt_cons_iff.mp h).imp (fun t => strict_move c d t)
        (fun t => ⟨congrArg _ t.1,ih t.2.le t.2⟩)

theorem move_price (c d : Nat) (v : List Letter) :
    ν (v.map (move c d)) = (ν v).map (move c d) := by
  have aux (s : List Letter) (a : Letter) :
      push (s.map (move c d)) (move c d a) = (push s a).map (move c d) := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.map_cons]
      rcases le_or_gt a x with h | h
      · rw [push_keep ((strict_move c d).monotone h), push_keep h, List.map_cons, ih]
      · rw [push_erase (strict_move c d h), push_erase h]; rfl
  unfold ν
  suffices ∀ s, (v.map (move c d)).foldl push (s.map (move c d)) =
      (v.foldl push s).map (move c d) from this []
  induction v with
  | nil => intro s; rfl
  | cons a v ih => intro s; rw [List.map_cons,List.foldl_cons,List.foldl_cons,aux,ih]

theorem reads_raise (k d : Nat) (hk : k < u) (h : Reads u c w) :
    Reads (bump k d u) (raiseColumn (k+1) d c) (w.map (move k d)) := by
  induction h with
  | nil => exact .nil
  | @add c w p a h hp fst ok ih =>
    rw [raiseColumn, height_eq, bump_printed, raise_height, List.map_append, List.map_singleton,
      ← height_eq]
    refine .add ih (strict_bump k d hp) ?_ (legal_move ok _ _)
    intro he
    have eq : c = .nil := by cases c <;> simp_all only [raiseColumn, reduceCtorEq]
    have := fst eq
    unfold bump
    split_ifs <;> omega

theorem entries_raise (k d : Nat) (b : Column) :
    (raiseColumn k d b).entries = b.entries.map (raised k d) := by
  induction b using Column.rec (motive_1 := fun _ => True) <;>
    simp_all [raiseColumn, Column.entries, raised]

theorem head_raise {Y : WeakE.Segment} (k d : Nat) (hk : k < u)
    (e : Y.val.columns[bump k d u]? = (X.val.columns[u]?).map (raiseColumn (k+1) d))
    (h : WeakE.Cover.Head X u p w) :
    WeakE.Cover.Head Y (bump k d u) (bump k d p) (w.map (move k d)) := by
  obtain ⟨hp,b,t,v,a,hb,ht,ha,pre,le⟩ := h
  rw [hb,Option.map_some] at e
  refine ⟨strict_bump k d hp,_,_,_,_,e,reads_raise k d hk ht,legal_move ha k d,?_,?_⟩
  · have m := pre.map (raised (k+1) d)
    rw [← entries_raise, ← entries_raise, raiseColumn, height_eq, bump_printed, raise_height,
      ← height_eq] at m
    exact m
  · have m := map_mono k d le
    rw [← move_price, List.map_append, List.map_singleton] at m
    exact m

theorem hop_slide {Y : WeakE.Segment} {x k b : Nat} (hk : k < u) (q : Key D)
    (e : Y.val.columns[WeakE.Cover.slide x k b u]? =
      (X.val.columns[u]?).map (raiseColumn (k+1) (b*(x-k)))) (h : Hop X u p q) :
    Hop Y (WeakE.Cover.slide x k b u) (WeakE.Cover.slide x k b p)
      (WeakE.Cover.rename (WeakE.Cover.slide x k b) q) := by
  rw [Hop, code_slide]
  exact head_raise k (b*(x-k)) hk e h

/-- A virtual threshold needs no physical query. Select its first qualifying head. -/
theorem first_qualifying (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (h : WeakE.Cover.Head X u p w) :
    ∃ i, ∃ hi : i < s.length, WeakE.Cover.Head X u s[i].1 w ∧
      w ≤ ν ((letters s).take (i+1)) ∧ ∀ j < i, ν ((letters s).take (j+1)) < w := by
  classical
  have ex : ∃ i, i < s.length ∧ w ≤ ν ((letters s).take (i+1)) := by
    obtain ⟨t,a,hp,le⟩ := (head_iff r e).mp h
    have l := hp.length_le
    simp only [List.length_append, List.length_singleton] at l
    refine ⟨t.length,l,?_⟩
    obtain ⟨v,hv⟩ := hp
    rw [← hv,letters, ← List.map_take, show t.length+1 = (t ++ [(p,a)]).length by simp,
      List.take_left, List.map_append]
    exact le
  obtain ⟨hi,le⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hi,head_of_index r e _ hi le,le,?_⟩
  intro j hj
  exact lt_of_not_ge fun bad => Nat.find_min ex hj ⟨hj.trans hi,bad⟩

/-- The actual ordinary step from two `Reads` certificates. -/
theorem fs_reads {L : Nat} {b : Expr} {shell : Column} {v : List Letter}
    (past body : List Column) (shape : b.columns = past ++ c :: body)
    (pos : past.length = u) (gap : body.length + 1 = L)
    (hs : Reads u c w) (hq : Reads (u+L) shell v) (n : Nat) :
    ∃ s q : Row, Readable u s ∧ Readable (u+L) q ∧ w = letters s ∧ v = letters q ∧
      Raw.fs (b.snoc (shell.snoc (u+1) .nil)) n =
        some (Expr.ofColumns (b.columns ++
          (List.range' 0 n).flatMap (block u L q (s.drop (cursor w v)) body))) := by
  obtain ⟨s,rfl,rfl,rs⟩ := decompose hs
  obtain ⟨q,rfl,rfl,rq⟩ := decompose hq
  exact ⟨s,q,rs,rq,rfl,rfl,fs_blocks past body shape pos gap rs.good rq.good n⟩

end LetterBridge
#print axioms LetterBridge.height_eq
#print axioms LetterBridge.valid_iff
#print axioms LetterBridge.physical_snoc
#print axioms LetterBridge.decompose
#print axioms LetterBridge.reads_iff
#print axioms LetterBridge.prefix_of_entries
#print axioms LetterBridge.head_iff
#print axioms LetterBridge.hop_iff
#print axioms LetterBridge.cursor_boundary
#print axioms LetterBridge.head_of_index
#print axioms LetterBridge.first_head
#print axioms LetterBridge.retain_reads
#print axioms LetterBridge.code_slide
#print axioms LetterBridge.first_retained
#print axioms LetterBridge.map_mono
#print axioms LetterBridge.move_price
#print axioms LetterBridge.reads_raise
#print axioms LetterBridge.entries_raise
#print axioms LetterBridge.head_raise
#print axioms LetterBridge.hop_slide
#print axioms LetterBridge.first_qualifying
#print axioms LetterBridge.fs_reads
