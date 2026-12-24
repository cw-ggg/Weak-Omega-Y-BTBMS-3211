import SeedTarget
import StarSplit
import LetterBridge

/-! §3. Write a weakly decreasing word at the last head of a shaped segment. -/
set_option autoImplicit false
namespace WeakE.Cover.Write
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open WordPrice

variable {b : Expr} {P : Column} {p u k : Nat} {a d : Letter} {v w : List Letter}

/-- Append letters at fixed zero-based owner and parent. -/
def put (u p : Nat) (P : Column) (v : List Letter) : Column :=
  v.foldl (fun c z => c.snoc (p+1) (height u z)) P

theorem put_append (u p : Nat) (P : Column) (v w : List Letter) :
    put u p P (v ++ w) = put u p (put u p P v) w := List.foldl_append

theorem put_snoc (u p : Nat) (P : Column) (v : List Letter) (a : Letter) :
    put u p P (v ++ [a]) = (put u p P v).snoc (p+1) (height u a) := by
  rw [put_append]; rfl

theorem put_replicate (u p : Nat) (P : Column) (k : Nat) (d : Letter) :
    put u p P (List.replicate k d) =
      TBMS.Floor.refine P (p+1) (List.replicate k (height u d)) := by
  rw [← List.map_replicate, TBMS.Floor.refine, List.foldl_map]; rfl

theorem entries_put (u p : Nat) (P : Column) (v : List Letter) :
    (put u p P v).entries = P.entries ++ v.map (fun d => (p+1,height u d)) := by
  induction v using List.reverseRecOn with
  | nil => exact (List.append_nil _).symm
  | append_singleton v d ih => rw [put_snoc,Column.entries,ih,List.map_append,List.append_assoc]; rfl

theorem physical_put (u p : Nat) (s : LetterHeight.Row) (v : List Letter) :
    put u p (LetterHeight.physical u s) v =
      LetterHeight.physical u (s ++ v.map (fun d => (p,d))) := by
  induction v using List.reverseRecOn with
  | nil => rw [List.map_nil, List.append_nil]; rfl
  | append_singleton v d ih =>
    rw [put_snoc, ih, List.map_append, ← List.append_assoc, List.map_singleton,
      LetterBridge.physical_snoc]

theorem put_ne (u p : Nat) (P : Column) (hne : v ≠ []) : put u p P v ≠ .nil := by
  intro h
  have e := entries_put u p P v
  simp [h,Column.entries,hne] at e

theorem reads_put (h : Reads u P w) (hp : p < u) (fst : P = .nil → p+1 = u)
    (ok : ∀ d ∈ v, Valid u d) : Reads u (put u p P v) (w ++ v) := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact h
  | append_singleton v d ih =>
    rw [put_snoc, ← List.append_assoc]
    refine .add (ih fun z hz => ok z (by simp [hz])) hp ?_ (ok d (by simp))
    by_cases hv : v = []
    · subst v; exact fst
    · exact fun he => (put_ne _ _ _ hv he).elim

/-- True `Raw.Step` paths point from the child back to the source. -/
abbrev Path := Relation.TransGen Raw.Step

def source (b : Expr) (p : Nat) (P : Column) (a : Letter) : Expr :=
  b.snoc (P.snoc (p+1) (height b.columns.length a))

/-- Exactly the obligations kept at each new active head. -/
structure Active (b : Expr) (p : Nat) (P : Column) (a : Letter) : Prop where
  segment : ∃ X : Segment, X.val = source b p P a ∧ Shape X
  read : ∃ w, Reads b.columns.length P w
  parent : p < b.columns.length
  first : P = .nil → p+1 = b.columns.length
  valid : Valid b.columns.length a

/-- The single local input for the general writer. `P` may be empty. -/
def SplitAt (b : Expr) (p : Nat) : Prop :=
  ∀ {P a d k}, Active b p P a → Valid b.columns.length d → d < a → 0 < k →
    Path (b.snoc (put b.columns.length p P (List.replicate k d))) (source b p P a)

/-- Adapter for a construction that stops just before the final special step. -/
theorem finish (prep : ∀ {P a d}, Active b p P a → Valid b.columns.length d → d < a →
    Relation.ReflTransGen Raw.Step
      (b.snoc (P.snoc (p+1) ((height b.columns.length d).snoc (bare (b.columns.length+1)))))
      (source b p P a)) : SplitAt b p := by
  intro P a d k h ok lt hk
  rw [put_replicate]
  exact .head' ⟨by simp, _, LetterHeight.special b P p _ k hk⟩ (prep h ok lt)

/-- No general atom truncation is needed to strip the height, even for `⊥`. -/
theorem bare_control (b : Expr) (P : Column) (p : Nat) (ok : Valid b.columns.length d) :
    Path (b.snoc (P.snoc (p+1) .nil)) (source b p P d) := by
  cases d using WithBot.recBotCoe with
  | bot => exact .single ⟨by simp [source], _, LetterHeight.special b P p .nil 1 (by decide)⟩
  | coe t =>
    let u := b.columns.length
    let z := (ofLex t).2
    have hz : z.untopD u ≤ u := by
      cases h : z using WithTop.recTopCoe with
      | top => simp
      | coe v =>
        change z = ⊤ ∨ z < (u : WithTop Nat) at ok
        rw [h] at ok
        exact (WithTop.coe_lt_coe.mp (ok.resolve_left WithTop.coe_ne_top)).le
    have cut : Trim.Cut (0 + b.columns.length + 1) ((ofLex t).1+1) (height u ↑t) .nil := by
      rw [Nat.zero_add, height_pos]
      unfold z u at hz
      exact .step (.ordinary _ _ _ (by omega) (by unfold u; omega) (.inl (by simp [bare])))
        (LetterHeight.cut_pile _ _)
    have path := (cut.inside b P (p+1)).walk
    rw [List.replicate_succ, walk, if_neg (by simp [Trim.put])] at path
    cases eq : Raw.fs (Trim.put b P (p+1) (height u ↑t)) 0 <;> rw [eq] at path
    · contradiction
    · exact .tail' (walk_path path) ⟨by simp [source], 0, eq⟩

private theorem drop_shared (l r s : List Entry) :
    lexRun ((l ++ r).map entryCmp) (l ++ s) = lexRun (r.map entryCmp) s := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have eq : entryCmp e e = .eq := by
      simp [entryCmp, (cmp_eq_iff _ _).mpr (rfl : e.2 = e.2)]
    rw [List.cons_append,List.cons_append,List.map_cons,lexRun,eq]; exact ih

/-- The first differing head witnesses strict comparison regardless of the suffix. -/
theorem put_lt (b : Expr) (P : Column) (p : Nat) (v : List Letter)
    (ha : Valid b.columns.length a) (hd : Valid b.columns.length d) (lt : d < a) :
    ExprLt (b.snoc (put b.columns.length p P (d :: v))) (source b p P a) := by
  apply lt_after_prefix b []
  rw [columnCmp, column_comparators, entries_put, Column.entries, drop_shared,
    List.map_cons, List.map_cons, lexRun]
  have cmp : entryCmp (p+1,height b.columns.length d) (p+1,height b.columns.length a) = .lt := by
    simp only [entryCmp, compare_eq_iff_eq.mpr (rfl : p+1 = p+1), LetterBridge.height_eq,
      LetterHeight.cmp_height hd ha, compare_lt_iff_lt.mpr lt]
  rw [cmp]

/-- Rebuild the input certificate after reserving the extra copy of the current run. -/
theorem Active.next (h : Active b p P a) (ok : Valid b.columns.length d) (lt : d < a)
    (path : Path (b.snoc (put b.columns.length p P (List.replicate (k+1) d)))
      (source b p P a)) : Active b p (put b.columns.length p P (List.replicate k d)) d := by
  let Q := put b.columns.length p P (List.replicate k d)
  obtain ⟨w,r⟩ := h.read
  have qr : Reads b.columns.length Q (w ++ List.replicate k d) := by
    apply reads_put r h.parent h.first
    intro z hz
    rw [(List.mem_replicate.mp hz).2]; exact ok
  have first : Q = .nil → p+1 = b.columns.length := by
    cases k with
    | zero => exact h.first
    | succ k => exact fun e => (put_ne _ _ _ (by simp : List.replicate (k+1) d ≠ []) e).elim
  refine ⟨?_, ⟨_,qr⟩, h.parent, first, ok⟩
  obtain ⟨X,eq,shape⟩ := h.segment
  have slt : ExprLt (source b p Q d) X.val := by
    rw [eq]
    have e := put_lt b P p (List.replicate k d) h.valid ok lt
    rw [← List.replicate_succ, List.replicate_succ', put_snoc] at e
    exact e
  have bl : ExprLt (source b p Q d) E := by
    rcases X.property.2 with l | l
    · exact _root_.trans slt l
    · rw [← l]; exact slt
  have gen : Generated (source b p Q d) := by
    obtain ⟨n,g⟩ := X.property.1
    rw [eq] at g
    rw [List.replicate_succ',put_snoc] at path
    exact ⟨n, path.to_reflTransGen.trans g⟩
  refine ⟨⟨_,gen,.inl bl⟩, rfl, ?_⟩
  intro i c e
  change (b.columns ++ [_])[i]? = some c at e
  by_cases hi : i < b.columns.length
  · rw [List.getElem?_append_left hi] at e
    apply shape
    rw [eq,source,Expr.columns,List.getElem?_append_left hi,e]
  · have bound := (List.getElem?_eq_some_iff.mp e).choose
    simp only [List.length_append, List.length_singleton] at bound
    have ei : i = b.columns.length := by omega
    subst i
    rw [List.getElem?_concat_length] at e
    obtain rfl := Option.some.inj e
    exact ⟨⟨_,.add qr h.parent first ok⟩, by simp⟩

/-- The two possible final choices. Only the second one spends the spare head. -/
def Written (b : Expr) (p : Nat) (P : Column) (a : Letter) (v : List Letter) : Prop :=
  Path (b.snoc (put b.columns.length p P v)) (source b p P a) ∧
  Path (b.snoc ((put b.columns.length p P v).snoc (p+1) .nil)) (source b p P a)

/-- `m` counts the current equal run. Equality grows it without taking a step.
On a strict fall, split once and use only the last of `m+1` copies for the tail. -/
private theorem runs (split : SplitAt b p) (h : Active b p P a)
    (ok : Valid b.columns.length d) (lt : d < a)
    (hd : Desc (d :: v)) (hv : ∀ z ∈ v, Valid b.columns.length z)
    (m : Nat) (hm : 0 < m) : Written b p P a (List.replicate m d ++ v) := by
  induction v generalizing P a d m with
  | nil =>
    rw [List.append_nil]
    refine ⟨split h ok lt hm, ?_⟩
    have path := split h ok lt (Nat.succ_pos m)
    rw [List.replicate_succ',put_snoc] at path
    exact (bare_control b _ p ok).trans path
  | cons e v ih =>
    obtain ⟨le,desc⟩ := List.pairwise_cons.mp hd
    have ok' := hv e List.mem_cons_self
    have hv' := fun z (hz : z ∈ v) => hv z (List.mem_cons_of_mem _ hz)
    rcases (le e List.mem_cons_self).eq_or_lt with eq | l
    · subst e
      have path := ih h ok lt desc hv' (m+1) (Nat.succ_pos _)
      rw [List.replicate_succ',List.append_assoc,List.singleton_append] at path
      exact path
    · have path := split h ok lt (Nat.succ_pos m)
      obtain ⟨clean,control⟩ := ih (h.next ok lt path) ok' l desc hv' 1 (by decide)
      rw [List.replicate_succ',put_snoc] at path
      rw [Written,put_append]
      exact ⟨clean.trans path,control.trans path⟩

/-- §3, including both the exact row and the same row with a bare control. -/
theorem write (split : SplitAt b p) (h : Active b p P a) (ne : v ≠ []) (desc : Desc v)
    (ok : ∀ z ∈ v, Valid b.columns.length z) (small : ∀ z ∈ v, z < a) :
    Written b p P a v := by
  obtain ⟨d,v,rfl⟩ := List.exists_cons_of_ne_nil ne
  exact runs split h (ok _ List.mem_cons_self) (small _ List.mem_cons_self) desc
    (fun z hz => ok z (List.mem_cons_of_mem _ hz)) 1 (by decide)

/-- §4: hit a prescribed interior price. The returned suffix is nonempty,
strictly below the active letter, and comes from the prescribed price itself. -/
theorem write_price (split : SplitAt b p) (h : Active b p P a)
    (read : Reads b.columns.length P w) {q : List Letter} (desc : Desc q)
    (ok : ∀ z ∈ q, Valid b.columns.length z) (lo : ν w < q) (hi : q < push (ν w) a) :
    ∃ v : List Letter, v ≠ [] ∧ Desc v ∧ v <:+ q ∧ (∀ z ∈ v, z < a) ∧
      ν (w ++ v) = q ∧ Reads b.columns.length (put b.columns.length p P v) (w ++ v) ∧
      Written b p P a v := by
  obtain ⟨v,ne,hd,suf,small,price⟩ := exists_tail desc lo hi
  have good := fun z (hz : z ∈ v) => ok z (suf.subset hz)
  refine ⟨v,ne,hd,suf,small,?_,reads_put read h.parent h.first good,write split h ne hd good small⟩
  rw [ν,List.foldl_append]; exact price

#print axioms entries_put
#print axioms physical_put
#print axioms reads_put
#print axioms finish
#print axioms bare_control
#print axioms put_lt
#print axioms Active.next
#print axioms write
#print axioms write_price
end WeakE.Cover.Write
