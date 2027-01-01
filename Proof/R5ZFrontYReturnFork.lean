import R5ZFrontYReturnTable

/-! §11.3. Stop matching at the first packet containing a new high name. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Fee R5Z.Outer
open OneY.Normalization (push push_right)
variable {H : Letter.Word} {s t : Expr} {x d i k : ℕ} {g : Addr}

section
variable {α : Type} [LinearOrder α] {u v b : List α}

theorem take_mono (l : u ≤ v) (n : ℕ) : u.take n ≤ v.take n := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    cases u with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons a u =>
      cases v with
      | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
      | cons c v =>
        rw [List.take_succ_cons,List.take_succ_cons]
        exact consLe.mpr ((consLe.mp l).imp_right fun h => ⟨h.1,ih h.2⟩)

theorem determined (e : u.take k ≠ v.take k) : u < v ↔ u.take k < v.take k :=
  ⟨fun l => (take_mono l.le _).lt_of_ne e,fun l => lt_of_not_ge fun b => l.not_ge (take_mono b _)⟩

theorem fork (a : k < u.length) (z : k < v.length) (r : k < b.length)
    (e : u.take k = v.take k) (j : v[k] < u[k]) (m : v[k] < b[k] → u[k] < b[k])
    (tied : v.take (k+1) = b.take (k+1) → b < v) : u < b ↔ v < b := by
  by_cases p : v.take k = b.take k
  · have rule {l : List α} (w : k < l.length) (h : l.take k = b.take k) (ne : l[k] ≠ b[k]) :
        l < b ↔ l[k] < b[k] := by
      have q : l.take (k+1) ≠ b.take (k+1) := by
        rw [List.take_succ_eq_append_getElem w,List.take_succ_eq_append_getElem r,h]
        exact fun g => ne (List.cons.inj (List.append_cancel_left g)).1
      rw [determined q,List.take_succ_eq_append_getElem w,
        List.take_succ_eq_append_getElem r,h]
      generalize b.take k = C
      induction C with
      | nil => simp [List.cons_lt_cons_iff]
      | cons y C ih => simp [ih]
    rcases lt_trichotomy v[k] b[k] with h|h|h
    · rw [rule a (e.trans p) (m h).ne,rule z p h.ne];exact iff_of_true (m h) h
    · have l := tied (by rw [List.take_succ_eq_append_getElem z,List.take_succ_eq_append_getElem r,p,h])
      have y := h.symm.trans_lt j
      rw [rule a (e.trans p) y.ne'];exact iff_of_false y.not_gt l.not_gt
    rw [rule a (e.trans p) (h.trans j).ne',rule z p h.ne']
    exact iff_of_false (h.trans j).not_gt h.not_gt
  rw [determined (k:=k) (by rwa [e]),determined p,e]
end

/-- A single lowest payment at the internal attachment, then a nonempty old part.
    All subsequent records have parents strictly before the D entrance. -/
def EarlyTail (A : Table) (z j i : ℕ) :=
  ∃ u, records A i = entry j ground :: u ∧ u ≠ [] ∧ ∀ a ∈ u, (ofLex a).1 < z

theorem early_tail {A : Table} {z j : ℕ} (p : z ≤ j) (t : A ground j x)
    (endAt : ∀ ⦃i h⦄, A h i x → i ≤ j ∧ (z ≤ i → h ≤ ground))
    (live : A secondRow 2 x) : EarlyTail A z j x := by
  have r : RecAt (col A x) ground j := ⟨t,fun ⦃_⦄ b => (endAt b).2 p,
    fun ⦃_ _⦄ l b => (l.not_ge (endAt b).1).elim⟩
  have m := (has (entry j ground)).mpr r
  have ord := Outer.sorted A x
  obtain ⟨a,_,b,h⟩ := last_on (P:=fun i => A secondRow i x) ⟨2,Table.lt live,live⟩
  obtain ⟨g,c,y⟩ := record_of_paid (A.fits x) (show Pays (col A x) secondRow a from
    ⟨b,fun ⦃_⦄ v => h _ (Table.lt v) v⟩)
  have v := (has (entry a g)).mpr c
  have lo {a : Item} (b : a ∈ records A x) (n : a ≠ entry j ground) : (ofLex a).1 < z := by
    by_contra! k
    have q := (has a).mp b
    have l := endAt q.bit
    have u := le_antisymm (l.2 k) (ground_le (Table.valid q.bit))
    have w := l.1.eq_or_lt.resolve_right fun f => (q.later f t).ne u.symm
    exact n (congrArg toLex (Prod.ext w u))
  cases e : records A x with
  | nil => rw [e] at m;contradiction
  | cons f u =>
    rw [e] at ord m v
    have lt := (List.pairwise_cons.mp ord).1
    obtain rfl : f = entry j ground := by
      by_contra n
      have q := (lo (a:=f) (by rw [e];exact .head _) n).trans_le p
      have l := lt _ ((List.mem_cons.mp m).resolve_left (Ne.symm n))
      exact l.not_gt (Prod.Lex.lt_iff.mpr (.inl q))
    refine ⟨u,e,?_,fun i k => lo (by rw [e];exact .tail _ k) (lt i k).ne⟩
    rintro rfl
    have eq := List.mem_singleton.mp v
    have a : g = ground := congrArg (fun t : Item => (ofLex t).2) eq
    exact first_lt.not_ge (y.trans_eq a)

theorem fork_column (w : Written s H) (l : 2 < x) {a : Item} {y : Symbol}
    (u : y ≠ []) (early : ∀ z ∈ y, (ofLex z).1 < 2+d)
    (h : [moved 2 d a] < (records (code s) x).map (moved 2 d)) :
    moved 2 d a :: y < (records (code s) x).map (moved 2 d) := by
  cases e : records (code s) x with
  | nil => rw [e] at h;exact (List.not_lt_nil _ h).elim
  | cons i r =>
    rw [e,List.map_cons,List.cons_lt_cons_iff] at h
    rw [List.map_cons,List.cons_lt_cons_iff]
    refine h.imp_right fun z => ⟨z.1,?_⟩
    cases r with
    | nil => exact (lt_irrefl _ z.2).elim
    | cons b r =>
      obtain ⟨c,y,rfl⟩ := List.exists_cons_of_ne_nil u
      have q := w.later l ((has b).mp (by rw [e];exact .tail _ (.head _)))
      apply List.Lex.rel
      apply Prod.Lex.lt_iff.mpr
      exact .inl ((early c (.head _)).trans_le ((Nat.add_le_add_right q d).trans_eq (push_right _ q).symm))

end R5ZFrontYReturn
