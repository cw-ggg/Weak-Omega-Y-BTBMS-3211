import R5ZRaiseGridYPrice
import R5ZRenameYChunk
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseGridY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY (owner)
variable {pre pre' u v w x y t z : Word} {ds es ys xs : Blocks} {m n i j : ℕ} {b : Books}

inductive Trace (b : Books) : Word → Word → Word → Prop where
  | done (pre : Word) : Trace b pre [] []
  | keep {pre : Word} {x m : ℕ} {u v : Word} (o : owner pre x = some m) (l : m+2 < x)
      (rest : Trace b (pre ++ [x]) u v) : Trace b pre (x :: u) (x :: v)
  | hole {pre : Word} {m : ℕ} {ds : Blocks} {w y u v : Word} (p : Paid b (ds,w) y) (l : 7 ≤ m)
      (a : R5ZZoneYRun.Valid true m ds w) (o : owner pre (leading m ds) = some m)
      (s : Stop m u) (r : Stop m v) (rest : Trace b (pre ++ emit (.hole m ds w)) u v) :
      Trace b pre (emit (.hole m ds w) ++ u) (lowOut m y ++ v)

theorem Trace.legal {g : Zones} (a : Legal true pre g)
    (p : List.Forall₂ (Paid b) (packets g) ys) (h : Above 6 (render g))
    (k : ∀ i ∈ pre, i ≤ 4 ∨ 7 ≤ i) : Trace b pre (render g) (render (clear g ys)) := by
  induction a generalizing ys with
  | nil => exact .done _
  | @keep pre g x m o l _ ih =>
    rw [render_keep] at h
    refine .keep o l (ih p (fun _ j => h _ (.tail _ j)) ?_)
    intro i j;rcases List.mem_append.mp j with j|j
    · exact k _ j
    obtain rfl := List.mem_singleton.mp j;exact .inr (h _ List.mem_cons_self)
  | @hole pre g m ds w a o s q ih =>
    rw [render_hole,above_append] at h
    change List.Forall₂ _ ((ds,w) :: packets g) _ at p
    cases p with
    | @cons _ y _ ys d p =>
      have hi : 7 ≤ m := by
        obtain ⟨_,⟨_,e⟩,r,_⟩ := a.data
        have l := h.1 _ (show leading m ds ∈ _ by rw [e];simp)
        change leading m ds ≤ m+2 at r
        have j := k _ (List.mem_reverse.mp (List.mem_of_find?_eq_some o))
        omega
      have next := ih p h.2 (fun i t => (List.mem_append.mp t).elim (k i) (fun j => .inr (h.1 i j)))
      refine .hole d hi a o s ?_ next
      have len := p.length_eq
      have z := congrArg List.length (projections g).2
      rw [List.length_map] at z
      have point : ∀ y ∈ ys, Point y ∧ y ≠ [] := by
        intro i j;obtain ⟨_,_,v⟩ := Table.memberRight p j;exact ⟨v.point,v.2.1⟩
      have nz : ∀ y ∈ ys, y ≠ [] := fun _ j => (point _ j).2
      have f := fits_pos (z.symm.trans len) (fun _ j => (point _ j).1) nz
      exact (transfer q f (u:=pre ++ emit (.hole m ds w)) (fun _ _ _ _ => rfl) nz).2.2 m s

theorem trace_stage {a : Word} (q : Stage w t v ys xs) (e : w = 4 :: a) :
    Named.BookOrder Codec.words Y (book w) ∧ Trace (book w) [1,2,4] a t := by
  obtain ⟨z,f,h⟩ := q.head.2
  obtain rfl := (List.cons.inj (f.symm.trans e)).2
  obtain ⟨o,p⟩ := paid q.head.1 q.price (R5ZRaisedY.positive q.head.1 q.read).2
  obtain ⟨g,d,k,u⟩ := actual q.head.1 true
  rw [d] at p
  have i := (List.cons.inj (f.symm.trans u)).2
  have l := q.body
  rw [lifted,d] at l
  have eq : render (clear g ys) = t := List.append_cancel_left (as:=[1,2,4]) l
  rw [i] at h ⊢
  rw [←eq]
  exact ⟨o,Trace.legal k p h (by simp)⟩

theorem lead_range (m : ℕ) (ds : Blocks) : m < leading m ds ∧ leading m ds ≤ m+2 := by
  unfold leading;split <;> omega

theorem Trace.change (p : Trace b pre u v) (e : Agree pre pre' u) : Trace b pre' u v := by
  induction p generalizing pre' with
  | done => exact .done _
  | keep o l _ ih => exact .keep ((e _ rfl _ le_rfl).symm.trans o) l (ih (e.keep _))
  | @hole pre m ds w y u v p l a o s r _ ih =>
    refine .hole p l a ?_ s r (ih ?_)
    · obtain ⟨_,k⟩ := a.data.2.1;rw [k,List.cons_append] at e
      exact (e _ rfl _ le_rfl).symm.trans o
    obtain ⟨_,k⟩ := a.data.2.1
    have h := a.data.1
    rw [k,List.cons_append] at e;rw [k] at h ⊢
    exact Agree.hole (show Agree pre pre' (leading m ds::_) from e) h h s

theorem near (o : owner pre i = some m) (l : m+2 < i)
    (f : owner pre (leading n ds) = some n) :
    i < leading n ds ↔ i < n+1 := by
  have a := lead_range n ds
  constructor
  · intro k;by_contra! r
    have e := Option.some.inj (o.symm.trans (owner_lower f (by omega) k.le));omega
  omega

theorem apart (o : owner pre i = some m) (l : m+2 < i)
    (f : owner pre (leading n ds) = some n) : i ≠ leading n ds ∧ i ≠ n+1 := by
  have a := lead_range n ds
  constructor <;> intro k <;>
    have e := Option.some.inj (o.symm.trans (owner_lower f (by omega) (by omega))) <;> omega

theorem different (o : owner pre (leading m ds) = some m)
    (f : owner pre (leading n es) = some n) (z : m ≠ n) :
    leading m ds ≠ leading n es ∧ (leading m ds < leading n es ↔ m+1 < n+1) := by
  have a := lead_range n es;have c := lead_range m ds
  have k : leading m ds ≠ leading n es := by intro e;rw [e,f] at o;exact z (Option.some.inj o).symm
  exact ⟨k,by omega⟩

theorem Trace.order (o : Named.BookOrder Codec.words Y b) (p : Trace b pre u v) (q : Trace b pre w z) :
    u < w ↔ v < z := by
  induction p generalizing w z with
  | done =>
    cases q with
    | done => rfl
    | keep => exact iff_of_true List.Lex.nil List.Lex.nil
    | @hole _ m _ _ _ _ _ p _ a =>
      obtain ⟨_,e⟩ := a.data.2.1
      obtain ⟨_,f⟩ := R5ZRenameY.start p.point p.2.1 m
      rw [e,f];exact iff_of_true List.Lex.nil List.Lex.nil
  | @keep pre i m u v a l _ ih =>
    cases q with
    | done => simp
    | @keep _ j _ _ _ _ _ n =>
      by_cases e : i = j
      · subst j;simpa using ih n
      simp [List.cons_lt_cons_iff,e]
    | @hole _ n es _ _ _ _ p _ f k =>
      obtain ⟨_,e⟩ := f.data.2.1
      obtain ⟨_,g⟩ := R5ZRenameY.start p.point p.2.1 n
      simp [e,g,List.cons_lt_cons_iff,(apart a l k).1,(apart a l k).2,near a l k]
  | @hole pre m ds x y u v p l a k s r _ ih =>
    obtain ⟨_,e⟩ := a.data.2.1
    obtain ⟨_,f⟩ := R5ZRenameY.start p.point p.2.1 m
    cases q with
    | done => simp
    | keep g h =>
      have n := apart g h k
      have t := near g h k
      simp only [e,f,List.cons_append,List.cons_lt_cons_iff,n.1.symm,n.2.symm,false_and,or_false]
      omega
    | @hole _ n es i j w z q _ a' k' sw sz next =>
      by_cases h : m = n
      · subst n
        have c := Paid.compare o (by omega : 4 ≤ m) p q
        have d := Paid.compare o (by omega : 4 ≤ m) q p
        rcases lt_trichotomy (emit (.hole m ds x)) (emit (.hole m es i)) with g|g|g
        · exact iff_of_true (extend_lt s a'.data.1 g) (extend_lt r (low_out q.point m).1 (c.mp g))
        · have eq := le_antisymm (le_of_not_gt (fun h => (d.mpr h).ne g.symm)) (le_of_not_gt (fun h => (c.mpr h).ne g))
          rw [g,eq,Thin.lex_left,Thin.lex_left];rw [←g] at next;exact ih next
        exact iff_of_false (extend_lt sw a.data.1 g).not_gt (extend_lt sz (low_out p.point m).1 (d.mp g)).not_gt
      obtain ⟨_,i'⟩ := a'.data.2.1
      obtain ⟨_,j'⟩ := R5ZRenameY.start q.point q.2.1 n
      have t := different k k' h
      simp [e,f,i',j',List.cons_lt_cons_iff,t.1,t.2,h]
end R5ZRaiseGridY
