import R5ZZoneYRunPosition
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
variable {g : Zones}

def purge (g : Zones) : Zones :=
  g.foldr (fun c next => match c with
    | .keep _ => c :: next
    | .hole _ ds y => if ds = [] ∧ y = [] then next else c :: next) []

theorem purge_keep : purge (.keep x :: g) = .keep x :: purge g := rfl

theorem purge_hole : purge (.hole m ds v :: g) =
    if ds = [] ∧ v = [] then purge g else .hole m ds v :: purge g := rfl

theorem render_purge (g : Zones) : render (purge g) = render g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    cases c with
    | keep => rw [purge_keep,render_keep,ih,render_keep]
    | hole m ds y =>
      rw [purge_hole,render_hole];split
      · next e => rw [e.1,e.2,ih];rfl
      rw [render_hole,ih]

theorem Legal.purge (a : Legal p pre g) (e : Agree pre u (render g))
    (l : (values g).length = ys.length) (n : Native Y ys) :
    Legal p u (R5ZZoneYRun.purge (refill g ys)) ∧
    ∀ b, Stop b (render g) → Stop b (render (R5ZZoneYRun.purge (refill g ys))) := by
  induction a generalizing u ys with
  | nil => exact ⟨.nil _,fun _ h => h⟩
  | @keep pre g x m o b _ ih =>
    rw [render_keep] at e
    exact ⟨.keep ((e x rfl x le_rfl).symm.trans o) b (ih (e.keep _) l n).1,fun _ h => h⟩
  | @hole pre g m ds v a o s _ ih =>
    rw [values_hole,List.length_cons] at l
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have z := n y List.mem_cons_self
      have f : Native Y ys := fun _ h => n _ (.tail _ h)
      obtain ⟨b,⟨t,k⟩,_⟩ := a.data
      rw [render_hole,k,List.cons_append] at e ⊢
      rw [k] at b ih
      have j := (show Agree pre u (leading m ds :: t) from e)
      change Legal p u (R5ZZoneYRun.purge (.hole m ds y :: refill g ys)) ∧ _
      have d : R5ZZoneYRun.purge (refill (.hole m ds v :: g) (y :: ys)) =
          if ds = [] ∧ y = [] then R5ZZoneYRun.purge (refill g ys)
          else .hole m ds y :: R5ZZoneYRun.purge (refill g ys) := by
        change R5ZZoneYRun.purge (.hole m ds y :: refill g ys) = _
        rw [purge_hole]
      rw [purge_hole,d]
      split
      · have w := j.hole b (v:=[]) (by simp [Above]) s
        rw [List.append_nil] at w
        obtain ⟨q,r⟩ := ih w (Nat.succ.inj l) f
        refine ⟨q,fun i h x m' => (r _ s _ m').trans ?_⟩
        have := h (leading m ds) rfl
        unfold leading at this;split at this <;> omega
      next h =>
        have valid : Valid p m ds y := ⟨a.pieces,a.plain,z,fun d q => h ⟨d,(empty_iff z m).mp q⟩⟩
        obtain ⟨c,⟨r,w⟩,_⟩ := valid.data
        obtain ⟨q,r⟩ := ih (j.hole b c s) (Nat.succ.inj l) f
        refine ⟨.hole valid ((j _ rfl _ le_rfl).symm.trans o) (r _ s) q,?_⟩
        rw [render_hole,w,List.cons_append];exact fun _ h => h

theorem reextract_all (i : R5ZYZone.Internal w) (l : (values (atHead p w)).length = ys.length)
    (n : Native Y ys) : atHead p (putHead p w ys) = purge (refill (atHead p w) ys) := by
  obtain ⟨g,e,a,_⟩ := actual i p
  rw [putHead,e];rw [e] at l
  have q := (a.purge (u:=[1,2,4]) (ys:=ys) (fun _ _ _ _ => rfl) l n).1
  change atHead p (4 :: render (refill g ys)) = front (purge (refill g ys))
  rw [← render_purge (refill g ys),at_four,q.scan le_rfl]

theorem purge_nonzero (h : v ≠ []) : v ∈ values (purge g) ↔ v ∈ values g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    cases c with
    | keep => exact ih
    | hole =>
      rw [purge_hole,values_hole];split
      · next a => rw [a.2,List.mem_cons,or_iff_right h];exact ih
      rw [values_hole,List.mem_cons,List.mem_cons,ih]

theorem directory_all (i : R5ZYZone.Internal w) (l : (values (atHead p w)).length = ys.length)
    (n : Native Y ys) : words.directory (values (atHead p (putHead p w ys))) = words.directory ys := by
  rw [reextract_all i l n]
  conv => rhs;rw [← refill_values l]
  generalize refill (atHead p w) ys = g
  apply List.Pairwise.eq_of_mem_iff (Table.sorted _) (Table.sorted _)
  intro x
  change x ∈ words.directory (values (purge g)) ↔ x ∈ words.directory (values g)
  rw [member_directory,member_directory]
  have q (v) (h : x ∈ leaves (words.read v).term) : v ≠ [] := by
    rintro rfl;change x ∈ ([] : Blocks) at h;contradiction
  exact ⟨fun ⟨v,b,c⟩ => ⟨_,(purge_nonzero (q v c)).mp b,c⟩,
    fun ⟨v,b,c⟩ => ⟨_,(purge_nonzero (q v c)).mpr b,c⟩⟩

theorem Legal.no_kids (a : Legal false pre g) : ∀ m ds y, Cell.hole m ds y ∈ g → ds = [] := by
  induction a with
  | nil => simp
  | keep _ _ _ ih => simpa using ih
  | hole q _ _ _ ih =>
    intro m ds y h;rcases List.mem_cons.mp h with e|e
    · exact (Cell.hole.inj e).2.1.trans (q.plain rfl)
    exact ih _ _ _ e

theorem purge_plain (a : ∀ m ds y, Cell.hole m ds y ∈ g → ds = []) (ys : Blocks) :
    values (purge (refill g ys)) = (values (refill g ys)).filter (· != []) := by
  induction g generalizing ys with
  | nil => rfl
  | cons c g ih =>
    have k := ih (fun m ds y h => a m ds y (.tail _ h))
    cases c with
    | keep => exact k ys
    | hole m ds y =>
      obtain rfl := a m ds y List.mem_cons_self
      by_cases e : (ys.head?).getD [] = []
      · simp [refill_hole,purge_hole,e,k,values_hole]
      simp [refill_hole,purge_hole,e,k,values_hole]

theorem ordinary_all (i : R5ZYZone.Internal w) (l : (names w).length = ys.length) (n : Native Y ys) :
    names (replace w ys) = ys.filter (· != []) ∧ supportLeaves (replace w ys) = words.directory ys := by
  refine ⟨?_,directory_all (p:=false) i l n⟩
  change values (atHead false (putHead false w ys)) = _
  rw [reextract_all i l n,purge_plain,refill_values l]
  obtain ⟨g,e,a,_⟩ := actual i false
  rw [e];simpa [front] using a.no_kids

end R5ZZoneYRun
