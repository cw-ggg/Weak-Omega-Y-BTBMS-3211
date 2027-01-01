import R5ZZoneYRunLegal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
variable {g k : Zones}

theorem pack_one : pack [1] = [] := by rfl
theorem unpack_nil : unpack [] = [1] := by rfl

theorem empty_iff (a : Point v) (m : ℕ) : lowOut m v = [] ↔ v = [] := by
  constructor
  · intro e
    have h := (low_out a m).2.1
    rw [e] at h;exact h.symm.trans pack_one
  rintro rfl;rw [lowOut,unpack_nil];rfl

def refill (g : Zones) : Blocks → Zones :=
  g.foldr (fun c next ys => match c with
    | .keep x => .keep x :: next ys
    | .hole m ds _ => .hole m ds (ys.headD []) :: next ys.tail) (fun _ => [])

def Fits (g : Zones) : Blocks → Prop :=
  g.foldr (fun c next ys => match c, ys with
    | .keep _, _ => next ys
    | .hole _ _ _, [] => False
    | .hole _ ds _, y :: tail => Point y ∧ (ds = [] → y ≠ []) ∧ next tail) (fun ys => ys = [])

theorem fits_cons : Fits (.hole m ds v :: g) (u :: ys) ↔
    Point u ∧ (ds = [] → u ≠ []) ∧ Fits g ys := Iff.rfl

theorem refill_keep : refill (.keep x :: g) ys = .keep x :: refill g ys := rfl

theorem refill_hole : refill (.hole m ds v :: g) ys =
    .hole m ds (ys.headD []) :: refill g ys.tail := rfl

theorem refill_same (g : Zones) : refill g (values g) = g := by
  induction g with
  | nil => rfl
  | cons c g ih => cases c <;> simp only [values_keep,values_hole,refill_keep,refill_hole,List.tail_cons,ih];rfl

theorem refill_over (g : Zones) (ds ys : Blocks) : refill (refill g ds) ys = refill g ys := by
  induction g generalizing ds ys with
  | nil => rfl
  | cons c g ih => cases c <;> simp only [refill_keep,refill_hole,ih]

theorem refill_shape (g : Zones) (ys : Blocks) :
    body (refill g ys) = body g ∧ kids (refill g ys) = kids g := by
  induction g generalizing ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons c g ih =>
    cases c with
    | keep x => exact ⟨congrArg (List.cons _) (ih ys).1,(ih ys).2⟩
    | hole m ds v => exact ⟨congrArg (List.cons _) (ih ys.tail).1,congrArg (List.cons _) (ih ys.tail).2⟩

theorem refill_values (l : (values g).length = ys.length) : values (refill g ys) = ys := by
  induction g generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp l.symm).symm
  | cons c g ih =>
    cases c with
    | keep => exact ih l
    | hole =>
      rw [values_hole,List.length_cons] at l
      cases ys with
      | nil => contradiction
      | cons y ys => exact congrArg (List.cons y) (ih (Nat.succ.inj l))

theorem Fits.length (a : Fits g ys) : (values g).length = ys.length := by
  induction g generalizing ys with
  | nil => rw [show ys = [] from a];rfl
  | cons c g ih =>
    cases c with
    | keep => exact ih a
    | hole =>
      cases ys with
      | nil => exact False.elim a
      | cons y ys => rw [fits_cons] at a;exact congrArg Nat.succ (ih a.2.2)

theorem fits_pos (l : (values g).length = ys.length) (b : Native Y ys)
    (z : ∀ y ∈ ys, y ≠ []) : Fits g ys := by
  induction g generalizing ys with
  | nil => exact List.length_eq_zero_iff.mp l.symm
  | cons c g ih =>
    cases c with
    | keep => exact ih l b z
    | hole =>
      rw [values_hole,List.length_cons] at l
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [fits_cons]
        exact ⟨b _ List.mem_cons_self,fun _ => z _ List.mem_cons_self,ih (Nat.succ.inj l) (fun _ h => b _ (.tail _ h))
          (fun _ h => z _ (.tail _ h))⟩

def Agree (pre u t : Word) := ∀ i ∈ t.head?, ∀ y ≤ i, owner pre y = owner u y

theorem Agree.keep (a : Agree pre u (x :: t)) (r : Word) : Agree (pre ++ [x]) (u ++ [x]) r := by
  intro i _ y _
  unfold owner;rw [List.reverse_append,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.singleton_append,List.find?_cons,List.find?_cons]
  by_cases h : x < y
  · simp [h]
  simpa [h,owner] using a x rfl y (le_of_not_gt h)

theorem bypass (h : Above m t) (b : x ≤ m) : owner (pre ++ t) x = owner pre x := by
  have k : t.reverse.find? (· < x) = none := by
    apply List.find?_eq_none.mpr
    intro i g; have := h i (List.mem_reverse.mp g);simp;omega
  rw [owner,List.reverse_append,List.find?_append,k];rfl

theorem Agree.hole (a : Agree pre u (x :: t)) (b : Above m (x :: t))
    (c : Above m v) (s : Stop m r) : Agree (pre ++ (x :: t)) (u ++ v) r := by
  intro i h y l
  have k := l.trans (s i h)
  rw [bypass b k,bypass c k];exact a x rfl y (k.trans (b _ List.mem_cons_self).le)

theorem Legal.transfer (h : Legal p pre g) (f : Fits g ys) (e : Agree pre u (render g)) :
    Legal p u (refill g ys) ∧ (render (refill g ys)).head? = (render g).head? := by
  induction h generalizing u ys with
  | nil => exact ⟨.nil _,rfl⟩
  | @keep pre g x m o l _ ih =>
    rw [render_keep] at e
    exact ⟨.keep ((e x rfl x le_rfl).symm.trans o) l (ih f (e.keep _)).1,rfl⟩
  | @hole pre g m ds v a o s _ ih =>
    cases ys with
    | nil => exact False.elim f
    | cons y ys =>
      rw [fits_cons] at f
      have q : Valid p m ds y := ⟨a.pieces,a.plain,f.1,fun d => mt (empty_iff f.1 m).mp (f.2.1 d)⟩
      obtain ⟨b,⟨t,k⟩,_⟩ := a.data
      obtain ⟨c,⟨r,j⟩,_⟩ := q.data
      rw [render_hole,k,List.cons_append] at e
      rw [k] at b ih
      obtain ⟨z,h'⟩ := ih f.2.2 ((show Agree pre u (leading m ds :: t) from e).hole b c s)
      change Legal p u (.hole m ds y :: refill g ys) ∧
        (render (.hole m ds y :: refill g ys)).head? = _
      refine ⟨.hole q ((e _ rfl _ le_rfl).symm.trans o) ?_ z,?_⟩
      · unfold Stop;rw [h'];exact s
      rw [render_hole,render_hole,k,j];rfl

def putHead (p : Bool) (h : Word) (ys : Blocks) := dropBase (render (refill (atHead p h) ys))

theorem Legal.reread (a : Legal p [1,2,4] g) (f : Fits (front g) ys) :
    atHead p (dropBase (render (refill (front g) ys))) = refill (front g) ys := by
  have q := (a.transfer (ys:=ys) f (u:=[1,2,4]) (fun _ _ _ _ => rfl)).1
  change atHead p (4 :: render (refill g ys)) = front (refill g ys)
  rw [at_four,q.scan le_rfl]

theorem reextract (h : R5ZYZone.Internal w) (f : Fits (atHead p w) ys) :
    atHead p (putHead p w ys) = refill (atHead p w) ys := by
  obtain ⟨g,e,a,_⟩ := actual h p
  rw [putHead,e];rw [e] at f;exact a.reread f

theorem replace_data (h : R5ZYZone.Internal w) (f : Fits (atHead p w) ys) :
    body (atHead p (putHead p w ys)) = body (atHead p w) ∧
    kids (atHead p (putHead p w ys)) = kids (atHead p w) ∧
    values (atHead p (putHead p w ys)) = ys := by
  rw [reextract h f]
  exact ⟨(refill_shape _ _).1,(refill_shape _ _).2,refill_values f.length⟩

theorem undo (h : R5ZYZone.Internal w) (f : Fits (atHead p w) ys) :
    putHead p (putHead p w ys) (values (atHead p w)) = w := by
  rw [putHead,reextract h f,refill_over,refill_same,restore h];rfl

end R5ZZoneYRun
