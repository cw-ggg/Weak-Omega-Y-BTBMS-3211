import R5ZZoneYRunCore
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}

inductive Cell where
  | keep (digit : ℕ)
  | hole (owner : ℕ) (kids : Blocks) (value : Word)
  deriving Repr, DecidableEq
abbrev Zones := List Cell

def emit : Cell → Word
  | .keep x => [x]
  | .hole m ds v => kidsOut m ds ++ lowOut m v

def render (g : Zones) := g.flatMap emit

def values (g : Zones) : List (List ℕ) := g.filterMap fun c => match c with
  | .keep _ => none
  | .hole _ _ v => some v

def body (g : Zones) : List ℤ := g.map fun c => match c with
  | .keep x => x
  | .hole m _ _ => -(m : ℤ)

def kids (g : Zones) : List Blocks := g.filterMap fun c => match c with
  | .keep _ => none
  | .hole _ ds _ => some ds

def limit (p : Bool) (m : ℕ) := if p then m+2 else m+1

def layer (p : Bool) (m : ℕ) (v : Word) : Cell :=
  if p then .hole m (kidsIn m (v.takeWhile (· > m+1))) (lowIn m (v.dropWhile (· > m+1)))
  else .hole m [] (lowIn m v)

def sweepStep (p : Bool) (next : Word → Word → Zones) : Word → Word → Zones
  | _, [] => []
  | pre, x :: t =>
    match owner pre x with
    | none => []
    | some m => if x ≤ limit p m then
        let chunk := x :: t.takeWhile (· > m)
        layer p m chunk :: next (pre ++ chunk) (t.dropWhile (· > m))
      else .keep x :: next (pre ++ [x]) t

def sweep (p : Bool) : ℕ → Word → Word → Zones :=
  Nat.rec (motive:=fun _ => Word → Word → Zones) (fun _ _ => []) (fun _ => sweepStep p)

theorem sweep_cons : sweep p (n+1) pre (x :: t) =
    match owner pre x with
    | none => []
    | some m => if x ≤ limit p m then
        let chunk := x :: t.takeWhile (· > m)
        layer p m chunk :: sweep p n (pre ++ chunk) (t.dropWhile (· > m))
      else .keep x :: sweep p n (pre ++ [x]) t := by rfl

def fullHead (h : Word) := 1 :: 2 :: h
def dropBase (w : Word) := w.drop 2

def extractZones (input : Word) (promotion : Bool := false) : Zones :=
  let t := if promotion then fullHead input else input
  let j := if promotion then 3 else 2
  (t.take j).map Cell.keep ++ sweep promotion (t.drop j).length (t.take j) (t.drop j)

def install (g : Zones) (promotion : Bool := false) :=
  if promotion then dropBase (render g) else render g

def atHead (p : Bool) (h : Word) := extractZones (if p then h else fullHead h) p
def names (h : Word) := values (atHead false h)
def supportLeaves (h : Word) := words.directory (names h)

def leading (m : ℕ) (ds : Blocks) := if ds = [] then m+1 else m+2

structure Valid (p : Bool) (m : ℕ) (ds : Blocks) (v : Word) : Prop where
  pieces : Pieces ds
  plain : p = false → ds = []
  point : Point v
  live : ds = [] → lowOut m v ≠ []

theorem Valid.data (a : Valid p m ds v) :
    Above m (emit (.hole m ds v)) ∧
    (∃ t, emit (.hole m ds v) = leading m ds :: t) ∧ leading m ds ≤ limit p m ∧
    layer p m (emit (.hole m ds v)) = .hole m ds v := by
  obtain ⟨i,b,c⟩ := kids_out a.pieces m
  obtain ⟨j,d,e⟩ := low_out a.point m
  refine ⟨?_,?_,?_,?_⟩
  · intro k h;rcases List.mem_append.mp h with h|h
    · exact lt_trans (Nat.lt_succ_self _) (i _ h)
    exact j _ h
  · rcases c with rfl|⟨t,f⟩
    · obtain ⟨t,k⟩ := e.resolve_left (a.live rfl);exact ⟨t,k⟩
    have g : ds ≠ [] := by rintro rfl;contradiction
    rw [emit,f,List.cons_append,leading,if_neg g];exact ⟨_,rfl⟩
  · cases p
    · rw [a.plain rfl];exact le_rfl
    unfold leading limit;split <;> simp
  · cases p
    · rw [a.plain rfl];exact congrArg (Cell.hole m []) d
    have k : Stop (m+1) (lowOut m v) := by
      rcases e with f|⟨_,f⟩ <;> simp [Stop,f]
    obtain ⟨l,r⟩ := cut i k
    simp only [emit,layer,if_true,l,r,b,d]

inductive Legal (p : Bool) : Word → Zones → Prop where
  | nil (pre : Word) : Legal p pre []
  | keep {pre : Word} {g : Zones} {x m : ℕ} (o : owner pre x = some m) (b : limit p m < x)
      (rest : Legal p (pre ++ [x]) g) : Legal p pre (.keep x :: g)
  | hole {pre : Word} {g : Zones} {m : ℕ} {ds : Blocks} {v : Word} (a : Valid p m ds v) (o : owner pre (leading m ds) = some m)
      (s : Stop m (render g)) (rest : Legal p (pre ++ emit (.hole m ds v)) g) :
      Legal p pre (.hole m ds v :: g)

theorem owner_data (a : 4 ∈ pre) (b : 4 < x) :
    ∃ m, owner pre x = some m ∧ owner (fullHead pre) x = some m ∧ m < x ∧
      ∃ u v, pre = u ++ m :: v ∧ Above m v := by
  cases h : owner pre x with
  | none =>
    have z := List.find?_eq_none.mp h 4 (List.mem_reverse.mpr a)
    exact (z (decide_eq_true b)).elim
  | some m =>
    have q : owner (fullHead pre) x = some m := by
      change owner ([1,2] ++ pre) x = _
      unfold owner at *;rw [List.reverse_append,List.find?_append,h];rfl
    obtain ⟨k,u,v,f,g⟩ := List.find?_eq_some_iff_append.mp h
    have e := congrArg List.reverse f
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at e
    have l : m < x := of_decide_eq_true k
    refine ⟨m,rfl,q,l,v.reverse,u.reverse,e,?_⟩
    intro i y; have := g i (List.mem_reverse.mp y);simp at this;omega

theorem layer_spec (i : R5ZYZone.Internal w) (eq : w = (u ++ m :: v) ++ ((x :: t) ++ r))
    (b : Above m v) (c : Above m (x :: t)) (d : x ≤ limit p m) :
    ∃ ds y, layer p m (x :: t) = .hole m ds y ∧ Valid p m ds y ∧
      emit (.hole m ds y) = x :: t := by
  have l := c x List.mem_cons_self
  cases p with
  | false =>
    change x ≤ m+1 at d
    obtain rfl : x = m+1 := by omega
    have z : Zone w m t := ⟨u,v,r,eq,b,fun _ h => c _ (.tail _ h)⟩
    obtain ⟨h,k,_⟩ := low_in i c (.inr ⟨_,rfl,z⟩)
    have h1 : lowOut m (lowIn m ((m+1) :: t)) ≠ [] := ne_of_eq_of_ne k (List.cons_ne_nil _ _)
    refine ⟨[],lowIn m ((m+1) :: t),rfl,⟨by simp [Pieces],fun _ => rfl,h,fun _ => h1⟩,?_⟩
    rw [emit,show kidsOut m [] = [] from rfl,List.nil_append,k]
  | true =>
    change x ≤ m+2 at d
    let f := (x :: t).takeWhile (· > m+1)
    let g := (x :: t).dropWhile (· > m+1)
    have e : f ++ g = x :: t := List.takeWhile_append_dropWhile
    have aa : Above (m+1) f := above_take _ _
    have ab : Above m g := by rw [← e] at c;exact fun _ h => c _ (List.mem_append_right f h)
    have ac : Stop (m+1) g := stop_drop _ _
    obtain ⟨h,k⟩ := kids_in aa (by
      cases j : f with
      | nil => exact .inl rfl
      | cons a y =>
        rw [j,List.cons_append] at e
        have := (List.cons.inj e).1
        have z := aa a (by rw [j];simp)
        exact .inr ⟨y,by rw [show a = m+2 by omega]⟩)
    obtain ⟨q,y,_⟩ := low_in i ab (by
      cases j : g with
      | nil => exact .inl rfl
      | cons a z =>
        have := ab a (by rw [j];simp)
        have := ac a (by rw [j];rfl)
        obtain rfl : a = m+1 := by omega
        refine .inr ⟨z,rfl,u,v ++ f,r,?_,?_,fun _ h => ab _ (by rw [j];exact .tail _ h)⟩
        · rw [eq,← e,j];simp
        intro i h;rcases List.mem_append.mp h with h|h
        · exact b _ h
        exact lt_trans (Nat.lt_succ_self _) (aa _ h))
    refine ⟨kidsIn m f,lowIn m g,rfl,⟨h,by simp,q,?_⟩,?_⟩
    · intro a h;rw [a] at k;rw [← k,← y,h] at e;exact List.cons_ne_nil _ _ e.symm
    rw [emit,k,y,e]

end R5ZZoneYRun
