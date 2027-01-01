import R5ZRaisedYInverse
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun R5ZYZone R5ZTreeY R5Z.Cantor
open R5Z.Letter hiding Stop
open R5Z.Outer.Y (initial)
variable {w t v u d h : Word} {ys xs ds : Blocks}

abbrev Books := Named.Books Word Word

def prices (w : Word) := Named.promote Codec.words w.length (trees w)

def promote (w : Word) : Option (Books × Blocks) := do
  let ys ← prices w
  let bs ← raisedLetters (lifted w ys)
  return (book w,bs)

def fuel (ys : Blocks) := ys.foldr (fun y n =>
  max ((Codec.words.labels y).map (fun a => a.budget+1) |>.getD 0) n) 0

theorem depth {n : ℕ} {a : ChargeLabel.Layer} {s : Tree} {b : Books}
    (e : Named.unassign Codec.words b n a = some s) : Named.height s ≤ n := by
  induction n generalizing s a with
  | zero => contradiction
  | succ n ih =>
    change Named.unassignStep Codec.words b (n+1) (Named.unassign Codec.words b n) a = some s at e
    cases a with
    | low =>
      rw [Named.unassignStep] at e
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact Nat.succ_le_succ (Nat.zero_le _)
    | tree i a c =>
      simp only [Named.unassignStep,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at e
      obtain ⟨_,_,_,j,_,k,g⟩ := e
      cases g
      exact Nat.succ_le_succ (max_le (ih j) (ih k))

theorem fuel_ok {b : Books} {ts : List Tree} {s : Tree}
    (e : Named.demote Codec.words b ys = some ts) (m : s ∈ ts) : Named.height s ≤ fuel ys := by
  obtain ⟨y,l,f⟩ := Table.memberRight (Table.map_iff.mp e) m
  rw [Named.demoteOne,Option.bind_eq_bind,Option.bind_eq_some_iff] at f
  obtain ⟨a,p,k⟩ := f
  refine (depth k).trans ?_
  clear e
  induction ys with
  | nil => contradiction
  | cons x ys ih =>
    rw [fuel,List.foldr_cons]
    rcases List.mem_cons.mp l with rfl|l
    · rw [p];exact le_max_left _ _
    exact le_trans (ih l) (le_max_right _ _)

def demote (b : Books) (bs : Blocks) : Option Word :=
  let t := raisedRestore (LetterRun.letters (YRestore.joinLetters bs))
  let g := extractZones t
  (Named.demote Codec.words b (values g)).map (installTrees (fuel (values g)) g)

structure Stage (w t v : Word) (ys xs : Blocks) : Prop where
  head : RealHead w
  price : prices w = some ys
  read : Named.demote Codec.words (book w) ys = some (trees w)
  native : Codec.Native Y ys
  body : lifted w ys = base t
  values_eq : names (4 :: t) = ys
  directory_eq : Codec.words.directory ys =
    (List.range ((book w).old.length + (book w).high.length)).map Codec.words.tag
  cut : cut7 t = (v,xs)
  high : High initial v
  seven : Sevens xs
  eq : t = v ++ xs.flatten

theorem stage (a : RealHead w) : ∃ ys t v xs, Stage w t v ys xs := by
  obtain ⟨ys,p,q,b,_,_,k,_⟩ := promotion a.1
  obtain ⟨_,j,_,g,y,z,e⟩ := reread a.1 q b
  obtain ⟨l,n⟩ := positive a.1 q
  obtain ⟨r,f,c,d⟩ := actual a.1 true
  obtain ⟨v,h,o⟩ := a.2
  have hi : Above 6 (render r) := (List.cons.inj (h.symm.trans d)).2 ▸ o
  have fit := fits_pos l b n
  rw [f] at fit
  have l' := high_clear c (ys:=ys) fit n (by decide) hi
  have e' : lifted w ys = base (render (clear r ys)) := by rw [lifted,f];rfl
  change lifted w ys = base (render g) at e
  have eq := List.append_cancel_left (as:=anchor) (e'.symm.trans e)
  rw [eq] at l'
  have sc : Scan initial (render g) := scanned y z l' (n:=0) (by simp [Outer.Y.hidden])
  obtain ⟨⟨v',xs⟩,m⟩ : ∃ u, cut7 (render g) = u := ⟨_,rfl⟩
  obtain ⟨a',s,r',_⟩ := cut_spec l' m
  rw [r'] at sc
  rw [e] at j
  exact ⟨ys,render g,v',xs,a,p,q,b,e,j,k,m,prefix_high a' sc,s,r'⟩

theorem Stage.frame (a : Stage w t v ys xs) (p : Pairs xs ds) (b : Bound v t ds) :
    Frame t v xs ds := ⟨a.cut,a.high,a.seven,a.eq,p,b⟩

theorem Stage.readback (a : Stage w t v ys xs) :
    (Named.demote Codec.words (book w) (values (extractZones (base t)))).map
      (installTrees (fuel (values (extractZones (base t)))) (extractZones (base t))) = some w := by
  have e := a.values_eq
  change values (extractZones (base t)) = ys at e
  rw [e,a.read,Option.map_some,installTrees,←a.body,(reread a.head.1 a.read a.native).1,clear_update]
  have q : (trees w).map (writeAt (fuel ys)) = packets (atHead true w) := by
    rw [trees,List.map_map]
    exact (List.map_congr_left (g:=id) (by
      rintro ⟨ds,u⟩ b;exact (real_packet a.head.1 b).1.write (fuel_ok a.read (List.mem_map.mpr ⟨_,b,rfl⟩)))).trans (List.map_id _)
  rw [q,update_same];exact congrArg some (install_promoted a.head.1)

theorem Stage.finite (a : Stage w t v ys xs) :
    ∀ z ∈ Codec.words.directory (names (4 :: t)), ∃ i, z = Codec.words.tag i := by
  rw [a.values_eq,a.directory_eq]
  intro z k
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
  exact ⟨i,rfl⟩

theorem Stage.result (a : Stage w t v ys xs) (p : Pairs xs ds) (b : Bound v t ds)
    (s : Sorted xs) (h : NeedCap v ds → Internal (4 :: v))
    (k : ∀ d ∈ ds, ∀ z ∈ supportLeaves d, ∃ i, z = Codec.words.tag i) :
    promote w = some (book w,topped v ds) ∧
    (topped v ds = [] ∨ Admissible (topped v ds)) ∧
    demote (book w) (topped v ds) = some w ∧
    (∀ f ∈ (book w).high, RealHead f ∧ f < w ∧ f.length < w.length) ∧
    ∀ d ∈ topped v ds, R5ZYFirst.Native d ∧ R5ZTreeY.pack (d.length+1) (tree d) = d := by
  have f := a.frame p b
  have r := f.admitted s h a.finite k
  refine ⟨?_,r,?_,fun _ m => high_size a.head.1 m,?_⟩
  · simp only [promote,a.price,Option.bind_eq_bind,Option.bind_some,a.body,f.exec.1];rfl
  · rw [demote,rejoin r,f.exec.2];exact a.readback
  intro d m
  exact ⟨f.native h d m,(native_tree (f.native h d m)).2.1⟩

theorem clear_empty {g : Zones} (e : values g = []) : clear g [] = g := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    cases x with
    | keep => exact congrArg (List.cons _) (ih e)
    | hole => contradiction

theorem Stage.no_seven (a : Stage w t v ys xs) (h : Above 7 t) : v = t ∧ xs = [] := by
  have u := a.eq
  cases y : xs with
  | nil => rw [y,List.flatten_nil,List.append_nil] at u;exact ⟨u.symm,rfl⟩
  | cons x xs =>
    have j := a.seven;rw [y] at j
    obtain ⟨_,rfl,_⟩ := j _ List.mem_cons_self
    have b := h 7 (by rw [u,y];simp);omega

theorem Stage.single (a : Stage w t v ys xs) (h : Above 7 t) :
    promote w = some (book w,topped t []) ∧
    raisedRestore (topped t []) = base t ∧
    (topped t [] = [4 :: t] ↔ t ≠ [] ∧ bit (4 :: t) = false) := by
  obtain ⟨rfl,rfl⟩ := a.no_seven h
  have f := a.frame (ds:=[]) .nil trivial
  refine ⟨?_,f.exec.2,f.self.trans (and_congr_right fun _ => and_iff_right h)⟩
  simp only [promote,a.price,Option.bind_eq_bind,Option.bind_some,a.body,f.exec.1];rfl

/-- 无整片且无 7。包含底、原样自返和仅末位修正三种情况。 -/
theorem bare (a : RealHead (4 :: t)) (h : Above 7 t) (n : values (atHead true (4 :: t)) = []) :
    promote (4 :: t) = some (book (4 :: t),topped t []) ∧
    (topped t [] = [] ∨ Admissible (topped t [])) ∧
    demote (book (4 :: t)) (topped t []) = some (4 :: t) ∧
    (topped t [] = [4 :: t] ↔ t ≠ [] ∧ bit (4 :: t) = false) := by
  obtain ⟨ys,u,v,xs,r⟩ := stage a
  have l := (positive a.1 r.read).1
  rw [n] at l
  obtain rfl := List.length_eq_zero_iff.mp l.symm
  have z := r.body
  rw [lifted,clear_empty n] at z
  have e : base t = base u := (R5ZZoneYRun.restore a.1 true).symm.trans z
  obtain rfl := List.append_cancel_left (as:=anchor) e
  obtain ⟨rfl,rfl⟩ := r.no_seven h
  obtain ⟨p,j,g,_⟩ := r.result (ds:=[]) .nil trivial .nil (fun _ => a.1) (by simp)
  exact ⟨p,j,g,(r.single h).2.2⟩
end R5ZRaisedY
