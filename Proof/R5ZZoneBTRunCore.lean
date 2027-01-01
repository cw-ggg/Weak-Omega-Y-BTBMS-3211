import R5ZZoneBTRunBound

/-! BT 区间的双向递归。Body.gap 的父号 q 在线上写作 -(q+1)。 -/
set_option maxHeartbeats 1600000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial

structure Layer where
  kids : List Forest
  val : Forest
abbrev SignedCol := List (Int × Tree Int)
structure Body where
  cols : List SignedCol
structure Row where
  slots : List (ℕ × Body)

def Row.nil : Row := ⟨[]⟩
def Row.entry (q : ℕ) (h : Body) (c : Row) : Row := ⟨(q,h)::c.slots⟩
def wireRow (c : Row) : SignedCol := c.slots.map fun e => (.ofNat e.1,.node e.2.cols)
def marker : SignedCol → Option ℕ
  | (.negSucc q,_)::_ => some q
  | _ => none

def Body.nil : Body := ⟨[]⟩
def Body.gap (q : ℕ) (b : Body) : Body := ⟨[(.negSucc q,.empty)]::b.cols⟩
def Body.keep (c : Row) (b : Body) : Body := ⟨wireRow c::b.cols⟩
abbrev Zones := Body × List Layer
abbrev Rows := Row × List Layer
abbrev Forward := List (Option ℕ)
abbrev Back := List ℕ

def key (s : Forward) (p : ℕ) := (s[p]?.join).getD 0
def old (t : Back) (q : ℕ) := t[q]?.getD 0
def skip (s : Forward) (k : ℕ) := s ++ List.replicate k none

def pair (p : ℕ) : Column := bare p ++ lowRoot

def trigger (m : Bool) (c : Column) : Option ℕ :=
  match port c with
  | some p => some p
  | none => match c with
    | [(p,.node []),(0,.node [])] => if m then some p else none
    | _ => none

def unkid (r : ℕ) (cs : List Column) : Forest :=
  .node (doubleRoot :: (Tree.map (fun x => if r ≤ x then x+1-r else x) (.node cs)).cols)

theorem drop_lt (p : ℕ) (c : Column) (ds : List Column) :
    (ds.dropWhile (stays p)).length < (c::ds).length := by
  have l := congrArg List.length (show segment p ds ++ ds.dropWhile (stays p) = ds from List.takeWhile_append_dropWhile)
  rw [List.length_append] at l;rw [List.length_cons];omega

def peelStep (p : ℕ) : (cs : List Column) →
    (∀ ds : List Column, ds.length < cs.length → ℕ → Layer) → ℕ → Layer
  | [],_,_ => ⟨[],.empty⟩
  | c::ds,go,r =>
    if c = pair p then
      let part := segment (p+1) ds
      let w := go (ds.dropWhile (stays (p+1))) (drop_lt _ c ds) (r+1+part.length)
      ⟨unkid r part :: w.kids,w.val⟩
    else ⟨[],R5ZBTZone.rename r p (c::ds)⟩

def peel (r p : ℕ) (cs : List Column) := bounded List.length (peelStep p) cs r

theorem peel_nil (r p : ℕ) : peel r p [] = ⟨[],.empty⟩ := rfl

theorem peel_cons (r p : ℕ) (c : Column) (ds : List Column) :
    peel r p (c::ds) = if c = pair p then
      let part := segment (p+1) ds
      let w := peel (r+1+part.length) p (ds.dropWhile (stays (p+1)))
      ⟨unkid r part :: w.kids,w.val⟩
    else ⟨[],R5ZBTZone.rename r p (c::ds)⟩ := by
  unfold peel;rw [bounded_eq];rfl

def readLayer (m : Bool) (r p : ℕ) (cs : List Column) : Layer :=
  if m then peel r p cs else ⟨[],R5ZBTZone.rename r p cs⟩

def putLayer (r p : ℕ) (w : Layer) : List Column :=
  List.rec (motive:=fun _ : List Forest => ℕ → List Column) (fun n => paintAll n p w.val.cols)
    (fun a _ go n => pair p :: (shift 1 (n-1) (.node a.cols.tail)).cols ++
      go (n + a.cols.length)) w.kids r

theorem put_nil (r p : ℕ) (v : Forest) : putLayer r p ⟨[],v⟩ = paintAll r p v.cols := rfl

theorem put_cons (r p : ℕ) (a : Forest) (as : List Forest) (v : Forest) :
    putLayer r p ⟨a::as,v⟩ = pair p :: (shift 1 (r-1) (.node a.cols.tail)).cols ++
      putLayer (r+a.cols.length) p ⟨as,v⟩ := rfl

def gather (s : Forward) : (c : Column) → (∀ e, e ∈ c → Zones) → Rows :=
  List.rec (motive:=fun c : Column => (∀ e, e ∈ c → Zones) → Rows) (fun _ => (.nil,[]))
    (fun e _ recu go =>
      let h := go e (.head _)
      let t := recu (fun a l => go a (.tail _ l))
      (.entry (key s e.1) h.1 t.1,h.2 ++ t.2))

theorem gather_cons (s : Forward) (e : ℕ × Forest) (es : Column) (go : ∀ a, a ∈ e::es → Zones) :
    gather s (e::es) go =
      let h := go e (.head _)
      let t := gather s es (fun a l => go a (.tail _ l))
      (.entry (key s e.1) h.1 t.1,h.2 ++ t.2) := rfl

abbrev Reader := Forward → ℕ → Zones

def readStep (m : Bool) : (cs : List Column) → (∀ ds, mass ds < mass cs → Reader) → Reader
  | [],_,_,_ => (.nil,[])
  | c::ds,go,s,next =>
    match trigger m c with
    | some p =>
      let piece := c :: segment p ds
      let t := go (ds.dropWhile (stays p)) (by have := segment_mass p ds;have := rest_lt c ds;omega)
        (skip s piece.length) next
      (.gap (key s p) t.1, readLayer m s.length p piece :: t.2)
    | none =>
      let row := gather s c (fun e h => go e.2.cols (inner_lt h ds) (s ++ [some next]) (next+1))
      let t := go ds (rest_lt c ds) (s ++ [some next]) (next+1)
      (.keep row.1 t.1,row.2 ++ t.2)

def read (m : Bool) (s : Forward) (next : ℕ) (cs : List Column) : Zones :=
  bounded mass (readStep m) cs s next

theorem read_nil (m : Bool) (s : Forward) (n : ℕ) : read m s n [] = (.nil,[]) := rfl

theorem read_cons (m : Bool) (s : Forward) (next : ℕ) (c : Column) (ds : List Column) :
    read m s next (c::ds) =
    match trigger m c with
    | some p =>
      let piece := c :: segment p ds
      let t := read m (skip s piece.length) next (ds.dropWhile (stays p))
      (.gap (key s p) t.1, readLayer m s.length p piece :: t.2)
    | none =>
      let row := gather s c (fun e _ => read m (s ++ [some next]) (next+1) e.2.cols)
      let t := read m (s ++ [some next]) (next+1) ds
      (.keep row.1 t.1,row.2 ++ t.2) := by
  unfold read;rw [bounded_eq];rfl

abbrev Result (α : Type) := List Layer → Option (α × List Layer)
abbrev Writer := Back → ℕ → Result (List Column)

def emitRow (t : Back) (c : SignedCol) : (∀ e, e ∈ c → Result (List Column)) → Result Column :=
  List.rec (motive:=fun c : SignedCol => (∀ e, e ∈ c → Result (List Column)) → Result Column)
    (fun _ ws => some ([],ws))
    (fun e _ rest go ws => do
      let (ds,vs) ← go e (.head _) ws
      let (es,us) ← rest (fun a l => go a (.tail _ l)) vs
      pure ((old t e.1.toNat,.node ds)::es,us)) c

def weight (cs : List SignedCol) := mu (Tree.map Int.toNat (.node cs))

theorem weight_tail (c : SignedCol) (ds : List SignedCol) : weight ds < weight (c::ds) := by
  rw [weight,weight,Tree.map,Tree.map,Tree.mapCols];exact rest_lt _ _

theorem weight_inner {e : Int × Tree Int} {c : SignedCol} (l : e ∈ c) (ds : List SignedCol) :
    weight e.2.cols < weight (c::ds) := by
  have m : (e.1.toNat,e.2.map Int.toNat) ∈ Tree.mapCol Int.toNat c := by
    rw [treeMapCol_eq_map];exact List.mem_map_of_mem (f:=fun a => (Int.toNat a.1,Tree.map Int.toNat a.2)) l
  rw [weight,weight,Tree.map,Tree.map,Tree.mapCols]
  obtain ⟨q,⟨ns⟩⟩ := e;exact inner_lt m _

def writeStep : (cs : List SignedCol) → (∀ ds, weight ds < weight cs → Writer) → Writer
  | [],_,_,_,ws => some ([],ws)
  | c::cs,go,t,n,ws =>
    match marker c with
    | some q => match ws with
      | [] => none
      | w::rs => do
        let z := putLayer n (old t q) w
        let (ds,us) ← go cs (weight_tail _ _) t (n+z.length) rs
        pure (z ++ ds,us)
    | none => do
      let (a,vs) ← emitRow t c (fun e l => go e.2.cols (weight_inner l cs) (t ++ [n]) (n+1)) ws
      let (ds,us) ← go cs (weight_tail _ _) (t ++ [n]) (n+1) vs
      pure (a::ds,us)

def write (t : Back) (n : ℕ) (b : Body) : Result (List Column) := bounded weight writeStep b.cols t n

def writeRow (t : Back) (n : ℕ) (c : Row) : Result Column :=
  emitRow t (wireRow c) (fun e _ => write (t ++ [n]) (n+1) ⟨e.2.cols⟩)

theorem regular_row (c : Row) : marker (wireRow c) = none := by
  obtain ⟨c⟩ := c;cases c <;> rfl

theorem write_entry (t : Back) (n q : ℕ) (h : Body) (row : Row) (ws : List Layer) :
    writeRow t n (.entry q h row) ws = (do
      let (ds,vs) ← write (t ++ [n]) (n+1) h ws
      let (es,us) ← writeRow t n row vs
      pure ((old t q,.node ds)::es,us)) := rfl

theorem write_gap (t : Back) (n q : ℕ) (b : Body) (w : Layer) (ws : List Layer) :
    write t n (.gap q b) (w::ws) = (do
      let z := putLayer n (old t q) w
      let (cs,us) ← write t (n+z.length) b ws
      pure (z ++ cs,us)) := by
  unfold write;rw [bounded_eq];rfl

theorem write_keep (t : Back) (n : ℕ) (row : Row) (b : Body) (ws : List Layer) :
    write t n (.keep row b) ws = (do
      let (c,vs) ← writeRow t n row ws
      let (cs,us) ← write (t ++ [n]) (n+1) b vs
      pure (c::cs,us)) := by
  unfold write;rw [bounded_eq,Body.keep,writeStep,regular_row];rfl
def fullHead (d : Forest) : Forest := .node ([]::d.cols)
def dropBase (d : Forest) : Forest := .node d.cols.tail

def extractZones (m : Bool) (f : Forest) : Zones :=
  if m then
    let z := read true [none,some 0] 1 f.cols.tail
    (.keep .nil z.1,z.2)
  else read false [] 0 f.cols

def finish : Option (List Column × List Layer) → Option Forest
  | some (cs,[]) => some (.node cs)
  | _ => none

def install (m : Bool) (g : Zones) : Option Forest :=
  if m then match g.1.cols with
    | []::cs => (finish (write [1] 2 ⟨cs⟩ g.2)).map (fun f => .node (doubleRoot::f.cols))
    | _ => none
  else finish (write [] 0 g.1 g.2)

def plain (v : Forest) : Layer := ⟨[],v⟩
def zones (d : Forest) := extractZones false (fullHead d)
def values (d : Forest) : List Forest := (zones d).2.map Layer.val
def replace (d : Forest) (vs : List Forest) := (install false ((zones d).1,vs.map plain)).map dropBase
end R5ZZoneBTRun
