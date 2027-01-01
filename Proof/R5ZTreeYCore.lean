import R5ZYFirst
import R5ZZoneYRun
import R5ZCantorPromote
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZTreeY
open R5Z.Letter hiding Stop
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone
abbrev Tree := Named Word Word
abbrev Packet := Blocks × Word
variable {d h u v w x y : Word} {ds es : Blocks} {s t : Tree} {n : ℕ}

/-- 一整片在 4 根下的实际字串。 -/
def raw (ds : Blocks) (v : Word) : Word := kidsOut 4 ds ++ lowOut 4 v

def readRaw (u : Word) : Packet :=
  (kidsIn 4 (u.takeWhile (· > 5)), lowIn 4 (u.dropWhile (· > 5)))

def parts (d : Word) := readRaw (d.tail.dropWhile (· > 6))

theorem raw_eq (ds : Blocks) (v : Word) : raw ds v = ds.flatten.map (· + 2) ++ lowOut 4 v := by
  unfold raw kidsOut
  rw [List.map_congr_left (g:= (· + 2)) (by intro i _;omega)]

theorem raw_cons (d : Word) (ds : Blocks) (v : Word) :
    raw (d :: ds) v = d.map (· + 2) ++ raw ds v := by
  rw [raw_eq,raw_eq,List.flatten_cons,List.map_append,List.append_assoc]

theorem raw_ok (p : Pieces ds) (a : Point v) :
    Above 4 (raw ds v) ∧ Stop 6 (raw ds v) ∧ readRaw (raw ds v) = (ds,v) := by
  obtain ⟨b,c,k⟩ := kids_out p 4
  obtain ⟨f,g,z⟩ := low_out a 4
  have l : Stop 5 (lowOut 4 v) := by rcases z with e|⟨_,e⟩ <;> simp [Stop,e]
  obtain ⟨r,q⟩ := cut b l
  refine ⟨above_append.mpr ⟨fun _ m => (by decide : 4 < 5).trans (b _ m),f⟩,?_,?_⟩
  · rcases k with rfl|⟨_,e⟩
    · exact fun i m => (l i m).trans (by decide)
    simp [raw,e,Stop]
  rw [readRaw,raw,r,q,c,g]

theorem joined (hh : HeadShape h) (p : Pieces ds) (a : Point v) :
    Double (h ++ raw ds v) ∧ treeHead (h ++ raw ds v) = h ∧ parts (h ++ raw ds v) = (ds,v) := by
  obtain ⟨l,rfl,b⟩ := hh
  obtain ⟨f,g,z⟩ := raw_ok p a
  obtain ⟨k,r⟩ := cut b g
  exact ⟨⟨_,rfl,above_append.mpr ⟨fun _ m => (by decide : 4 < 6).trans (b _ m),f⟩⟩,
    congrArg (List.cons 4) k,(congrArg readRaw r).trans z⟩

/-- 直接在首个 5 和首个 6 处切开，不以许可子块为前提。 -/
theorem decompose (i : Internal d) : RealHead (treeHead d) ∧ Pieces (parts d).1 ∧
    Point (parts d).2 ∧ d = treeHead d ++ raw (parts d).1 (parts d).2 := by
  refine ⟨tree_head i,?_⟩
  obtain ⟨l,rfl,b⟩ := i.1
  let x := l.takeWhile (· > 6)
  let y := l.dropWhile (· > 6)
  have e : x ++ y = l := List.takeWhile_append_dropWhile
  have z : Above 4 y := by rw [← e] at b;exact (above_append.mp b).2
  have s : Stop 6 y := stop_drop _ _
  let f := y.takeWhile (· > 5)
  let g := y.dropWhile (· > 5)
  have q : f ++ g = y := List.takeWhile_append_dropWhile
  have a : Above 5 f := above_take _ _
  have j : Above 4 g := by rw [← q] at z;exact (above_append.mp z).2
  obtain ⟨p,r⟩ := kids_in (m:=4) a (by
    cases k : f with
    | nil => exact .inl rfl
    | cons u t =>
      have := a u (by rw [k];simp)
      have := s u (by rw [← q,k];rfl)
      exact .inr ⟨t,by rw [show u = 4+2 by omega]⟩)
  obtain ⟨c,t,_⟩ := low_in i j (by
    cases k : g with
    | nil => exact .inl rfl
    | cons u t =>
      have := j u (by rw [k];simp)
      have := (show Stop 5 g from stop_drop _ _) u (by rw [k];rfl)
      obtain rfl : u = 4+1 := by omega
      refine .inr ⟨_,rfl,[],x ++ f,[],?_,?_,fun _ h => j _ (by rw [k];exact .tail _ h)⟩
      · rw [← e,← q,k];simp
      exact above_append.mpr ⟨fun _ m => (by decide : 4 < 6).trans (above_take 6 l _ m),
        fun _ m => (by decide : 4 < 5).trans (a _ m)⟩)
  refine ⟨p,c,?_⟩
  change 4 :: l = 4 :: (x ++ (kidsOut 4 (kidsIn 4 f) ++ lowOut 4 (lowIn 4 g)))
  rw [r,t,q,e]

def readStep (prev : Blocks → Word → Tree) : Blocks → Word → Tree
  | [], v => .tail v
  | d :: ds, v => .node (treeHead d) (prev (parts d).1 (parts d).2) (prev ds v)

def readAt : ℕ → Blocks → Word → Tree :=
  Nat.rec (motive:=fun _ => Blocks → Word → Tree) (fun _ _ => .tail []) (fun _ => readStep)

def forest (ds : Blocks) (v : Word) := readAt (ds.flatten.length+1) ds v
def tree (d : Word) := forest [d] []

def writeStep (prev : Tree → Packet) : Tree → Packet
  | .tail v => ([],v)
  | .node h s t =>
    let u := prev s
    let r := prev t
    ((h ++ raw u.1 u.2) :: r.1, r.2)

def writeAt : ℕ → Tree → Packet :=
  Nat.rec (motive:=fun _ => Tree → Packet) (fun _ => ([],[])) (fun _ => writeStep)

def pack (n : ℕ) (t : Tree) := (writeAt n t).1.headD []

/-- 无排序要求的可逆图。每个子片都保留自己的实际末值。 -/
inductive Graph : Blocks → Word → Tree → Prop where
  | tail {v : Word} (a : Point v) : Graph [] v (.tail v)
  | node {h : Word} {es : Blocks} {u : Word} {s : Tree} {ds : Blocks} {v : Word} {t : Tree}
      (hh : RealHead h) (kids : Graph es u s) (rest : Graph ds v t) :
      Graph ((h ++ raw es u) :: ds) v (.node h s t)

theorem Graph.data (g : Graph ds v t) : Pieces ds ∧ Point v ∧ Codec.Native Y (Named.values t) ∧
    (∀ h ∈ Named.heads t, RealHead h) ∧ Named.height t ≤ ds.flatten.length+1 := by
  induction g with
  | tail a => exact ⟨by simp [Pieces],a,List.forall_mem_singleton.mpr a,by simp [Named.heads],le_rfl⟩
  | @node h es u s ds v t hh _ _ l r =>
    refine ⟨List.forall_mem_cons.mpr ⟨(joined hh.2 l.1 l.2.1).1,r.1⟩,r.2.1,
      List.forall_mem_append.mpr ⟨l.2.2.1,r.2.2.1⟩,
      List.forall_mem_cons.mpr ⟨hh,List.forall_mem_append.mpr ⟨l.2.2.2.1,r.2.2.2.1⟩⟩,?_⟩
    change max (Named.height s) (Named.height t) + 1 ≤ _
    obtain ⟨_,rfl,_⟩ := hh.2
    have := l.2.2.2.2
    have := r.2.2.2.2
    rw [List.flatten_cons,raw_eq];simp only [List.length_append,List.length_map,List.length_cons];omega

theorem Graph.read (g : Graph ds v t) (b : Named.height t ≤ n) : readAt n ds v = t := by
  induction g generalizing n with
  | tail => change 1 ≤ n at b;cases n with | zero => omega | succ => rfl
  | @node h es u s ds v t hh a _ l r =>
    change max (Named.height s) (Named.height t) + 1 ≤ n at b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨_,i,j⟩ := joined hh.2 a.data.1 a.data.2.1
    change readStep (readAt n) ((h ++ raw es u) :: ds) v = _
    rw [readStep,i,j];exact congrArg₂ (Named.node _) (l (by omega)) (r (by omega))

theorem Graph.write (g : Graph ds v t) (b : Named.height t ≤ n) : writeAt n t = (ds,v) := by
  induction g generalizing n with
  | tail => change 1 ≤ n at b;cases n with | zero => omega | succ => rfl
  | @node h es u s ds v t _ _ _ l r =>
    change max (Named.height s) (Named.height t) + 1 ≤ n at b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change writeStep (writeAt n) (.node h s t) = _
    rw [writeStep,l (n:=n) (by omega),r (n:=n) (by omega)]

theorem Graph.exec (g : Graph ds v t) : forest ds v = t := g.read g.data.2.2.2.2

theorem Graph.both (g : Graph ds v t) (b : Named.height t ≤ n) {ys : Blocks} {y : Word} :
    writeAt n t = (ys,y) ↔ Graph ys y t := by
  refine ⟨fun e => ?_,fun z => z.write b⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((g.write b).symm.trans e)
  exact g

theorem zero : Point [] := by
  obtain ⟨a,e,_⟩ := Direct.write (logWord [1]) (by
    obtain ⟨s,k,q,e,_⟩ := Weak.write_zero
    rw [e];exact (Weak.read_log CrownThin.primitive_ok k q).1)
  exact ⟨a,e.symm.trans pack_one⟩

end R5ZTreeY
