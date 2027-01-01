import R5ZTreeYZones
import R5ZTreeYInverse
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZTreeY
open R5Z.Letter hiding Stop
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone
variable {d e h k u v w x y : Word} {ds es : Blocks} {s t : Tree} {n m : ℕ} {g : Zones}

/-- 逐格合取一整片的孩子和末值，保留重数。 -/
def packets (g : Zones) : List Packet := g.filterMap fun c => match c with
  | .keep _ => none
  | .hole _ ds v => some (ds,v)

def trees (h : Word) := (packets (atHead true h)).map (fun p => forest p.1 p.2)

def update (g : Zones) : List Packet → Zones :=
  g.foldr (fun c next ps => match c with
    | .keep x => .keep x :: next ps
    | .hole m _ _ =>
      let p := ps.headD ([],[])
      .hole m p.1 p.2 :: next ps.tail) (fun _ => [])

def installTrees (n : ℕ) (g : Zones) (ts : List Tree) := install (update g (ts.map (writeAt n))) true

theorem projections (g : Zones) : (packets g).map Prod.fst = kids g ∧
    (packets g).map Prod.snd = values g := by
  induction g with
  | nil => exact ⟨rfl,rfl⟩
  | cons c g ih =>
    cases c with
    | keep => exact ih
    | hole => exact ⟨congrArg (List.cons _) ih.1,congrArg (List.cons _) ih.2⟩

theorem update_same (g : Zones) : update g (packets g) = g := by
  induction g with
  | nil => rfl
  | cons c g ih => cases c <;> exact congrArg (List.cons _) ih

theorem member : (ds,v) ∈ packets g ↔ ∃ m, Cell.hole m ds v ∈ g := by
  constructor
  · intro a;obtain ⟨c,h,y⟩ := List.mem_filterMap.mp a
    cases c with
    | keep => contradiction
    | hole => cases y;exact ⟨_,h⟩
  rintro ⟨m,y⟩;exact List.mem_filterMap.mpr ⟨_,y,rfl⟩

theorem size (i : Internal w) (m : Cell.hole n ds v ∈ atHead true w) : ds.flatten.length < w.length := by
  obtain ⟨g,e,_,y⟩ := actual i true
  rw [e] at m
  obtain ⟨r,l,q⟩ := List.append_of_mem (show Cell.hole n ds v ∈ g by simpa [front] using m)
  rw [y,q,List.length_cons,render,List.flatMap_append,List.flatMap_cons]
  simp only [emit,kidsOut,List.length_append,List.length_map];omega

theorem real_packet (i : Internal w) (a : (ds,v) ∈ packets (atHead true w)) :
    Graph ds v (forest ds v) ∧ Named.Ordered (forest ds v) ∧
    Named.height (forest ds v) ≤ w.length ∧
    (∀ y ∈ Named.heads (forest ds v), RealHead y ∧ y ≤ treeHead w) ∧
    Sorted ds ∧ ∀ e ∈ ds, R5ZYFirst.Native e ∧ e < w := by
  obtain ⟨m,h⟩ := member.mp a
  obtain ⟨p,r,k⟩ := holes i _ _ _ h
  have u : LettersOK ds := fun e y => (k e y).1
  have g := graph u p
  obtain ⟨b,c⟩ := g.ordered u r
  exact ⟨g,b,g.data.2.2.2.2.trans (size i h),fun e y => ⟨g.data.2.2.2.1 e y,
    c _ (fun _ z => (k _ z).2.2) e y⟩,r,fun _ y => ⟨R5ZYFirst.native_iff.mpr (k _ y).1,(k _ y).2.1⟩⟩

theorem input (i : Internal w) : Named.Admissible Y w.length (trees w) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t m;obtain ⟨⟨ds,v⟩,a,rfl⟩ := List.mem_map.mp m;exact (real_packet i a).2.2.1
  · intro y h
    obtain ⟨t,m,b⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨ds,v⟩,a,rfl⟩ := List.mem_map.mp m
    exact (real_packet i a).1.data.2.2.1 _ b
  intro t m;obtain ⟨⟨ds,v⟩,a,rfl⟩ := List.mem_map.mp m;exact (real_packet i a).2.1

theorem reassemble (i : Internal w) :
    (trees w).map (writeAt w.length) = packets (atHead true w) ∧
    installTrees w.length (atHead true w) (trees w) = w := by
  have h : (trees w).map (writeAt w.length) = packets (atHead true w) := by
    rw [trees,List.map_map]
    exact (List.map_congr_left (g:=id) (by
      rintro ⟨ds,v⟩ a;have j := real_packet i a
      exact j.1.write j.2.2.1)).trans (List.map_id _)
  exact ⟨h,by rw [installTrees,h,update_same];exact install_promoted i⟩

theorem promotion (i : Internal w) :
    let g := atHead true w
    let ts := trees w
    let b := Named.books Codec.words w.length ts
    ∃ xs, Named.promote Codec.words w.length ts = some xs ∧
      Named.demote Codec.words b xs = some ts ∧ Codec.Native Y xs ∧
      (∀ x ∈ xs, Y.score x < Small.limit) ∧
      Codec.words.resolveWidth xs = some (b.old.length + b.high.length) ∧
      Codec.words.directory xs = (List.range (b.old.length + b.high.length)).map Codec.words.tag ∧
      (Named.demote Codec.words b xs).map (installTrees w.length g) = some w := by
  obtain ⟨xs,p,k,h,m,r,j⟩ := Named.roundtrip Codec.word_ready Named.words_order (input i)
  exact ⟨xs,p,k,h,m,r,j,by rw [k,Option.map_some,(reassemble i).2]⟩

theorem entry {a : OmegaY.Expansion.Dynamics.Expr} (e : Epsilon a) (g : Entry a ds) (m : w ∈ ds) :
    Named.Admissible Y (w.length+1) [tree w] ∧ pack (w.length+1) (tree w) = w ∧
    Named.Admissible Y (treeHead w).length (trees (treeHead w)) ∧
    installTrees (treeHead w).length (atHead true (treeHead w)) (trees (treeHead w)) = treeHead w := by
  have i := member_internal (entry_spec e g).2.2.2 m
  have p := (tree_head i).1
  exact ⟨(tree_data i).1,(tree_data i).2.1,input p,(reassemble p).2⟩

/-- 每个高名所指的头严格小于整枚输入，含同头的嵌套孩子。 -/
theorem Graph.head_lt (g : Graph ds v t) (o : Named.Ordered t) (a : ∀ d ∈ ds, d < w) :
    ∀ h ∈ Named.heads t, h < w := by
  induction g with
  | tail => simp [Named.heads]
  | @node h es u _ _ _ _ _ _ _ _ ih =>
    cases o with
    | node _ o k _ =>
      have l : h ≤ h ++ raw es u := le_of_not_gt (List.prefix_append h (raw es u)).le
      have z := l.trans_lt (a _ List.mem_cons_self)
      exact List.forall_mem_cons.mpr ⟨z,List.forall_mem_append.mpr
        ⟨fun y m => (k y m).trans_lt z,ih o (fun _ m => a _ (.tail _ m))⟩⟩

theorem directory (i : Internal w) :
    let b := Named.books Codec.words w.length (trees w)
    Named.Covers Y Codec.words (trees w) b ∧ ∀ h ∈ b.high, RealHead h ∧ h < w := by
  have c := Named.covers Codec.word_ready (input i).toInput
  refine ⟨c,?_⟩
  intro h m
  obtain ⟨t,r,y⟩ := List.mem_flatMap.mp ((c.high _).mp m)
  obtain ⟨⟨ds,v⟩,a,rfl⟩ := List.mem_map.mp r
  obtain ⟨g,o,_,k,_,p⟩ := real_packet i a
  exact ⟨(k _ y).1,g.head_lt o (fun _ j => (p _ j).2) _ y⟩

theorem checked (a : YRestore.read? ds = some u) (m : w ∈ ds) :
    R5ZYFirst.Native w ∧ Form (tree w) ∧ Named.Ordered (tree w) ∧ pack (w.length+1) (tree w) = w ∧
    Named.Admissible Y (treeHead w).length (trees (treeHead w)) := by
  obtain ⟨_,_,e,g⟩ := YRestore.read_iff.mp a
  have i := member_internal (entry_spec e g).2.2.2 m
  obtain ⟨k,p,b,_⟩ := entry e g m
  exact ⟨R5ZYFirst.native_iff.mpr i,form_iff.mpr ⟨_,_,single i⟩,k.ordered _ List.mem_cons_self,p,b⟩
end R5ZTreeY
