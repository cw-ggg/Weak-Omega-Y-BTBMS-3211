import R5LowSeed
/-! (1.2) 第一族及 §3.1 的任意多根非增和。每根还可接任意多个末 2。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Scale
open R5Translator (EqualRank Translation)
open R5Series.Figure (Data)
open R5Global (Head cap join)
open R5TriProbe (L)
open BTBMS (Forest)

abbrev Index := ℕ × ℕ

def block (i : Index) : Data :=
  ([1,i.1+3] ++ List.replicate i.2 2,
    .node ((L i.1).cols ++ List.replicate i.2 [(0,.empty)]))

theorem seed (d : ℕ) : EqualRank [1,d+3] (L d) := by
  cases d with
  | zero => exact R5Low.pair
  | succ k =>
    exact ⟨OmegaY.PTO.root (k+2), R5TriProbe.node (k+1),rfl,rfl,(R5Series.base_eq k).symm⟩

theorem cap_block (d n : ℕ) : block (d,n+1) = cap (block (d,n)) := by
  simp only [block,cap,R5Global.endAt,List.replicate_succ',BTBMS.Tree.cols,List.append_assoc]

theorem head (i : Index) : Head (block i) := by
  obtain ⟨d,n⟩ := i
  induction n with
  | zero => exact R5Global.head_iff.mpr ⟨seed d, by simp [block,R5Global.Atom]⟩
  | succ n ih => rw [cap_block];exact ih.cap

def render (l : List Index) : Data := l.foldr (fun i a => join (block i) a) ([],.empty)

def admissible (l : List Index) : Bool :=
  (l.foldr (fun i (q : List ℕ × Bool) =>
    ((block i).1 ++ q.1, decide (q.1 < (block i).1 ++ [2]) && q.2)) ([],true)).2

theorem admissible_cons (i : Index) (l : List Index) :
    admissible (i :: l) = true ↔ (render l).1 < (block i).1 ++ [2] ∧ admissible l = true := by
  let f := fun i (q : List ℕ × Bool) =>
    ((block i).1 ++ q.1, decide (q.1 < (block i).1 ++ [2]) && q.2)
  have p : (l.foldr f ([],true)).1 = (render l).1 := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg ((block a).1 ++ ·) ih
  change (decide ((l.foldr f ([],true)).1 < _) && admissible l) = true ↔ _
  rw [p,Bool.and_eq_true,decide_eq_true_eq]

theorem rank (l : List Index) (a : admissible l = true) : EqualRank (render l).1 (render l).2 := by
  induction l with
  | nil => exact R5Global.nil.sound (s:=[]) (t:=.empty) rfl
  | cons i l ih =>
    obtain ⟨p,b⟩ := (admissible_cons i l).mp a
    exact (head i).join (q:=render l) (ih b) p

def token : BTBMS.Column → ℕ
  | [] => 1
  | (_,t) :: _ => t.cols.length + 2

def word (t : Forest) : List ℕ := t.cols.map token

open BTBMS.Tree BTBMS.Scan in
theorem word_shift (d : ℕ) (t : Forest) : word (shift 0 d t) = word t := by
  cases t with
  | node cs =>
    rw [word,shift,map,cols,treeMapCols_eq_map,List.map_map,word,cols]
    apply List.map_congr_left
    rintro (_ | ⟨⟨p,⟨c⟩⟩,l⟩) _
    · rfl
    simp [treeMapCol_eq_map,token,map,cols,treeMapCols_eq_map]

theorem word_join (p q : Data) : word (join p q).2 = word p.2 ++ word q.2 := by
  unfold join R5Global.plus
  change word (.node _) = _
  rw [word,BTBMS.Tree.cols,List.map_append]
  exact congrArg (word p.2 ++ ·) (word_shift _ _)

theorem word_block (i : Index) : word (block i).2 = (block i).1 := by
  simp [block,word,L,BTBMS.Tree.cols,List.map_replicate,token,R5TriProbe.pairs,BTBMS.Tree.empty]

theorem word_render (l : List Index) : word (render l).2 = (render l).1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change word (join (block i) (render l)).2 = _
    rw [word_join,word_block,ih];rfl

def parseStep (x : ℕ) (q : ℕ × List Index) : ℕ × List Index :=
  if x = 2 then (q.1+1,q.2) else if x ≥ 3 then (0,(x-3,q.1) :: q.2) else q

def parse (s : List ℕ) := (s.foldr parseStep (0,[])).2

theorem fold_twos (m : ℕ) (l : List Index) :
    (List.replicate m 2).foldr parseStep (0,l) = (m,l) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.foldr_cons,ih];rfl

theorem parse_render (l : List Index) : (render l).1.foldr parseStep (0,[]) = (0,l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change ((block i).1 ++ (render l).1).foldr parseStep (0,[]) = _
    rw [List.foldr_append,ih]
    change (([1,i.1+3] ++ List.replicate i.2 2).foldr parseStep (0,l)) = _
    rw [List.foldr_append,fold_twos,List.foldr_cons,List.foldr_cons,List.foldr_nil]
    simp [parseStep,show i.1 + 3 ≠ 2 by omega]

def toOrdinary (s : List ℕ) : Option Forest :=
  let l := parse s
  if admissible l = true ∧ (render l).1 = s then some (render l).2 else none

def toWeak (x : Forest) : Option (List ℕ) :=
  let s := word x
  let l := parse s
  if admissible l = true ∧ (render l).2 = x then some s else none

theorem pair (l : List Index) (a : admissible l = true) :
    toOrdinary (render l).1 = some (render l).2 ∧ toWeak (render l).2 = some (render l).1 ∧
      EqualRank (render l).1 (render l).2 := by
  exact ⟨by simp [toOrdinary,parse,parse_render,a],
    by simp [toWeak,word_render,parse,parse_render,a],rank l a⟩

theorem graph (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔
    ∃ l, admissible l = true ∧ s = (render l).1 ∧ x = (render l).2 := by
  constructor
  · unfold toOrdinary
    dsimp only
    split
    · next h => exact fun e => ⟨_,h.1,h.2.symm,(Option.some.inj e).symm⟩
    simp
  rintro ⟨l,a,rfl,rfl⟩
  exact (pair l a).1

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  constructor
  · rintro ⟨l,a,rfl,rfl⟩;exact (pair l a).2.1
  unfold toWeak
  dsimp only
  split
  · next h =>
    intro w
    exact ⟨_,h.1,(Option.some.inj w).symm.trans (by rw [← word_render,h.2]),h.2.symm⟩
  simp

def run : Translation where
  toOrdinary := toOrdinary
  toWeak := toWeak
  inverse := inverse
  sound := by
    intro s x w
    obtain ⟨l,a,rfl,rfl⟩ := (graph s x).mp w
    exact rank l a

theorem single (i : Index) : toOrdinary (block i).1 = some (block i).2 ∧
    toWeak (block i).2 = some (block i).1 ∧ EqualRank (block i).1 (block i).2 := by
  have a : admissible [i] = true := by
    rw [admissible_cons]
    refine ⟨?_,rfl⟩
    exact List.Lex.nil
  have e : render [i] = block i := by
    apply Prod.ext
    · exact List.append_nil _
    change R5Global.plus (block i).2 .empty = _
    rw [R5Global.plus]
    change BTBMS.Tree.node ((block i).2.cols ++ []) = _
    rw [List.append_nil];rfl
  rw [← e]; exact pair _ a

theorem formula (d : ℕ) : toOrdinary [1,d+3] = some (L d) ∧ toWeak (L d) = some [1,d+3] ∧
    EqualRank [1,d+3] (L d) := single (d,0)

theorem extends_first : (run.merge R5Translator.unified).toOrdinary [1,3] = some (L 0) ∧
    R5Translator.unified.toOrdinary [1,3] = none :=
  ⟨(Translation.merge_iff _ _ _ _).mpr (.inl (formula 0).1), R5Low.missing.1⟩

end R5Z.Scale
