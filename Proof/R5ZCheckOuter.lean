import R5ZCheckChunks

/-!
在原始词表上分段，按实际首列号平移父号。输入可以任意，失败返回 `none`。
-/
set_option maxHeartbeats 1100000
namespace R5ZCheck.Outer
open R5ZCheck.Chunks
open R5Series.Figure (Data)
open R5Translator (EqualRank Translation)
open R5Global
open BTBMS (Tree Forest Column)
open BTBMS.Scan (shift treeMapCols_eq_map treeMapCol_eq_map treeMap_id treeMap_map)

section Split
variable {α : Type} [DecidableEq α] (z : α)

/-- `fst` 是首个界标以前的部分，`snd` 存放每个界标后的内容。 -/
def split (xs : List α) : List α × List (List α) :=
  xs.foldr (fun a r => if a = z then ([],r.1 :: r.2) else (a :: r.1,r.2)) ([],[])

def chunks (xs : List α) := (split z xs).2.map (z :: ·)

theorem split_cons (a : α) (xs : List α) : split z (a :: xs) =
    if a = z then ([],(split z xs).1 :: (split z xs).2)
      else (a :: (split z xs).1,(split z xs).2) := rfl

theorem split_prefix (u v : List α) (h : z ∉ u) :
    split z (u ++ v) = (u ++ (split z v).1,(split z v).2) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.cons_append,split_cons,if_neg (Ne.symm h.1),ih h.2];rfl

theorem divided {u v : List α} (h : z ∉ u) (e : v = [] ∨ ∃ ys, v = z :: ys) :
    chunks z ((z :: u) ++ v) = (z :: u) :: chunks z v := by
  have a : (split z v).1 = [] := by
    rcases e with rfl|⟨ys,rfl⟩
    · rfl
    rw [split_cons,if_pos rfl]
  rw [chunks,List.cons_append,split_cons,if_pos rfl,split_prefix _ _ _ h]
  simp only [a,List.append_nil,List.map_cons,chunks]
end Split

variable {ps : List Data} {p : Data}

theorem chunksY (h : ∀ p ∈ ps, Head p) : chunks 1 (assemble ps).1 = ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := pieces h
    obtain ⟨l,e⟩ := leading a
    have d := a.atom.2
    rw [e,List.tail_cons] at d
    have u : (assemble ps).1 = [] ∨ ∃ ys, (assemble ps).1 = 1 :: ys := by
      cases ps with
      | nil => exact .inl rfl
      | cons q ps =>
        obtain ⟨m,k⟩ := leading (pieces b).1
        change _ ∨ ∃ ys, q.1 ++ _ = _
        rw [k];exact .inr ⟨_,rfl⟩
    change chunks 1 (p.1 ++ (assemble ps).1) = p.1 :: _
    rw [e,divided _ d u,ih b]

/-- 将每个分块复位到从零起算的父号。后一块的每个父号减去以前的外列数。 -/
def lower (k : ℕ) := Tree.map (fun n : ℕ => n-k)

def reset (parts : List (List Column)) : List Forest :=
  parts.foldr (fun a r => .node a :: r.map (lower a.length)) []

def components (f : Forest) := reset (chunks [] f.cols)

def moved (k : ℕ) (a : List Column) := a.map (Tree.mapCol (BTBMS.shiftVal 0 k))

theorem moved_length (k : ℕ) (a : List Column) : (moved k a).length = a.length :=
  List.length_map _

theorem shifted (k : ℕ) (f : Forest) : (shift 0 k f).cols = moved k f.cols := by
  cases f;rw [shift,Tree.map,treeMapCols_eq_map];rfl

theorem moved_nil (k : ℕ) (a : List Column) : moved k a = [] ↔ a = [] := by simp [moved]

theorem reset_cons (a : List Column) (as : List (List Column)) :
    reset (a :: as) = .node a :: (reset as).map (lower a.length) := rfl

theorem lower_comm (d e : ℕ) : lower d ∘ lower e = lower e ∘ lower d := by
  funext t
  simp only [Function.comp_apply,lower,treeMap_map]
  congr 1; funext n; simp only [Function.comp_apply];omega

theorem reset_shift (k : ℕ) (parts : List (List Column)) :
    (reset (parts.map (moved k))).map (lower k) = reset parts := by
  induction parts with
  | nil => rfl
  | cons a parts ih =>
    have u : lower k (.node (moved k a)) = .node a := by
      have v : Tree.node (moved k a) = shift 0 k (.node a) := by
        unfold shift;rw [Tree.map,treeMapCols_eq_map];rfl
      rw [v,lower,shift,treeMap_map,
        show (fun n => n-k) ∘ BTBMS.shiftVal 0 k = id by funext n;simp [BTBMS.shiftVal],treeMap_id]
    rw [List.map_cons,reset_cons,reset_cons,List.map_cons,u,moved_length,List.map_map,
        lower_comm,← List.map_map,ih]

theorem moved_split (k : ℕ) (cs : List Column) :
    split [] (moved k cs) = (moved k (split [] cs).1,(split [] cs).2.map (moved k)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have iff : Tree.mapCol (BTBMS.shiftVal 0 k) c = [] ↔ c = [] := by
      rw [treeMapCol_eq_map,List.map_eq_nil_iff]
    change split [] (Tree.mapCol _ c :: moved k cs) = _
    rw [split_cons,if_congr iff rfl rfl,ih,split_cons]
    split <;> rfl

theorem moved_chunks (k : ℕ) (cs : List Column) :
    chunks [] (moved k cs) = (chunks [] cs).map (moved k) := by
  rw [chunks,moved_split,chunks,List.map_map,List.map_map]
  rfl

theorem clean (hp : Head p) : ∃ cs, p.2.cols = [] :: cs ∧ [] ∉ cs := by
  have a := hp.atom
  obtain ⟨y,b,rfl,r⟩ := hp
  have v := (atom_iff y).mp a
  rw [r.eq] at v
  obtain ⟨⟨_,e⟩,u⟩ := (Ordinary.clean_iff b).mpr v
  rw [R5PointAnchor.code,R4Validity.columns] at e u
  change ∃ cs, b.val.val.cols = [] :: cs ∧ [] ∉ cs
  cases k : b.val.val.cols with
  | nil => rw [k] at e;contradiction
  | cons c cs =>
    rw [k,List.map_cons] at e u
    rw [(R4Validity.col_nil _).mp (List.cons.inj e).1]
    exact ⟨_,rfl,fun m => u (List.mem_map.mpr ⟨[],m,rfl⟩)⟩

theorem chunksB (h : ∀ p ∈ ps, Head p) : components (assemble ps).2 = ps.map Prod.snd := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := pieces h
    obtain ⟨cs,e,u⟩ := clean a
    have v : moved p.2.cols.length (assemble ps).2.cols = [] ∨
        ∃ zs, moved p.2.cols.length (assemble ps).2.cols = [] :: zs := by
      rcases ordinary_start b with q|⟨ds,q⟩
      · rw [q]; exact .inl rfl
      rw [q];exact .inr ⟨_,rfl⟩
    have t : Tree.node p.2.cols = p.2 := by cases p.2;rfl
    change reset (chunks [] (plus p.2 (assemble ps).2).cols) = p.2 :: _
    rw [plus,Tree.cols,shifted]
    have t' := divided _ u v
    rw [← e] at t'
    rw [t',reset_cons,t,moved_chunks,reset_shift]
    exact congrArg (p.2 :: ·) (ih b)

/-- 通用分块读入。每块由单侧输入单独计算，未命中立即拒绝。 -/
def collect {α : Type} (read : α → Option Data) (xs : List α) : Option (List Data) :=
  xs.foldr (fun a r => do
    let h ← read a
    let t ← r
    some (h :: t)) (some [])

theorem collect_iff {α : Type} {read : α → Option Data} (raw : Data → α) (ok : Data → Prop)
    (g : ∀ a p, read a = some p ↔ a = raw p ∧ ok p) (xs : List α) :
    collect read xs = some ps ↔ xs = ps.map raw ∧ ∀ p ∈ ps, ok p := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp [collect]
  | cons x xs ih =>
    change (read x >>= fun h => collect read xs >>= fun t => some (h :: t)) = some ps ↔ _
    constructor
    · intro h
      obtain ⟨p,w,u⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r,t,e⟩ := Option.bind_eq_some_iff.mp u
      obtain rfl := (Option.some.inj e).symm
      obtain ⟨rfl,q⟩ := (g x p).mp w
      obtain ⟨rfl,b⟩ := ih.mp t
      exact ⟨rfl,by simpa using And.intro q b⟩
    cases ps with
    | nil => simp
    | cons p ps =>
      simp only [List.map_cons,List.cons.injEq,List.forall_mem_cons]
      rintro ⟨⟨e,u⟩,v,w⟩
      rw [(g _ _).mpr ⟨e,v⟩,(ih (ps:=ps)).mpr ⟨u,w⟩]
      rfl

variable (f : Support)

def readY (w : List ℕ) : Option Data := (f.toOrdinary w).map (fun x => (w,x))
def readB (x : Forest) : Option Data := (f.toWeak x).map (fun w => (w,x))

theorem readY_iff (w : List ℕ) (p : Data) : readY f w = some p ↔ w = p.1 ∧ f.Pair p := by
  rcases p with ⟨t,x⟩
  simp [readY, Option.map_eq_some_iff,Support.Pair]
  exact ⟨fun ⟨e,h⟩ => ⟨h,h ▸ e⟩,fun ⟨h,e⟩ => ⟨h.symm ▸ e,h⟩⟩

theorem readB_iff (x : Forest) (p : Data) : readB f x = some p ↔ x = p.2 ∧ f.Pair p := by
  rcases p with ⟨t,y⟩
  simp [readB, Option.map_eq_some_iff,Support.Pair,f.inverse]
  exact ⟨fun ⟨e,h⟩ => ⟨h,h ▸ e⟩,fun ⟨h,e⟩ => ⟨h.symm ▸ e,h⟩⟩

def toB (w : List ℕ) : Option Forest := do
  let ps ← collect (readY f) (chunks 1 w)
  if (assemble ps).1 = w ∧ Descending ps then some (assemble ps).2 else none

def toY (x : Forest) : Option (List ℕ) := do
  let ps ← collect (readB f) (components x)
  if (assemble ps).2 = x ∧ Descending ps then some (assemble ps).1 else none

def Domain (w : List ℕ) (x : Forest) : Prop :=
  ∃ ps, (∀ p ∈ ps, f.Pair p) ∧ Descending ps ∧ assemble ps = (w,x)

theorem principal (h : ∀ p ∈ ps, f.Pair p) : ∀ p ∈ ps, Head p :=
  fun p e => f.room (h p e)

theorem forward (w : List ℕ) (x : Forest) : toB f w = some x ↔ Domain f w x := by
  constructor
  · intro e
    obtain ⟨ps,v,t⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,k⟩ := (collect_iff Prod.fst f.Pair (readY_iff f) _).mp v
    split at t
    · next h => exact ⟨ps,k,h.2,Prod.ext h.1 (Option.some.inj t)⟩
    contradiction
  rintro ⟨ps,h,d,r⟩
  have u : (assemble ps).1 = w := congrArg Prod.fst r
  have v : collect (readY f) (chunks 1 w) = some ps :=
    (collect_iff Prod.fst f.Pair (readY_iff f) _).mpr ⟨u ▸ chunksY (principal f h), h⟩
  simp [toB,v,r,d]

theorem backward (w : List ℕ) (x : Forest) : toY f x = some w ↔ Domain f w x := by
  constructor
  · intro e
    obtain ⟨ps,v,t⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,k⟩ := (collect_iff Prod.snd f.Pair (readB_iff f) _).mp v
    split at t
    · next h => exact ⟨ps,k,h.2,Prod.ext (Option.some.inj t) h.1⟩
    contradiction
  rintro ⟨ps,h,d,r⟩
  have u : (assemble ps).2 = x := congrArg Prod.snd r
  have v : collect (readB f) (components x) = some ps :=
    (collect_iff Prod.snd f.Pair (readB_iff f) _).mpr ⟨u ▸ chunksB (principal f h), h⟩
  simp [toY,v,r,d]

def translation : Translation where
  toOrdinary := toB f
  toWeak := toY f
  inverse w x := (forward f w x).trans (backward f w x).symm
  sound := by
    intro w x e
    obtain ⟨ps,h,d,r⟩ := (forward f w x).mp e
    have t := (exact_domain (principal f h)).1 d
    rw [r] at t;exact t

theorem pair (h : ∀ p ∈ ps, f.Pair p) :
    (toB f (assemble ps).1 = some (assemble ps).2 ↔ ValidY (assemble ps).1) ∧
    (toY f (assemble ps).2 = some (assemble ps).1 ↔ ValidB (assemble ps).2) := by
  have a := principal f h
  have u : Domain f (assemble ps).1 (assemble ps).2 ↔ Descending ps := by
    refine ⟨fun e => (rank_iff a).mp ((translation f).sound ((forward _ _ _).mpr e)),
      fun d => ⟨ps,h,d,rfl⟩⟩
  rw [forward,backward,b_iff a,y_iff a,u]
  simp

end R5ZCheck.Outer
