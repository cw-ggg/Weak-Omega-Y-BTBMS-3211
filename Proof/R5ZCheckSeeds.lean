import R5ZCheckOuter
import R5ZCheckGaps

/-!
实际输入族。首段由低根或有 `d` 枚双宿主且随后一枚宿主裸的高种子组成，
每段末尾可跟任意多个低裸列。允许任意多段，等级可重复。
-/
set_option maxHeartbeats 1100000
namespace R5ZCheck.Seeds
open R5ZCheck.Chunks
open R5Series.Figure (Data)
open R5Translator (EqualRank Translation)
open R5Global
open BTBMS (Forest Column)

abbrev Key := ℕ × ℕ

def word (q : Key) : List ℕ :=
  (if q.1 = 0 then [1] else [1,q.1+3]) ++ List.replicate q.2 2

def forest (q : Key) : Forest := .node
  ((if q.1 = 0 then [[]] else (R5TriProbe.L q.1).cols) ++ List.replicate q.2 [(0,.empty)])

def block (q : Key) : Data := (word q,forest q)

theorem principal (q : Key) : Head (block q) := by
  obtain ⟨d,n⟩ := q
  induction n with
  | zero =>
    cases d with
    | zero => exact head_iff.mpr ⟨successor R5Global.empty,by exact ⟨by decide,by decide⟩⟩
    | succ k =>
      change Head ([1,k+1+3],.node ((R5TriProbe.L (k+1)).cols ++ []))
      rw [List.append_nil]
      exact stamp_head k
  | succ n ih =>
    have u : block (d,n+1) = cap (block (d,n)) := by
      simp only [block,word,forest,List.replicate_add,List.replicate_one,cap,endAt,
        BTBMS.Tree.cols,List.append_assoc]
    rw [u];exact ih.cap

/-- 高次来自第二数字，低根和低裸尾没有折叠的双宿主。 -/
def fromSize (d n : ℕ) : Key := (d,n - if d = 0 then 1 else 2)

def readY (s : List ℕ) : Key := fromSize (s[1]?.getD 0 - 3) s.length

def count (cs : List Column) : ℕ :=
  match cs with
  | _ :: ((_,h) :: _) :: _ => h.cols.length - 1
  | _ => 0

def readB (x : Forest) : Key := fromSize (count x.cols) x.cols.length

theorem readY_word (q : Key) : readY (word q) = q := by
  obtain ⟨d,n⟩ := q
  cases d with
  | zero =>
    cases n <;> simp [word,readY,fromSize,List.replicate_succ]
  | succ k => simp [word,readY,fromSize]

theorem readB_forest (q : Key) : readB (forest q) = q := by
  obtain ⟨d,n⟩ := q
  cases d with
  | zero =>
    cases n <;> simp [forest,readB,count,fromSize,BTBMS.Tree.empty,BTBMS.Tree.cols,List.replicate_succ]
  | succ k => simp [forest,readB,count,fromSize,R5TriProbe.L,R5TriProbe.pairs,BTBMS.Tree.cols]

/-- 反读后在输入侧回写，拒绝与模板不符的项。 -/
def toB (s : List ℕ) := if word (readY s) = s then some (forest (readY s)) else none

def toY (x : Forest) := if forest (readB x) = x then some (word (readB x)) else none

theorem forward (s : List ℕ) (x : Forest) :
    toB s = some x ↔ ∃ q, (s,x) = block q := by
  constructor
  · unfold toB;split
    · next h => exact fun e => ⟨_,Prod.ext h.symm (Option.some.inj e).symm⟩
    simp
  rintro ⟨q,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  simp [toB,readY_word]

theorem backward (s : List ℕ) (x : Forest) :
    toY x = some s ↔ ∃ q, (s,x) = block q := by
  constructor
  · unfold toY;split
    · next h => exact fun e => ⟨_,Prod.ext (Option.some.inj e).symm h.symm⟩
    simp
  rintro ⟨q,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  simp [toY,readB_forest]

def support : Support where
  toOrdinary := toB
  toWeak := toY
  inverse s x := (forward s x).trans (backward s x).symm
  room := by
    intro s x e
    obtain ⟨q,a⟩ := (forward _ _).mp e
    rw [a]; exact principal q
  sound := by
    intro s x e
    obtain ⟨q,a⟩ := (forward _ _).mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact (principal q).rank

def convert : Translation := Outer.translation support

def table (qs : List Key) := assemble (qs.map block)

theorem available (qs : List Key) : ∀ p ∈ qs.map block, support.Pair p := by
  intro p h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact (forward _ _).mpr ⟨q,rfl⟩

theorem checked (qs : List Key) :
    (convert.toOrdinary (table qs).1 = some (table qs).2 ↔ ValidY (table qs).1) ∧
    (convert.toWeak (table qs).2 = some (table qs).1 ↔ ValidB (table qs).2) :=
  Outer.pair support (available qs)

def Sorted (qs : List Key) : Prop := qs.Pairwise fun p q => word q ≤ word p

theorem sorted_iff (qs : List Key) : Descending (qs.map block) ↔ Sorted qs := by
  rw [Descending,List.pairwise_map];rfl

theorem native (qs : List Key) :
    (ValidY (table qs).1 ↔ Sorted qs) ∧ (ValidB (table qs).2 ↔ Sorted qs) ∧
    (EqualRank (table qs).1 (table qs).2 ↔ Sorted qs) := by
  have a := Outer.principal support (available qs)
  exact ⟨(y_iff a).trans (sorted_iff qs),(b_iff a).trans (sorted_iff qs),
    (rank_iff a).trans (sorted_iff qs)⟩

theorem accepted {qs : List Key} (h : Sorted qs) :
    convert.toOrdinary (table qs).1 = some (table qs).2 ∧
    convert.toWeak (table qs).2 = some (table qs).1 ∧
    EqualRank (table qs).1 (table qs).2 := by
  have a := (checked qs).1.mpr ((native qs).1.mpr h)
  exact ⟨a,(convert.inverse _ _).mp a,convert.sound a⟩

theorem sound {w : List ℕ} {b : Forest} (e : convert.toOrdinary w = some b) :
    EqualRank w b := convert.sound e

theorem inverse (w : List ℕ) (b : Forest) : convert.toOrdinary w = some b ↔
    convert.toWeak b = some w := convert.inverse w b

end R5ZCheck.Seeds
