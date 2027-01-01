import R5ZStableInflatePass
import R5ZTipStructData

/-! bt_packets.cpp 的单孩子、全高、无附高分支。沿路祖先恰为 range (x+1)。 -/
set_option maxHeartbeats 1800000
namespace R5ZStableInflate
open R5Z BTBMS R5Z.PhysBT R5Z.HistGrowth R5Z.HistStart.Bare
abbrev BTree := R5ZTipStruct.Tree Forest
abbrev BPacket := R5ZTipStruct.Packet Forest
abbrev Charges := List (ℕ × BPacket)

/-- 空值且孩子全部进入 high。 -/
def Higher (x : ℕ) (ts : List BTree) : Prop :=
  ∀ t ∈ ts, ∀ tip low, t = .mk tip low → 2*x+1 < tip.k

/-- packet 的终点取到本层末尾。两个起始槽已经就位，不走补槽分支。 -/
inductive Reads : ℕ → Stack → List BTree → Prop where
  | nil {x : ℕ} : Reads x [] []
  | child {x j : ℕ} {Y : Column} {T : Stack} {r : Charges} {ts : List BTree} :
      PhysBT.body (x+1) T = forest T → Y ≠ [] →
      j = (List.range (x+1)).idxOf x →
      (∀ e ∈ Y, e.1 ∈ (List.range (x+1)).take (j+1) ∧ e.2 = Tree.empty) →
      r = Y.map (fun e => (((List.range (x+1)).take (j+1)).idxOf e.1, .mk [] Tree.empty)) →
      Reads (x+1) T ts → Higher j ts →
      Reads x ((bar x 2 ++ Y)::T) [.mk (.odd j r ts) (.mk [] Tree.empty)]

/-- put 从当前父和 active.back 生成两裸。空价不会引发回删。 -/
inductive Writes : ℕ → List BTree → Stack → Prop where
  | nil {x : ℕ} : Writes x [] []
  | child {x j : ℕ} {Y : Column} {T : Stack} {r : Charges} {ts : List BTree} :
      j < (List.range (x+1)).length → ((List.range (x+1)).take (j+1)).getLast? = some x →
      List.Forall₂ (fun a e => ((List.range (x+1)).take (j+1))[a.1]? = some e.1 ∧
        a.2 = R5ZTipStruct.Packet.mk [] Tree.empty ∧ e.2 = Tree.empty) r Y →
      Writes (x+1) ts T → Writes x [.mk (.odd j r ts) (.mk [] Tree.empty)] ((bar x 2 ++ Y)::T)

variable {x z n k : ℕ} {R T : Stack} {ts us : List BTree}

theorem index_last (x : ℕ) : (List.range (x+1)).idxOf x = x := by
  have h := List.idxOf_lt_length_iff.mpr (show x ∈ List.range (x+1) by simp)
  have u := List.getElem_idxOf h
  rw [List.getElem_range] at u;exact u

theorem active (x : ℕ) : (List.range (x+1)).take (x+1) = List.range (x+1) := by simp

theorem Reads.write (u : Reads x R ts) : Writes x ts R := by
  induction u with
  | nil => exact .nil
  | @child x j Y T r ts _ _ idx a price _ _ ih =>
    rw [index_last] at idx;subst j
    refine .child (by simp) (by rw [active,List.range_succ,List.getLast?_concat]) ?_ ih
    rw [price,List.forall₂_map_left_iff]
    apply List.forall₂_iff_get.mpr
    refine ⟨rfl,?_⟩
    intro i h g
    have m := a _ (List.getElem_mem h)
    exact ⟨List.getElem?_idxOf m.1,rfl,m.2⟩

theorem Reads.unique (u : Reads x R ts) (v : Reads x R us) : ts = us := by
  induction u generalizing us with
  | nil => cases v;rfl
  | @child x j Y T r ts b y idx a price t hi ih =>
    generalize e : (bar x 2 ++ Y)::T = V at v
    cases v with
    | nil => contradiction
    | @child _ i W U q vs _ _ idx' _ price' w _ =>
      obtain ⟨ee,rfl⟩ := List.cons.inj e
      obtain rfl := List.append_cancel_left ee
      rw [idx] at price ⊢
      rw [idx'] at price' ⊢
      rw [price,price',ih w]

theorem reads_ladder (a : Ladder x n R) : ∃ ts, Reads x R ts ∧
    (∀ t ∈ ts, ∀ tip low, t = .mk tip low → tip.k = 2*x+1) := by
  induction a with
  | nil => exact ⟨[],.nil,by simp⟩
  | @step x n R u ih =>
    obtain ⟨ts,t,h⟩ := ih
    have l : bar x (n+3) = bar x 2 ++ bar x (n+1) := by
      rw [bar,bar,bar,List.replicate_append_replicate,show 2+(n+1)=n+3 by omega]
    rw [l]
    refine ⟨_,.child u.body (by simp [bar]) (index_last _).symm ?_ rfl t ?_,?_⟩
    · intro e m;rw [(List.mem_replicate.mp m).2,active];exact ⟨by simp,rfl⟩
    · intro a m tip low eq;rw [h _ m _ _ eq];omega
    intro a m tip low eq
    rw [List.mem_singleton.mp m] at eq
    cases eq;rfl

def ReadBT (E : Forest) (ts : List BTree) : Prop := E.cols.head? = some [] ∧ Reads 0 E.cols.tail ts ∧
  ∀ t ∈ ts, ∀ tip low, t = .mk tip low → tip.k = 1

def WriteBT (ts : List BTree) (E : Forest) : Prop := ∃ R, E = forest ([]::R) ∧ Writes 0 ts R

theorem packet (u : Ladder 0 z R) : ∃! ts, ReadBT (forest ([]::R)) ts ∧ WriteBT ts (forest ([]::R)) := by
  obtain ⟨ts,t,h⟩ := reads_ladder u
  exact ⟨ts,⟨⟨rfl,t,h⟩,R,rfl,t.write⟩,fun _ v => Reads.unique v.1.2.1 t⟩

end R5ZStableInflate
