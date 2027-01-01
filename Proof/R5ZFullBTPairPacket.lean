import R5ZFullBTPairPass
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5ZStableScanY (one plain Y YTree)
open R5ZStableLineBT (count scan_count)

abbrev value (p : Bool) : Forest := if p then one else .empty

def pair {X : Type} (x v : X) (n : ℕ) : List (R5ZTipStruct.Tree X) :=
  let e := R5ZTipStruct.Packet.mk [] x
  let d := R5ZTipStruct.Packet.mk (List.replicate n (plain x)) x
  let t := R5ZTipStruct.Tree.mk (.odd 1 [(1,d),(1,.mk [] v)] []) e
  [.mk (.odd 0 [(0,d)] [t]) e]

abbrev trees (k : ℕ) (p : Bool) := pair Tree.empty (value p) (k+1)
abbrev weakTrees (k : ℕ) (p : Bool) := pair ([] : Y) (if p then [1] else []) (k+1)
abbrev emptyP : BPacket := .mk [] Tree.empty
abbrev paid (n : ℕ) : BPacket := .mk (List.replicate n (plain Tree.empty)) Tree.empty
abbrev child (d : BPacket) (v : Forest) : BTree := .mk (.odd 1 [(1,d),(1,.mk [] v)] []) emptyP
abbrev root (d e : BPacket) (v : Forest) : BTree := .mk (.odd 0 [(0,d)] [child e v]) emptyP

/-- 末价不带双宿主，没有孩子，至多一个单裸。读余串时单裸变空根。 -/
def LastRead (H V : Forest) : Prop :=
  let n := (H.cols.takeWhile (fun c => decide (c = bar 2 2))).length
  n = 0 ∧ (H.cols.drop n = [] ∧ V = Tree.empty ∨ H.cols.drop n = [bar 2 1] ∧ V = one)

theorem last_read {H V : Forest} : LastRead H V ↔ ∃ p, H = lastH 2 p ∧ V = value p := by
  constructor
  · rintro ⟨h,e⟩;rw [h,List.drop_zero] at e
    rcases e with ⟨m,rfl⟩|⟨m,rfl⟩
    · exact ⟨false,cols_inj m,rfl⟩
    exact ⟨true,cols_inj m,rfl⟩
  rintro ⟨(_|_),rfl,rfl⟩
  · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩

/-- 两层均先补两裸，沿 bend 得到唯一孩子，以 active 加 1 读它。两笔纯费
    等宽且非空，末件按 LastRead 读。外根号检查和高低切口均在图内。 -/
def ReadBT (J : Forest) (ts : List BTree) : Prop := ∃ H K G d e v,
  J = forest [[],[(0,H)],[(1,K),(1,G)]] ∧ H ≠ Tree.empty ∧ H.cols.length = K.cols.length ∧
  Pad 0 [(0,H)] 0 [(0,H)] ∧ Pad 1 [(1,K),(1,G)] 1 [(1,K),(1,G)] ∧
  PhysBT.body 1 [[(1,K),(1,G)]] = forest [[(1,K),(1,G)]] ∧
  ReadFee 1 ([0].take 1) (0,H) (0,d) ∧ ReadFee 2 (([0] ++ [1]).take 2) (1,K) (1,e) ∧
  ([0,1].take 2).idxOf (1:ℕ) = 1 ∧ LastRead G v ∧
  R5ZStableInflate.Higher 0 [child e v] ∧ Lower 0 [] ∧
  ts = [root d e v] ∧ ∀ t ∈ ts, ∀ tip low, t = .mk tip low → tip.k = 1

variable {J : Forest} {ts : List BTree}

theorem packet_read (k : ℕ) (p : Bool) : ReadBT (table k p) (trees k p) := by
  refine ⟨pureH 1 k,pureH 2 k,lastH 2 p,paid (k+1),paid (k+1),value p,rfl,pos _ _,?_,
    .zero (pos _ _),.zero (pos _ _),rfl,⟨by simp,rfl,?_⟩,⟨by simp,rfl,?_⟩,rfl,
    last_read.mpr ⟨p,rfl,rfl⟩,?_,by simp [Lower],rfl,?_⟩
  · simp [Tree.cols]
  · simp only [Tree.cols,List.length_replicate];exact ⟨trivial,rfl⟩
  · simp only [Tree.cols,List.length_replicate];exact ⟨trivial,rfl⟩
  · intro t m tip low eq;rw [List.mem_singleton.mp m] at eq;cases eq;exact (by decide : 1 < 3)
  intro t m tip low eq
  change t ∈ [root (paid (k+1)) (paid (k+1)) (value p)] at m
  rw [List.mem_singleton.mp m] at eq;cases eq;rfl

theorem read_range {J : Forest} : ReadBT J ts ↔ ∃ k p, J = table k p ∧ ts = trees k p := by
  constructor
  · rintro ⟨H,K,G,d,e,v,rfl,h,len,_,_,_,⟨_,_,a,b⟩,⟨_,_,c,f⟩,_,t,_,_,rfl,_⟩
    obtain ⟨p,rfl,rfl⟩ := last_read.mp t
    have nz : H.cols ≠ [] := fun l => h (cols_inj l)
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil nz).ne'
    change H = forest (List.replicate H.cols.length (bar 1 2)) at a
    change K = forest (List.replicate K.cols.length (bar 2 2)) at c
    change d = paid H.cols.length at b
    change e = paid K.cols.length at f
    rw [eq] at a b;rw [←len,eq] at c f
    exact ⟨k,p,by rw [a,c],by rw [b,f];rfl⟩
  rintro ⟨k,p,rfl,rfl⟩;exact packet_read k p
end R5ZFullBTPair
