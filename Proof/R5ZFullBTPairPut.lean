import R5ZFullBTPairPacket
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5ZStableScanY (one plain)
open R5ZStableLineBT (count scan_count)

/-- split 后余包无子，children 把空根值重写为单裸。 -/
def LastPut (v G : Forest) : Prop := v = Tree.empty ∧ G = Tree.empty ∨
  v = one ∧ G = forest [bar 2 1]

theorem last_put {v G : Forest} : LastPut v G ↔ ∃ p, G = lastH 2 p ∧ v = value p := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨false,rfl,rfl⟩
    exact ⟨true,rfl,rfl⟩
  rintro ⟨(_|_),rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

def WriteBT (ts : List BTree) (J : Forest) : Prop := ∃ (xs ys : List BTree) (v H K G : Forest) (a b c : Column),
  ts = [root (.mk xs Tree.empty) (.mk ys Tree.empty) v] ∧
  (∀ t ∈ xs, t = plain Tree.empty) ∧ (∀ t ∈ ys, t = plain Tree.empty) ∧
  0 < count xs ∧ count xs = count ys ∧
  WriteFee 1 ([0].take 1) (0,.mk xs Tree.empty) (0,H) ∧ Prune 0 H (bar 0 2) a ∧
  WriteFee 2 (([0] ++ [1]).take 2) (1,.mk ys Tree.empty) (1,K) ∧ Prune 1 K (bar 1 2) b ∧
  ([0,1].take 2)[1]? = some 1 ∧ LastPut v G ∧ Prune 1 G (b ++ [(1,K)]) c ∧
  J = forest [[],a ++ [(0,H)],c ++ [(1,G)]]

theorem pop (u k : ℕ) : Prune u (pureH (u+1) k) (bar u 2) [] := by
  have h := Forest.empty_lt (pos (u+1) k)
  exact .pop (a:=[(u,Tree.empty)]) ⟨rfl,h⟩ (.pop (a:=[]) ⟨rfl,h⟩ (.stop (by simp)))

theorem stop (k : ℕ) (p : Bool) : Prune 1 (lastH 2 p) [(1,pureH 2 k)] [(1,pureH 2 k)] :=
  no_pop (z:=2) (Y:=[]) (order 1 k p)

theorem write_paid (u k : ℕ) (path : List ℕ) (m : u ∈ path) (i : u = path.idxOf u) :
    WriteFee (u+1) path (u,paid (k+1)) (u,pureH (u+1) k) := by
  apply fee_back
  refine ⟨m,i,?_⟩
  simp only [Tree.cols,List.length_replicate];exact ⟨trivial,rfl⟩

theorem packet_write (k : ℕ) (p : Bool) : WriteBT (trees k p) (table k p) := by
  let xs := List.replicate (k+1) (plain (Tree.empty : Forest))
  have all : ∀ t ∈ xs, t = plain Tree.empty := fun _ m => (List.mem_replicate.mp m).2
  exact ⟨xs,xs,value p,pureH 1 k,pureH 2 k,lastH 2 p,[],[],[(1,pureH 2 k)],rfl,all,all,
    by rw [show count xs = k+1 from scan_count _];omega,rfl,write_paid 0 k _ (by decide) rfl,pop 0 k,
    write_paid 1 k _ (by decide) rfl,pop 1 k,rfl,last_put.mpr ⟨p,rfl,rfl⟩,stop k p,rfl⟩

theorem recover_paid {u : ℕ} {path : List ℕ} {xs : List BTree} {H : Forest}
    (h : WriteFee (u+1) path (u,.mk xs Tree.empty) (u,H)) :
    H = forest (List.replicate (count xs) (bar (u+1) 2)) := by
  obtain ⟨_,ts,e,_,r⟩ := h;cases e;exact r

theorem all_paid {xs : List BTree} (m : ∀ t ∈ xs, t = plain Tree.empty) :
    xs = List.replicate (count xs) (plain Tree.empty) := by
  have e : xs = List.replicate xs.length (plain Tree.empty) := List.eq_replicate_iff.mpr ⟨rfl,m⟩
  rw [e,scan_count]

theorem write_range {J : Forest} {ts : List BTree} : WriteBT ts J ↔ ∃ k p, J = table k p ∧ ts = trees k p := by
  constructor
  · rintro ⟨xs,ys,v,H,K,G,a,b,c,rfl,m,n,hi,l,f,j,g,i,_,t,h,rfl⟩
    obtain ⟨p,rfl,rfl⟩ := last_put.mp t
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have x := recover_paid f
    have y := recover_paid g
    rw [e] at x;rw [←l,e] at y
    subst H K
    rw [j.unique (pop 0 k),i.unique (pop 1 k)] at *
    refine ⟨k,p,by rw [h.unique (stop k p)];rfl,?_⟩
    rw [all_paid m,all_paid n,←l,e];rfl
  rintro ⟨k,p,rfl,rfl⟩;exact packet_write k p

theorem inverse_packet {J : Forest} {ts : List BTree} : ReadBT J ts ↔ WriteBT ts J := by
  rw [read_range,write_range]
end R5ZFullBTPair
