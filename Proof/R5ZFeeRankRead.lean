import R5ZFeeRankCut
/-! 对试写词的实际收费同时读取实号与外名次。源表的全部查名从目标实槽反查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {γ β ν : Type} {A B : Table} {i m x q d j : ℕ} {h : Addr}
    {K : Packet γ β ν} {D T : List (Slot (Packet γ β ν))}
local notation "μ" => push q d

theorem number_copy (q d i : ℕ) : push (2*q) (2*d) i / 2 = push q d (i/2) := by
  unfold push;split <;> split <;> omega

theorem use_copy (v : useName K i) : useName (PacketMap.packet q d K) (μ i) := by
  obtain ⟨a,t,y⟩ := v
  refine ⟨PacketMap.billed q d a,List.mem_map_of_mem t,?_⟩
  rcases y with rfl|⟨b,k,rfl⟩
  · exact .inl (number_copy _ _ (ofLex (ofLex (ofLex a).1).1).1)
  exact .inr ⟨PacketMap.tree q d b,List.mem_map_of_mem k,number_copy _ _ (tagNumber b)⟩

def privateNames (A : Table) (x : ℕ) (D : List (Slot (Packet γ β ν))) :=
  ∀ t ∈ D, ∀ i, useName (ofLex (ofLex t).2).2 i → i ∈ pathOf A x

theorem pull_names (w : Window A B q d h) (s : Anchors A) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x) (v : privateNames B (x+d) T)
    (t : T = D.map (shift q d (PacketMap.packet q d))) : privateNames A x D := by
  intro a y i b
  rw [t] at v
  have u := v _ (List.mem_map_of_mem y) _ (use_copy (q:=q) (d:=d) b)
  have u0 := (path_mem.mp u).1
  rw [← push_right k.le (d:=d)] at u0
  exact path_mem.mpr ⟨(pushMono q d).lt_iff_lt.mp u0,(enabled_copy w p e s k l z).mp (path_mem.mp u).2⟩

def renumber (q d : ℕ) : Slot (Packet γ β ν) → Slot (Packet γ β ν) :=
  shift q d (PacketMap.packet q d)

theorem rendered_move (w : Window A B q d h) (s : Anchors A) (o : A.Ordered)
    (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x)
    (named : Named A x x D) (v : privateNames A x D) (t : T = D.map (renumber q d)) :
    rendered B (x+d) T = (rendered A x D).map (renumber (positionOf A q) (gapWidth A B q d x)) := by
  rw [rendered,rendered,t,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a y
  exact rank_slot_push (t:=a) (lookup_move w s o p e k l z (named _ y).2)
    (fun i b => lookup_move w s o p e k l z (v a y i b))

variable [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
    {plus plus' : ℕ → Prop} {z z' : ℕ → Material γ β ν} {C C' : Cash (Packet γ β ν)}
    {stop stop' : ℕ → ℕ}
local notation "booked" => book A (sheet plus z) C
local notation "trialed" => book B (sheet plus' z') C'

def rankedFees (R : Receipts (Packet γ β ν)) (A : Table) (stop : ℕ → ℕ) (x : ℕ) :=
  rendered A x (published R A stop secondRow x)

structure Ranked (A B : Table) (q d : ℕ) (R T : Receipts (Packet γ β ν)) (stop stop' : ℕ → ℕ) : Prop where
  physical : Served A B q d (PacketMap.packet q d) R T stop stop'
  byRank : ∀ ⦃x⦄, q < x → x ≤ q+d → A publicRow 2 x →
    privateNames A x (published R A stop secondRow x) ∧
    privateNames B (x+d) (published T B stop' secondRow (x+d)) ∧
    positionOf B (x+d) = positionOf A x + gapWidth A B q d x ∧
    rankedFees T B stop' (x+d) = (rankedFees R A stop x).map (renumber (positionOf A q) (gapWidth A B q d x))

theorem ranked (w : Window A B q d h) (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ h)
    (y : Served A B q d (PacketMap.packet q d) booked trialed stop stop') (sib : (sheet plus' z').Siblings B)
    (cap : Admissible B (sheet plus' z') C') (tips : TipTables B plus' z') (legal : ∀ i, Legal (z' i)) :
    Ranked A B q d booked trialed stop stop' := by
  refine ⟨y,?_⟩
  intro x k l a
  have b := (public_copy w p (fun _ => e) k l).mpr a
  have u := (tips.local_names legal).public_names (s.same w.same (p.trans_lt w.last.earlier)) w.ord
    sib cap b le_rfl stop'
  have v : privateNames B (x+d) (published trialed B stop' secondRow (x+d)) :=
    fun t h _ a => (u t h a).1
  obtain ⟨_,named,_,move⟩ := y.names k l a
  have back := pull_names w s p (fun _ => e) k l a v move.word
  exact ⟨back,v,width_eq w s o p (fun _ => e) k l a,
    rendered_move w s o p (fun _ => e) k l a named back move.word⟩
end
end R5Z.Fee.Pieces
