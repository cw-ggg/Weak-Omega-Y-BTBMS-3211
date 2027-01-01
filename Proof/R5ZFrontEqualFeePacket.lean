import R5ZFrontEqualFeePasses
import R5ZFrontOrdinaryOrderFamily
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5ZFrontEqualFee.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistEntry
open R5Z.HistStart.Bare (bar fee)
open R5ZStableManyBT R5ZStableProtectBT
variable {x n k m : ℕ} {A R T : Stack} {b : Column} {D E : Forest} {s : List Key} {L : List Patch}
open R5ZStableInflate (BTree)
open R5ZSelfPacketBT (Reads ReadBT seed lower high readBT writeBT)
open R5ZFullTowerPacket (StackRun map_run)
open R5ZFrontOrdinaryOrder.Family (nilFee unit read_unit)
open R5ZStableScanY (charged grade)
variable {p : List ℕ}

/-- 用原号先序给出每层两列。裸串第一、二槽留作路径，余槽逐件收费。 -/
theorem bare_run (x u n : ℕ) : StackRun (bar x u) (bar x n) (bar x (u+n)) := by
  induction n generalizing u with
  | zero => exact .nil
  | succ n ih =>
    rw [bar,bar,List.replicate_succ]
    refine .cons (.stop ?_) ?_
    · intro e _ s;exact (empty_le_D3 _).not_gt s.2
    rw [←List.replicate_succ',show u+(n+1)=u+1+n by omega]
    exact ih _

theorem leaf_run (x : ℕ) : StackRun (seed x x) (leaf x) (leaf x) := by
  have gt : Tree.empty < forest [bar (x+1) 1] := Forest.empty_lt (by simp [forest,Tree.empty])
  exact .cons (.pop (a:=[(x,Tree.empty)]) ⟨rfl,gt⟩ (.pop (a:=[]) ⟨rfl,gt⟩ (.stop (by simp)))) .nil

theorem unpack_empty (z : ℕ) (mem : x ∈ p) :
    R5ZFullTowerPacket.unpack z p (x,Tree.empty) = some (p.idxOf x,nilFee) := by
  simp only [R5ZFullTowerPacket.unpack,guard,mem,if_true,Option.bind_eq_bind,Option.bind_some];rfl

theorem active (mem : x ∈ p) :
    x ∈ p.take (p.idxOf x+1) ∧ (p.take (p.idxOf x+1)).idxOf x = p.idxOf x := by
  have l := List.idxOf_lt_length_iff.mpr mem
  have m : x ∈ p.take (p.idxOf x+1) := by
    apply List.mem_of_getElem? (i:=p.idxOf x)
    rw [List.getElem?_take,if_pos (by omega),List.getElem?_idxOf mem]
  exact ⟨m,by simpa only [List.take_append_drop] using
    (List.idxOf_append_of_mem (l₂:=p.drop (p.idxOf x+1)) m).symm⟩

theorem deeper (mem : x ∈ p) (bound : ∀ i ∈ p, i ≤ x) :
    let next := p.take (p.idxOf x+1) ++ [x+2]
    x+2 ∈ next ∧ next.idxOf (x+2) = p.idxOf x+1 ∧ ∀ i ∈ next, i ≤ x+2 := by
  have l := List.idxOf_lt_length_iff.mpr mem
  have low : ∀ i ∈ p.take (p.idxOf x+1), i ≤ x := fun i m => bound i (List.mem_of_mem_take m)
  have no : x+2 ∉ p.take (p.idxOf x+1) := by intro m;have := low _ m;omega
  refine ⟨by simp,?_,?_⟩
  · rw [List.idxOf_append_of_notMem no,List.idxOf_cons_self,List.length_take,min_eq_left (by omega),Nat.add_zero]
  intro i m
  rcases List.mem_append.mp m with m|m
  · have := low i m;omega
  exact (List.mem_singleton.mp m).le

theorem all_high {j : ℕ} {ts : List BTree} (h : ∀ t ∈ ts, grade t = 2*(j+1)+1) : lower j ts := by
  have e : ts.dropWhile (high j) = [] := by
    induction ts with
    | nil => rfl
    | cons a l ih =>
      rw [List.dropWhile_cons,if_pos]
      · exact ih (fun _ m => h _ (.tail _ m))
      exact decide_eq_true (by have := h a List.mem_cons_self;omega : 2*j+1 < grade a)
  delta R5ZSelfPacketBT.lower
  rw [e];rfl

theorem packet (h : Blocks x n k R) (mem : x ∈ p) (bound : ∀ i ∈ p, i ≤ x) :
    ∃ ts, Reads (x+1) x p R ts ∧ ∀ t ∈ ts, grade t = 2*p.idxOf x+1 := by
  induction k generalizing x n p R with
  | zero => rw [blocks_zero.mp h];exact ⟨[],.nil,by simp⟩
  | succ k ih =>
    obtain ⟨T,rfl,r⟩ := blocks_step.mp h
    obtain ⟨m,e,b⟩ := deeper mem bound
    obtain ⟨ts,sub,g⟩ := ih r m b
    rw [e] at g
    obtain ⟨ma,eq⟩ := active mem
    have stack : StackRun (seed x x) (bar x (n+1)) (bar x (n+3)) := by
      rw [show n+3=2+(n+1) by omega];exact bare_run x 2 (n+1)
    have pay := map_run (unpack_empty (x+2) ma) (n+1)
    rw [eq] at pay
    have next : Reads (x+2) x p (bar x (n+3)::T)
        [charged (p.idxOf x) (List.replicate (n+1) (p.idxOf x,nilFee)) (.mk ts Tree.empty)] := by
      refine .node (p:=x) (y:=bar x (n+1)) (B:=T) (S:=[]) (.two ?_) mem rfl stack pay ?_
        (List.append_nil _).symm sub (all_high g) .nil
      · simp
      rw [r.body];rfl
    have no : R5Z.PhysBT.below (x+1) (bar x (n+3)) = false := decide_eq_false (by omega : ¬ x+1 ≤ x)
    refine ⟨_,.node (p:=x) (y:=leaf x) (B:=[]) (ks:=[]) (r:=[(p.idxOf x,unit 0)])
      (.zero (by simp [forest,Tree.empty])) mem rfl (leaf_run x) ?_ ?_ rfl .nil rfl next,?_⟩
    · rw [leaf,List.mapM_cons];erw [read_unit (m:=0) ma eq];rfl
    · rw [R5Z.PhysBT.body,List.takeWhile_cons,no];rfl
    intro t mt
    rcases List.mem_cons.mp mt with rfl|m
    · rfl
    rw [List.mem_singleton.mp m];rfl

theorem length (h : Blocks x n k R) : R.length = 2*k := by
  induction k generalizing x n R with
  | zero => rw [blocks_zero.mp h];rfl
  | succ k ih =>
    obtain ⟨_,rfl,b⟩ := blocks_step.mp h
    rw [List.length_cons,List.length_cons,ih b];omega

theorem both (h : Blocks 0 0 (k+1) R) : ∃ ts, readBT (table R) = some ts ∧
    ∀ f, writeBT f ts = some (table R) ↔ 2*(k+1) ≤ f := by
  obtain ⟨ts,pay,g⟩ := packet h (p:=[0]) (by simp) (by simp)
  have rd : R5ZSelfPacketBT.ReadBT (table R) ts := ⟨_,rfl,pay,g⟩
  refine ⟨_,R5ZSelfPacketBT.readBT_spec.mpr rd,?_⟩
  intro f
  rw [R5ZSelfPacketBT.writeBT_spec,show (table R).cols.tail.length = 2*(k+1) from length h]
  exact and_iff_right rd.write

end R5ZFrontEqualFee.History
