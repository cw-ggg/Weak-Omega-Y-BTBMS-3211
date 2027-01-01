import R5ZFrontEqualFeeLow
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5ZFrontEqualFee.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistEntry
open R5Z.HistStart.Bare (bar fee)
open R5ZStableManyBT R5ZStableProtectBT
variable {x n k m : ℕ} {A R T : Stack} {b : Column} {D E : Forest} {s : List Key} {L : List Patch}
open R5ZStableBT (encodeHead decodeHead decode_encode)
open R5ZStableCrownBT (UndoRoot undo_unique)
open R5ZStableInflate (RootTop)
open R5Z.HistGrowth (unmarked)

/-- 实际底体为空时不需对余下的同胞作额外假设。 -/
theorem empty_step (h : R5Z.PhysBT.body A.length R = Tree.empty) (b : Column) :
    ReadGuard A b R R ∧ PutGuard A b R R := by
  by_cases p : Public (A ++ [b]) A.length
  · have e : R = (Tree.empty : Forest).cols ++
        (shift (A.length+1) (Tree.empty : Forest).cols.length (forest R)).cols := by
      change R = [] ++ (shift _ 0 _).cols
      rw [shift_zero];rfl
    unfold ReadGuard PutGuard AtRoot
    rw [h]
    exact ⟨.inr ⟨p,Tree.empty,forest R,⟨[],rfl,rfl⟩,e,e⟩,.inr ⟨p,Tree.empty,forest R,rfl,e,e⟩⟩
  exact ⟨.inl ⟨p,rfl⟩,.inl ⟨p,rfl⟩⟩

def Silent (A R : Stack) := TopRest A R ∧ Pre ReadGuard A R R ∧ Post PutGuard A R R

theorem quiet (A : Stack) (p n : ℕ) : Silent A [bar p n] := by
  have g := empty_step (A:=A) (R:=[]) rfl (bar p n)
  have h : ∀ e ∈ bar p n, Silent (A ++ [bar p n]) e.2.cols := by
    intro e m;rw [(List.mem_replicate.mp m).2];exact ⟨.nil,.nil,.nil⟩
  exact ⟨.cons (fun _ => ⟨unmarked _ _ _,by simp [pureTop,Tree.cols]⟩) (fun e m => (h e m).1) .nil,
    .cons g.1 (fun e m => (h e m).2.1) .nil,.cons (fun e m => (h e m).2.2) .nil g.2⟩

theorem visits (k : ℕ) : Silent [[]] (source k).cols := by
  have no : R5Z.PhysBT.below 1 (bar 0 (k+3)) = false := rfl
  have e : R5Z.PhysBT.body 1 [bar 0 (k+3)] = Tree.empty := by
    rw [R5Z.PhysBT.body,List.takeWhile_cons,no];rfl
  have g := empty_step (A:=[[]]) e (leaf 0)
  have t := quiet [[],leaf 0] 0 (k+3)
  have h : ∀ e ∈ leaf 0, Silent [[],leaf 0] e.2.cols := by
    intro e m;rw [List.mem_singleton.mp m];exact quiet _ _ _
  have off : pureTop 1 (leaf 0) (forest [bar 0 (k+3)]) = none := by
    have r : R5Z.PhysBT.parent (priceRow (1+1) (bar 0 (k+3))) 0 = some 0 := rfl
    simp [pureTop,Tree.cols,r,guard]
  exact ⟨.cons (fun _ => ⟨leafNoMark 0,off⟩) (fun e m => (h e m).1) t.1,
    .cons g.1 (fun e m => (h e m).2.1) t.2.1,.cons (fun e m => (h e m).2.2) t.2.2 g.2⟩

abbrev head (k : ℕ) := encodeHead (rooted (source k))
abbrev table (R : Stack) := forest ([]::R)

theorem root_iff (k : ℕ) (E : Forest) : RootTop (rooted (source k)) E ↔ E = rooted (source k) := by
  have e : pureTop 0 [] (forest (rooted (source k)).cols.tail) = none := by rfl
  simp only [RootTop,e];exact ⟨fun h => h.2.2,fun h => ⟨rfl,rfl,h⟩⟩

theorem undo (k : ℕ) : UndoRoot (rooted (source k)) (rooted (source k)) := by
  have e : pureTop 0 [] (forest (rooted (source k)).cols.tail) = none := by rfl
  refine ⟨rfl,rfl,?_⟩;rw [e]

/-- 对所有长度给出上游的三遍关系规格。唯一性从关闭的根纯口推出。 -/
theorem result (h : Blocks 0 0 (k+1) R) : Result (head k) (table R) := by
  obtain ⟨_,_,_,_,L,run,fin,full,_,_,last,_⟩ := h.roundTrip
  have fwd := descend h full fin.trace run
  have both := bare_step (A:=[]) (b:=[]) (by simp) (low h (A:=[[]]) rfl)
  obtain ⟨tops,pre,post⟩ := visits k
  have dec : decodeHead (head k) = rooted (source k) := decode_encode rfl
  have fw : Inflate (rooted (source k)) (table R) :=
    ⟨source k,source k,forest R,(root_iff k _).mpr rfl,tops,post,fwd,both.1⟩
  have bw : Deflate (table R) (rooted (source k)) :=
    ⟨forest R,source k,L,both.2,run,by rw [last];exact pre,tops,undo k⟩
  delta Result
  rw [dec]
  refine ⟨fun V => ⟨?_,by rintro rfl;exact fw⟩,fun E => ⟨fun t => deflate_unique t bw,
    by rintro rfl;exact bw⟩,fun d => ⟨?_,by rintro rfl;exact ⟨_,bw,rfl⟩⟩⟩
  · rintro ⟨K,J,D,p,_,a,b,c⟩
    obtain rfl : K = source k := cols_inj (List.cons.inj (Tree.node.inj ((root_iff k _).mp p))).2
    obtain rfl := cols_inj (post_unique (r:=PutGuard) put_single a post)
    obtain rfl := descend_unique b fwd
    exact cols_inj (low_post_unique c both.1)
  rintro ⟨E,t,rfl⟩;rw [deflate_unique t bw]

end R5ZFrontEqualFee.History
