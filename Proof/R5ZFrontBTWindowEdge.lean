import R5ZFrontBTWindowChecks
import R5ZFrontBTWindowSource

/-! 截点本身同时通过真实三遍，两向唯一也不蕴涵共尾界。 -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5ZStableProtectBT
open R5ZStableCrownBT R5ZStableInflate R5ZStableManyBT
open R5ZStableBT (decodeHead)
open R5ZRaisedBT (twice)
open R5ZBTZone (bare)

abbrev material : Forest := forest [twice 1,bare 2]
abbrev cell : Column := [(0,material)]
abbrev base : Forest := forest [cell]
abbrev fee : List Key := [relKey 1 material]

theorem edge_guard : execute [] [] base = some [] ∧ Descend [] [] base (menu 0 base) base := by
  have m : menu 0 base = [fee] := by
    apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (List.pairwise_singleton _ _)
    intro u;unfold menu candidates
    rw [if_pos (by rfl),List.mem_mergeSort,List.mem_dedup];rfl
  have k := menu_ok (s:=fee) (by rw [m];exact List.mem_cons_self)
  have h : top 0 fee base.cols = [] := by decide +kernel
  have step : Tick [] [] base fee none := by
    refine .flat (P:=[]) (R:=[]) (V:=Tree.empty) (G:=Tree.empty) ?_ ?_ le_rfl
    · exact ⟨⟨by decide +kernel,fun _ => by decide +kernel⟩,h.symm,by decide +kernel,rfl⟩
    change Closes _ (project 0 (shift 0 1 Tree.empty)) Tree.empty
    rw [project_shift];exact .empty
  rw [execute,List.length_nil,m]
  exact ⟨skips_run (fun _ v => (List.mem_singleton.mp v).symm ▸ step),
    base,rfl,.inl ⟨fixed_idle k (fun _ ne => (ne h).elim),rfl⟩⟩

theorem edge_top : TopRest [[]] base.cols := by
  refine .cons (fun _ => ⟨by decide +kernel,by decide +kernel⟩) ?_ .nil
  intro e m;obtain rfl := List.mem_singleton.mp m
  refine .cons (fun _ => ⟨by decide +kernel,by decide +kernel⟩) ?_
    (.cons (fun _ => ⟨by decide +kernel,by decide +kernel⟩) ?_ .nil)
  · intro v y;simp [twice] at y;subst v;exact .nil
  intro v y;rw [List.mem_singleton.mp y];exact .nil

theorem guard_still {A T : Stack} {b : Column} (all : PhysBT.body A.length T = forest T)
    (empty : menu A.length (forest T) = []) : ReadGuard A b T T ∧ PutGuard A b T T := by
  by_cases p : Public (A ++ [b]) A.length
  · have eq : T = (forest T).cols ++ (shift (A.length+1) (forest T).cols.length Tree.empty).cols :=
      (List.append_nil _).symm
    unfold ReadGuard PutGuard AtRoot;rw [all]
    exact ⟨.inr ⟨p,_,Tree.empty,⟨[],by rw [execute,empty];rfl,rfl⟩,eq,eq⟩,
      .inr ⟨p,forest T,Tree.empty,by dsimp only;rw [empty];rfl,eq,eq⟩⟩
  exact ⟨.inl ⟨p,rfl⟩,.inl ⟨p,rfl⟩⟩

theorem edge_inside : Pre ReadGuard [[]] base.cols base.cols ∧ Post PutGuard [[]] base.cols base.cols := by
  have a := guard_still (A:=[[]]) (b:=cell) (T:=[]) rfl rfl
  have b := guard_still (A:=[[],cell]) (b:=twice 1) (T:=[bare 2]) rfl (by
    unfold menu candidates
    rw [if_pos (by rfl)];apply List.eq_nil_iff_forall_not_mem.mpr
    intro s;rw [List.mem_mergeSort,List.mem_dedup];exact List.not_mem_nil)
  have c := guard_still (A:=[[],cell,twice 1]) (b:=bare 2) (T:=[]) rfl rfl
  constructor
  · refine .cons a.1 ?_ .nil
    intro e m;rw [List.mem_singleton.mp m]
    refine .cons b.1 ?_ (.cons c.1 ?_ .nil)
    · intro e m;simp [twice] at m;subst e;exact .nil
    intro e m;rw [List.mem_singleton.mp m];exact .nil
  refine .cons ?_ .nil a.2
  intro e m;rw [List.mem_singleton.mp m]
  refine .cons ?_ (.cons ?_ .nil c.2) b.2
  · intro e m;simp [twice] at m;subst e;exact .nil
  intro e m;rw [List.mem_singleton.mp m];exact .nil

theorem edge_low : LowPost [] [[],cell] [[],cell] ∧ LowPre [] [[],cell] [[],cell] := by
  have off : ¬∃ v, Flag [] [] v := by rintro ⟨_,_,e⟩;contradiction
  have no : ¬∃ v, Flag [[],cell] (twice 1) v := by rintro ⟨_,_,e⟩;contradiction
  have flag : Flag [[]] cell false := ⟨.next (q:=0) (by decide) (by decide +kernel) .stop,by decide +kernel⟩
  have a := bare_both [[],cell,twice 1] (b:=bare 2) (by simp [bare])
  have inner : LowPost [[],cell] material.cols material.cols ∧ LowPre [[],cell] material.cols material.cols := by
    constructor
    · refine .cons rfl ?_ a.1 (.inl ⟨no,rfl⟩)
      intro i p H K e r
      obtain rfl := (Prod.mk.inj (Option.some.inj (e.symm.trans r))).2
      have m := List.mem_of_getElem? r;simp [twice] at m;rw [m.2];exact .nil
    refine .cons (.inl ⟨no,rfl⟩) rfl ?_ a.2
    intro i p H K e r
    obtain rfl := (Prod.mk.inj (Option.some.inj (e.symm.trans r))).2
    have m := List.mem_of_getElem? r;simp [twice] at m;rw [m.2];exact .nil
  constructor
  · refine .cons rfl (by simp) (.cons rfl ?_ .nil (.inr ⟨false,flag,?_⟩)) (.inl ⟨off,rfl⟩)
    · intro i p H K e r
      obtain rfl := (Prod.mk.inj (Option.some.inj (e.symm.trans r))).2
      rw [show H = material from (Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? r))).2]
      exact inner.1
    simp [Wrap,top,spanHigh]
  refine .cons (.inl ⟨off,rfl⟩) rfl (by simp) (.cons (.inr ⟨false,flag,?_⟩) rfl ?_ .nil)
  · simp [Unwrap]
  intro i p H K e r
  obtain rfl := (Prod.mk.inj (Option.some.inj (e.symm.trans r))).2
  rw [show K = material from (Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? r))).2]
  exact inner.2

/-- 连真实物理三遍及其唯一回读也不能代替首槽检查。 -/
theorem edge_three : Result edge (decodeHead edge) ∧ ¬ R5ZFrontBTGate.Window edge := by
  have t : RootTop (decodeHead edge) (decodeHead edge) := by
    have e : gate edge = none := by decide +kernel
    unfold gate at e;exact ⟨rfl,rfl,by rw [e]⟩
  exact ⟨both edge_shape.1 ⟨base,base,base,t,edge_top,edge_inside.2,edge_guard.2,edge_low.1⟩
    ⟨base,base,[],edge_low.2,edge_guard.1,edge_inside.1,edge_top,root_inverse edge_returns.1 t⟩,
    counterexample.2.2.2.1⟩

theorem edge_no_packet : ¬ PacketDomain (decodeHead edge) := by
  intro q
  have bad := packet_low (D:=base) (V:=decodeHead edge) edge_low.2 q
  exact Bool.false_ne_true ((by decide +kernel : entry 0 base = false).symm.trans bad)
end R5ZFrontBTWindow
