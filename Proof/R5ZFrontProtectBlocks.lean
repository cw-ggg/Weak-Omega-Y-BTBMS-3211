import R5ZFrontProtectThree
import R5ZHistEntryReturn
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}
open R5Z.HistStart.Bare R5Z.HistGrowth R5Z.HistPending
variable {j k : ℕ}

theorem consumed (w : Write A b t) (all : t.result A.length = t.new) :
    t.suffix.cols = [] ∧ (shift (A.length+1) t.kept.length t.trial).cols = t.child A.length := by
  have u := congrArg (fun F : Forest => F.cols.length) all
  change (t.new.cols ++ (shift (A.length+1) t.new.cols.length t.suffix).cols).length = t.new.cols.length at u
  simp [PhysBT.shift_cols] at u
  refine ⟨u,?_⟩
  by_contra miss
  have m := w.tail
  rw [w.read.layout,Patch.cut,if_neg miss,PhysBT.shift_cols,u,List.map_nil,List.append_cancel_left_eq] at m
  contradiction

theorem block_image (w : Write [] [] t) (f : Fit 1 t.new) (y : Written j k t) :
    ∃ F, t.read = shift 0 1 F := by
  obtain ⟨feeEq,_,all,blocks⟩ := y
  obtain ⟨T,h⟩ := existsBlocks 1 (j+1) k
  have trial := w.introduce
  rw [feeEq] at trial
  have v := blocks.trial h
  rw [HistRun.unpack,← blocks.lift (d:=1) h le_rfl,HistRun.unpack] at v
  have eq := (introduce_unique [] [] _ f.1).unique trial v
  have sub : (shift (([] : Stack).length+1) t.kept.length t.read).cols <+: (shift (([] : Stack).length+1) t.kept.length t.trial).cols := by
    rw [(consumed w all).2,Patch.child,w.read.high];exact List.prefix_append _ _
  rw [PhysBT.shift_cols,PhysBT.shift_cols] at sub
  obtain ⟨B,p,q⟩ := List.prefix_map_iff.mp sub
  have e := List.map_injective_iff.mpr (move_inj _ _) q
  rw [← e,eq,PhysBT.shift_cols] at p
  obtain ⟨C,_,l⟩ := List.prefix_map_iff.mp p
  exact ⟨forest C,cols_inj (by rw [PhysBT.shift_cols];exact l)⟩

theorem block_source (h : Blocks 0 0 (k+1) R) (full : Full 0 k L) (tr : Trace [] [] (forest R) L)
    (m : t ∈ L) : R5ZStableProtectBT.Seen 0 (finalBody 0 (forest R) L) t.fee := by
  obtain ⟨j,_,lt,e,_,_,_⟩ := full.2.1 _ m
  rw [lastBody h full tr]
  refine ⟨_,_,_,History.here _ [_] _ [],?_⟩
  obtain ⟨g,gx,gs,_⟩ := (tr.each _ m).1.cover
  rw [← gs]
  apply prefix_fee
  rw [gx,gs,e,row_eq]
  apply List.IsPrefix.map
  rw [List.prefix_iff_eq_take,Bare.fee,Bare.fee,List.length_replicate,List.take_replicate,min_eq_left (by omega)]

/-- 示例只从实际升序和逐笔结构取证。每个实写的保留段都含一个非裸槽。 -/
theorem blocks (k : ℕ) : ∃ R L, Blocks 0 0 (k+1) R ∧ execute [] [] (forest R) = some L ∧
    L.length = k ∧ Finished [] [] (forest R) L ∧ Remaining [] [] (forest R) L ∧
    ∀ t ∈ L, t.kept = [[(0,forest [bar 1 1])]] ∧ PlainUntil 0 L t ∧
      R5ZStableProtectBT.Seen 0 (finalBody 0 (forest R) L) t.fee := by
  obtain ⟨R,h⟩ := existsBlocks 0 0 (k+1)
  obtain ⟨L,e,f⟩ := h.run (menu_order 0 (forest R)) (fun _ m => menu_ok m) (fun _ a b => h.key a b.le)
  change execute [] [] (forest R) = some L at e
  obtain ⟨L',a,u⟩ := total h.entry.1 h.domain .start
  obtain rfl := Option.some.inj (e.symm.trans a)
  have plain (t : Patch) : PlainUntil 0 L t := by
    intro v m _
    obtain ⟨_,_,_,w⟩ := f.2.1 v m
    obtain ⟨q,_,r,_⟩ := u.trace.each _ m
    exact block_image q r w
  have all (t : Patch) (m : t ∈ L) : t.result 0 = t.new := by
    obtain ⟨_,_,_,w⟩ := f.2.1 _ m;exact w.2.2.1
  refine ⟨_,_,h,e,f.1,u,⟨?_,?_,fun _ m _ => block_source h f u.trace m,?_⟩,?_⟩
  · intro t m miss;exact (miss (consumed (u.trace.each _ m).1 (all t m)).2).elim
  · intro t m _ T y;rw [(consumed (u.trace.each _ m).1 (all t m)).1] at y;contradiction
  · intro _ _ t _ _ off;exact (off (plain t)).elim
  intro t m
  obtain ⟨_,_,_,w⟩ := f.2.1 _ m
  exact ⟨w.2.1,plain t,block_source h f u.trace m⟩
end R5ZFrontProtect
