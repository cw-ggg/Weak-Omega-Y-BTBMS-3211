import R5ZFrontPrepareLayout
import R5ZFrontPrepareSplit
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontPrepare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry
open R5ZStableCrownBT R5ZStableManyBT R5ZStableProtectBT
open R5ZFrontProtect (AtVisits Remaining)
open R5ZFrontBTReturn (Prepared Layout FlatFee TreeB)
open R5ZStableBT (decodeHead)
variable {A B P R S T U V : Stack} {b c : Column} {x z n : ℕ} {D E F G H J K W : Forest}
  {L : List Patch} {v : Bool} {ts : List TreeB}
open R5ZFrontBTGate (Provisional)
open R5ZSelfPacketBT (writeBT)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (forward Port sourceB)
open R5ZFrontBTReturn (level ChargedRows)
open Frontier (OutB Trees)
open Weak (Word)
variable {p : Port Word} {q : Port Forest} {y : Word} {l : Trees Word}

/-- 只在真正的临时表上检查原生地址和初始菜单，只在外根的真实日志上检查四种余项。 -/
structure Input (D : Forest) (L : List Patch) : Prop where
  frame : R5ZStableProtectBT.Frame (rooted D)
  ends : Ends (rooted D)
  surface : ∀ k ∈ menu 0 D, Surface (rooted D) (R5ZFan.outer 0) k
  rest : Remaining [] [] D L

def Tests (J : Forest) := ∀ D : Forest, LowPre [] J.cols ([]::D.cols) →
  ∀ L, execute [] [] D = some L → Input D L

theorem entry (w : writeBT n ts = some J) (a : LowPre [] J.cols ([]::D.cols))
    (run : execute [] [] D = some L) (i : Input D L) : Seed [] [] D ∧ VisitCheck [] [] D := by
  have f := R5ZFrontFresh.form_tail a (R5ZFrontFresh.form_written w)
  have s := seed f (low_shallow a (shallow w)) i.frame i.ends
  refine ⟨s,R5ZFrontProtect.checks s.start s.en s.rank s.store ⟨surfaces f i.surface,?_⟩⟩
  intro M e
  obtain rfl := Option.some.inj (e.symm.trans run)
  exact i.rest

theorem prepare (w : writeBT n ts = some J) (g : Orders J) (a : LowPre [] J.cols ([]::D.cols))
    (run : execute [] [] D = some L) (i : Input D L)
    (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (undo : UndoRoot (rooted K) (decodeHead H)) : Prepared H J := by
  obtain ⟨s,v⟩ := entry w a run i
  obtain ⟨can,post⟩ := lowWrite w a (gates (shallow w) a s.start.entry.fit g)
  exact ⟨D,K,L,s,v,can,post,run,pre,undo⟩

theorem prepared (w : writeBT n ts = some J) (d : R5ZStableProtectBT.Deflate J (decodeHead H))
    (g : Orders J) (i : Tests J) : Prepared H J := by
  obtain ⟨D,K,L,a,run,pre,_,undo⟩ := d
  exact prepare w g a run (i D a L run) pre undo

theorem outB_write (s : Provisional H) (w : writeBT n ts = some J)
    (d : R5ZStableProtectBT.Deflate J (decodeHead H)) (g : Orders J) (i : Tests J)
    (a : Layout H (sourceB q) (level (forward p q) y) ts 1 J.cols.tail) : OutB (forward p q) y H ts :=
  R5ZFrontFresh.outB_write s (prepared w d g i) a w

theorem outB (s : Provisional H) (w : writeBT n ts = some J)
    (d : R5ZStableProtectBT.Deflate J (decodeHead H)) (g : Orders J) (i : Tests J)
    (a : Leaves ts) : OutB (forward p q) y H ts :=
  outB_write s w d g i (layout w a)

theorem outB_input (t : Frontier.Trace yRun bRun (forward p q) y H l ts)
    (s : Provisional H) (w : writeBT n ts = some J)
    (d : R5ZStableProtectBT.Deflate J (decodeHead H)) (g : Orders J) (i : Tests J)
    (a : ChargedRows l) : OutB (forward p q) y H ts :=
  R5ZFrontFresh.outB_input t s (prepared w d g i) w a

/-- 补核实际访问后，在同一 K、J 上给出保护和低接的正向图。 -/
theorem rewind (w : writeBT n ts = some J) (g : Orders J) (a : LowPre [] J.cols ([]::D.cols))
    (run : execute [] [] D = some L) (i : Input D L)
    (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (check : Inspected [[]] (finalBody 0 D L).cols) (slots : QuietSlots [[]] K.cols) :
    Post PutGuard [[]] K.cols (finalBody 0 D L).cols ∧
    Descend [] [] (finalBody 0 D L) (menu 0 (finalBody 0 D L)) D ∧ LowPost [] ([]::D.cols) J.cols := by
  obtain ⟨s,v⟩ := entry w a run i
  obtain ⟨_,⟨e,_,_,rows,back⟩,_⟩ := start_log (A:=[]) (b:=[]) (R5ZFrontBTReturn.seed_body s) s v
  obtain rfl := Option.some.inj (run.symm.trans e)
  have h : RowsOK [[]] (forest (finalBody 0 D L).cols) := by rw [unpack];exact rows
  obtain ⟨test,bound⟩ := visits pre h check slots
  obtain ⟨_,⟨p0,q0⟩,_⟩ := complete_guard h test bound
  rw [pre_unique (r:=ReadGuard) read_single p0 pre] at q0
  exact ⟨q0,(back _).mpr rfl,(lowWrite w a (gates (shallow w) a s.start.entry.fit g)).2⟩

theorem tests_iff (a : LowPre [] J.cols ([]::D.cols)) (run : execute [] [] D = some L) :
    Tests J ↔ Input D L := by
  refine ⟨fun h => h D a L run,?_⟩
  intro i F u M e
  obtain rfl := cols_inj (List.cons.inj (low_pre_unique u a)).2
  obtain rfl := Option.some.inj (e.symm.trans run)
  exact i

theorem outB_read (s : Provisional H) (w : writeBT n ts = some J)
    (d : R5ZStableProtectBT.Deflate J (decodeHead H)) (g : Orders J) (i : Tests J)
    (img : ∃ F, R5ZSelfPacketBT.ReadBT F ts) : OutB (forward p q) y H ts :=
  R5ZFrontFresh.outB_paid s (prepared w d g i)
    (R5ZFrontBTReturn.read_rows (((R5ZSelfPacketBT.inverse img).mp w).1))

theorem inflate (w : writeBT n ts = some J) (g : Orders J) (a : LowPre [] J.cols ([]::D.cols))
    (run : execute [] [] D = some L) (i : Input D L)
    (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (check : Inspected [[]] (finalBody 0 D L).cols) (slots : QuietSlots [[]] K.cols)
    (top0 : R5ZStableInflate.RootTop E (rooted K)) (t : TopRest [[]] K.cols) :
    R5ZStableProtectBT.Inflate E J := by
  obtain ⟨post,back,lo⟩ := rewind w g a run i pre check slots
  exact ⟨K,finalBody 0 D L,D,top0,t,post,back,lo⟩
end R5ZFrontPrepare
