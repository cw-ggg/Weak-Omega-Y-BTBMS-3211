import R5ZFrontPrepare
import R5ZFrontPrepareBad
import R5ZSelfPassBT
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

/-- 一次给出整条同层检查，可以跳过关门行。 -/
inductive Checked : Stack → Stack → Prop where
  | nil {A : Stack} : Checked A []
  | off {A R : Stack} {b : Column} : (¬∃ v, Flag A b v) → Checked (A ++ [b]) R → Checked A (b::R)
  | on {A R T : Stack} {b : Column} {v : Bool} : Flag A b v → Unwrap A.length b v R T →
      Gate A.length b R T → Checked (A ++ [b]) T → Checked A (b::R)

theorem Checked.follow (a : Checked [] J.cols) (tr : Walk [] J.cols A U) : Checked A U := by
  induction tr with
  | start => exact a
  | next _ r ih =>
    cases ih with
    | off no t => obtain rfl := read_low_single r (.inl ⟨no,rfl⟩);exact t
    | on f u _ t => obtain rfl := read_low_single r (.inr ⟨_,f,u⟩);exact t

theorem Checked.gates (a : Checked [] J.cols) : Gates J := by
  intro A c U tr v f T u
  cases a.follow tr with
  | off no _ => exact (no ⟨v,f⟩).elim
  | on flag r g _ =>
    obtain rfl := f.same flag
    obtain rfl := unwrap_unique u r
    exact g

namespace Sample
open R5ZSelfPassBT (cap pairRow transfer pay old movedBody middle upper fit_old body_shift low_end low_step
  low_flag low_both guard_both)
set_option maxRecDepth 16000

theorem check : Gate 2 pairRow [transfer,pay 3] [pay 2] := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · change Fit 3 movedBody
    rw [←body_shift]
    exact (fit_shift (d:=1) (show 1 ≤ 2 by decide)).mpr fit_old
  · intro P c T e p f
    change [pay 2] = _ at e
    cases P with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      have : 2 = p := Option.some.inj f
      intro B a H m q E y
      rw [List.length_nil];omega
    | cons a P => simp at e
  · intro c R h _
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    exact le_rfl
  · intro V W h gone c R e _
    have v : V = [pay 3] := gone
    have l := congrArg List.length h
    rw [PhysBT.shift_cols,e,v] at l
    simp at l
  decide +kernel

theorem inspect : Checked [] R5ZSelfPassBT.T.cols := by
  have root : R5ZSelfPassBT.NoFlag [] [] := by rintro ⟨v,_,g⟩;contradiction
  have off : R5ZSelfPassBT.NoFlag [[]] cap := by
    rintro ⟨v,_,g⟩
    change lowGate (priceRow 1 cap) (priceRow 0 []) = some v at g
    rw [cap,R5ZFullBTPair.low_first] at g;contradiction
  obtain ⟨v,f,u⟩ := low_step.2.resolve_left (fun t => t.1 ⟨_,low_flag⟩)
  exact .off root (.off off (.on f u check (.off low_end .nil)))

theorem physical : CanLow 0 [[]] middle.cols ∧ LowPost [] ([]::middle.cols) R5ZSelfPassBT.T.cols ∧
    TopTwo (rooted middle) ∧ Bounded [[]] middle.cols := by
  have w : R5ZSelfPacketBT.writeBT 4 R5ZSelfPacketBT.trees = some R5ZSelfPassBT.T :=
    R5ZSelfPacketBT.write_trees le_rfl
  obtain ⟨can,post⟩ := lowWrite (R:=middle.cols) w low_both.2 inspect.gates
  exact ⟨can,post,top_two (low_shallow low_both.2 (shallow w)),bounded guard_both.2⟩
end Sample

theorem no_updates (A : Stack) (b : Column) (D : Forest) : Remaining A b D [] := by
  constructor <;> simp

theorem Sample.prepared
    (f : R5ZStableProtectBT.Frame (rooted R5ZSelfPassBT.middle))
    (h : Ends (rooted R5ZSelfPassBT.middle))
    (s : ∀ k ∈ menu 0 R5ZSelfPassBT.middle,
      Surface (rooted R5ZSelfPassBT.middle) (R5ZFan.outer 0) k) :
    Prepared R5ZSelfPassBT.H R5ZSelfPassBT.T := by
  have w : R5ZSelfPacketBT.writeBT 4 R5ZSelfPacketBT.trees = some R5ZSelfPassBT.T :=
    R5ZSelfPacketBT.write_trees le_rfl
  have ord : Orders R5ZSelfPassBT.T := fun _ _ _ tr _ g _ u =>
    (inspect.gates _ _ _ tr _ g _ u).toOrderTest
  exact prepare (D:=R5ZSelfPassBT.middle) (K:=R5ZSelfPassBT.upper) w ord R5ZSelfPassBT.low_both.2
    R5ZSelfPassBT.outer.run ⟨f,h,s,no_updates _ _ _⟩ R5ZSelfPassBT.guard_both.2
    (by rw [R5ZSelfPassBT.decoded];exact R5ZSelfPassBT.highest_back.1)

namespace Bad

theorem orders : Orders table := by
  apply BareFirst.orders
  simp [BareFirst,table,forest,Tree.cols,rows,Bare.bar,List.replicate_succ]

theorem fails : R5ZSelfPacketBT.writeBT 2 packet = some table ∧
    R5ZSelfPacketBT.readBT table = some packet ∧ R5ZFrontBTReturn.ChargedRows packet ∧
    R5ZStableProtectBT.Deflate table (decodeHead head) ∧ Orders table ∧
    (∀ codec m, Layout head codec m packet 1 table.cols.tail) ∧ ¬ Prepared head table :=
  ⟨write,read,charges,deflate,orders,fun _ _ => .rows (R5ZFrontBTReturn.read_rows read)
    (fun _ _ v h => .flat h (by omega)),impossible⟩
end Bad
end R5ZFrontPrepare
