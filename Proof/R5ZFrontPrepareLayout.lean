import R5ZFrontPrepareSeed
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
open R5ZFrontBTReturn (duo stacked pack_flat)
open R5ZSelfPacketBT (Writes writeBT)
open R5ZStableInflate (Charges BPacket)
open R5ZFullTowerPacket (pack)
variable {u p i : ℕ} {path : List ℕ} {r : Charges} {out : List TreeB}
  {codec : R5ZTipStruct.Codec Forest} {m : ℕ}

/-- 空付款只允许出现在无孩子的主列。 -/
inductive Leaves : List TreeB → Prop where
  | nil : Leaves []
  | cons {j : ℕ} {fees : Charges} {hi lo s : List TreeB} {v : Forest} :
      (fees = [] → hi = [] ∧ lo = []) → Leaves hi → Leaves lo → Leaves s →
      Leaves (.mk (.odd j fees hi) (.mk lo v)::s)

def EarlyHead (z : ℕ) (R : Stack) := ∀ c T, R = c::T → Earlier z c

theorem EarlyHead.mono (h : EarlyHead x R) (l : x ≤ z) : EarlyHead z R :=
  fun _ _ e _ k => (h _ _ e _ k).trans_le l

theorem pack_parent {e : ℕ × Forest} {a : ℕ × BPacket} (h : pack z path a = some e) : e.1 ∈ path := by
  obtain ⟨j,ts,v⟩ := a
  simp only [pack,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,get,_,_,eq⟩ := h
  split_ifs at eq <;> cases eq <;> exact List.mem_of_getElem? get

theorem first (w : R5ZSelfPacketBT.Writes z u path ts R) (l : u < x) (k : ∀ j ∈ path, j < x)
    (t : EarlyHead x T) : EarlyHead x (R ++ T) := by
  cases w with
  | nil => exact t
  | node get pay stack _ _ _ =>
    intro a S e v g
    obtain ⟨rfl,_⟩ := List.cons.inj e
    rcases List.mem_append.mp ((stacked stack).1 g) with d|d
    · simp [R5ZSelfPacketBT.seed] at d
      rcases d with rfl|rfl
      · exact l
      exact k _ (List.mem_of_getElem? get)
    obtain ⟨len,s⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp pay)
    obtain ⟨i,q,rfl⟩ := List.mem_iff_getElem.mp d
    exact k _ (List.mem_of_mem_take (pack_parent (s i (by omega) q)))

theorem layout_append (w : R5ZSelfPacketBT.Writes z u path ts R) (a : Leaves ts) (l : u < z)
    (k : ∀ j ∈ path, j < z) (t : EarlyHead z T)
    (b : Layout H codec m out (z+R.length) T) : Layout H codec m out z (R ++ T) := by
  induction w generalizing T with
  | nil => exact b
  | @node z u p j path c Y N S r raw hs ls us get pay stack wh wl ws hi lo rest =>
    cases a with
    | cons leaf yh yn ys =>
      have act : ∀ i ∈ path.take (j+1), i < z := fun i v => k _ (List.mem_of_mem_take v)
      have prev := first ws l k t
      have lowPrev := first wl (Nat.lt_succ_self z) (fun i v => Nat.lt_succ_of_lt (act i v))
        (prev.mono (Nat.le_succ z))
      have tail : Layout H codec m out (z+1) (Y ++ (N ++ (S ++ T))) := by
        apply hi yh (Nat.lt_succ_self _) _ lowPrev
        · apply lo yn (by omega) (fun i v => (act i v).trans_le (by omega)) (prev.mono (by omega))
          rw [show z+1+Y.length+N.length = z+1+(Y ++ N).length by simp;omega]
          apply rest ys (by omega) (fun i v => (k i v).trans_le (by omega)) (t.mono (by omega))
          rw [show z+1+(Y ++ N).length+S.length = z+(c::((Y ++ N) ++ S)).length by simp;omega]
          exact b
        · intro i v
          rcases List.mem_append.mp v with q|q
          · exact Nat.lt_succ_of_lt (act i q)
          rw [List.mem_singleton.mp q];exact Nat.lt_succ_self _
      rw [List.cons_append,List.append_assoc,List.append_assoc]
      obtain ⟨len,s⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp pay)
      by_cases d : ∃ i j, c = duo i j
      · obtain ⟨i,j,rfl⟩ := d
        have e := congrArg List.length ((stacked stack).2 (by simp [R5ZFrontBTReturn.duo]))
        simp only [List.length_append,List.length_cons,List.length_nil,R5ZSelfPacketBT.seed,R5ZFrontBTReturn.duo] at e
        obtain ⟨rfl,rfl⟩ := leaf (List.length_eq_zero_iff.mp (by omega))
        cases wh;cases wl
        refine .stop ?_ tail
        intro c R h
        have early := prev c R h
        cases c with
        | nil => rfl
        | cons v c => exact decide_eq_false (early v List.mem_cons_self).not_ge
      refine .row (fun i j e => d ⟨i,j,e⟩) ?_ tail
      intro e g
      rcases List.mem_append.mp ((stacked stack).1 g) with q|q
      · simp [R5ZSelfPacketBT.seed] at q
        rcases q with rfl|rfl <;> exact .nil
      obtain ⟨i,idx,rfl⟩ := List.mem_iff_getElem.mp q
      exact .flat (pack_flat (s i (by omega) idx)) (Nat.zero_lt_succ _)

theorem layout (w : writeBT n ts = some J) (a : Leaves ts) : Layout H codec m out 1 J.cols.tail := by
  obtain ⟨⟨R,rfl,h⟩,_⟩ := R5ZSelfPacketBT.writeBT_spec.mp w
  have v := layout_append (H:=H) (codec:=codec) (m:=m) (out:=out) (T:=[]) h a (by decide)
    (by simp) (by simp [EarlyHead]) .nil
  rw [List.append_nil] at v
  exact v
end R5ZFrontPrepare
