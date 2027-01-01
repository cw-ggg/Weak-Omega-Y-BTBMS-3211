import R5ZSelfReadY
import R5ZFrontBTReturnPacket
import R5ZFrontBTReturnNames

/-! 沿真实写入。每个奇头确有付款时，逐槽回删不会保留一个孤立双裸主列。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT
open R5ZStableCrownBT (Prune)
open R5ZFullTowerPacket (StackRun)
open R5ZTipStruct (Tip Packet)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Weak (Word)
variable {z p u n : ℕ} {R S : Stack} {a b c : Column} {F H : Forest} {path : List ℕ} {ts : List TreeB}

theorem pruned (v : Prune p H a b) : b ⊆ a := by
  induction v with
  | stop => exact List.Subset.refl _
  | pop _ _ ih => exact fun _ m => List.mem_append.mpr (.inl (ih m))

theorem prune_nil (v : Prune p Tree.empty a b) : a = b := by
  cases v with
  | stop => rfl
  | pop h _ => exact (h.2.not_ge (empty_le_D3 _)).elim

theorem stacked (h : StackRun a b c) : c ⊆ a ++ b ∧
    ((∀ e ∈ c, e.2 = Tree.empty) → a ++ b = c) := by
  induction h with
  | nil => rw [List.append_nil];exact ⟨List.Subset.refl _,fun _ => rfl⟩
  | @cons a b c e t v _ ih =>
    rw [List.append_assoc,List.singleton_append] at ih
    refine ⟨fun _ m => List.mem_append.mpr ((List.mem_append.mp (ih.1 m)).imp_left (fun k => pruned v k)),?_⟩
    intro q
    have eq := ih.2 q
    rw [←eq] at q
    have en := q e (by simp)
    rw [en] at v;rw [prune_nil v,eq]

/-- 只递入主列的高低孩子。价格包由物理 pack 的结果单独限制。 -/
inductive ChargedRows {A : Type} : List (R5ZTipStruct.Tree A) → Prop where
  | nil : ChargedRows []
  | cons {j : ℕ} {fees : List (ℕ × Packet A)} {h l s : List (R5ZTipStruct.Tree A)} {x : A} :
      fees ≠ [] → ChargedRows h → ChargedRows l → ChargedRows s →
      ChargedRows (.mk (.odd j fees h) (.mk l x)::s)

theorem writes_rows (w : R5ZSelfPacketBT.Writes z u path ts R) (k : ChargedRows ts) :
    PaidRows FlatFee z R := by
  induction w with
  | nil => exact .nil _ _
  | @node z u p j path c H L S r raw hs ls us _ fee stack _ _ _ hi lo rest =>
    cases k with
    | cons ne a b d =>
      obtain ⟨l,g⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp fee)
      have tail := ((hi a).append (lo b)).append (rest d)
      intro P C T q
      cases P with
      | nil =>
        obtain ⟨rfl,eq⟩ := List.cons.inj q
        refine ⟨?_,?_⟩
        · rintro i j rfl
          have e := (stacked stack).2 (by simp [duo])
          have t := congrArg List.length e
          simp only [R5ZSelfPacketBT.seed,duo,List.length_append,List.length_cons,List.length_nil] at t
          exact ne (List.length_eq_zero_iff.mp (by omega))
        intro i F m y
        rcases List.mem_append.mp ((stacked stack).1 m) with v|v
        · simp [R5ZSelfPacketBT.seed,y] at v
        obtain ⟨q,t,e⟩ := List.mem_iff_getElem.mp v
        have h := pack_flat (g q (by omega) t)
        rw [List.get_eq_getElem,e] at h;exact h
      | cons a P =>
        obtain ⟨rfl,eq⟩ := List.cons.inj q
        rw [show z+(c::P).length = z+1+P.length by simp;omega]
        exact tail _ _ _ eq

theorem wrote_rows (h : R5ZSelfPacketBT.writeBT n ts = some F) (k : ChargedRows ts) :
    PaidRows FlatFee 1 F.cols.tail := by
  obtain ⟨⟨_,rfl,w⟩,_⟩ := R5ZSelfPacketBT.writeBT_spec.mp h
  exact writes_rows w k

open R5ZTipStruct (stage batch unbatch tipStep crossStep changeStep Pass)

theorem charged_move {xs : List (R5ZTipStruct.Tree Word)} {log : Log} (k : ChargedRows xs)
    (a : R5ZTipStruct.Codec Word) (b : R5ZTipStruct.Codec Forest) (f : Pass Word Forest) (m : ℕ)
    (h : batch (stage a b f m n).cross xs = some (log,ts)) : ChargedRows ts := by
  induction k generalizing log ts n with
  | nil => rw [R5ZTipStruct.batch_nil] at h;cases h;exact .nil
  | @cons j fees hi lo s x ne _ _ _ ih il is =>
    obtain ⟨l,r,y,ys,e,g,rfl,rfl⟩ := unbatch h
    have rest := is g
    cases n with
    | zero => contradiction
    | succ n =>
      change crossStep (stage a b f m n) (.mk (.odd j fees hi) (.mk lo x)) = _ at e
      obtain ⟨⟨_,t⟩,g₁,u⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨_,_⟩,g₂,u⟩ := Option.map_eq_some_iff.mp u
      obtain ⟨⟨_,_⟩,g₃,v⟩ := Option.map_eq_some_iff.mp g₂
      cases v;cases u
      cases n with
      | zero => contradiction
      | succ n =>
        let stage' := stage a b f m n
        change tipStep a b f m stage' (.odd j fees hi) = _ at g₁
        change changeStep f stage' (.mk lo x) = _ at g₃
        obtain ⟨⟨_,charges⟩,paid,h₁⟩ := Option.bind_eq_some_iff.mp g₁
        obtain ⟨⟨_,_⟩,h₂,e₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨⟨_,_⟩,high,e₂⟩ := Option.map_eq_some_iff.mp h₂
        cases e₂;cases e₁
        obtain ⟨⟨_,_⟩,low,k₁⟩ := Option.bind_eq_some_iff.mp g₃
        obtain ⟨⟨_,_⟩,k₂,e₃⟩ := Option.map_eq_some_iff.mp k₁
        obtain ⟨_,_,e₄⟩ := Option.map_eq_some_iff.mp k₂
        cases e₄;cases e₃
        refine .cons ?_ (ih high) (il low) rest
        obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil ne
        obtain ⟨_,_,_,_,_,_,_,rfl⟩ := unbatch paid
        simp

theorem Logged.charged {P : R5ZTipDepth.Machine Word Forest} {x : Word} {xs : Frontier.Trees Word} {log : Log}
    (g : Logged P x xs ts log) (k : ChargedRows xs) : ChargedRows ts :=
  charged_move k P.src P.dst (Frontier.callback yRun bRun P) (R5ZTipStruct.fresh (P.src.headLeaves x))
    (n:=P.fuel x xs) g

/-- 一处低接、两处高孩子，实际 Y 读包、换算和 BT 写入。 -/
theorem paid_example (r : Word → Option Forest) :
    R5ZSelfReadY.read R5ZSelfReadY.w = some R5ZSelfReadY.forestY ∧
    R5ZTipStruct.resolveTrees R5ZStableScanY.yCodec R5ZStableScanY.bCodec (R5ZStableScanY.go r)
      R5ZSelfReadY.w 11 R5ZSelfReadY.forestY = some ([],R5ZSelfReadY.forestB) ∧
    R5ZSelfPacketBT.writeBT 4 R5ZSelfReadY.forestB = some R5ZSelfPacketBT.table ∧
    ∀ X, At 1 (tail R5ZSelfPacketBT.table) X → X = Tree.empty := by
  have e := (R5ZSelfReadY.swap r (fun _ => none)).1
  have k : ChargedRows R5ZSelfReadY.forestY :=
    .cons (by simp) (.cons (by simp) .nil (.cons (by simp) (.cons (by simp) .nil .nil .nil) .nil .nil) .nil) .nil .nil
  have y := charged_move k R5ZStableScanY.yCodec R5ZStableScanY.bCodec (R5ZStableScanY.go r)
    (R5ZTipStruct.fresh (R5ZStableScanY.yCodec.headLeaves R5ZSelfReadY.w)) (n:=11) e
  have w := R5ZSelfPacketBT.write_trees le_rfl
  exact ⟨R5ZSelfReadY.actual,e,w,fun _ x => flat_table (wrote_rows w y) x⟩
end R5ZFrontBTReturn
