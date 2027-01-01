import R5ZFrontBTGate

/-! 退冠表的原生性是取得真实资格的充要条件；把外根两种低额单列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTGate
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT
open R5ZZoneBTRun (RealHead supportLeaves support_exact)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZStableBT (decodeHead)
open R5ZHeadWF (bFace yFace)
open R5ZTipDepth (Machine limit)
open Weak (Word)
variable {H E : Forest}

theorem real_iff (s : Shape H) (t : Tagged Codec.forests (supportLeaves H)) :
    RealHead H ↔ Native (decodeHead H) := by
  constructor
  · intro a
    apply R5ZStableBT.decode_native a (R5ZStableBT.stable_iff.mp s.literal)
    rw [support_exact] at t;exact t
  rintro ⟨x,e⟩
  have k := s.strong
  rw [e] at k
  have g := R5ZRaiseImageBT.real k
  rw [←e] at g
  change RealHead (R5ZStableBT.encodeHead (decodeHead H)) at g
  rwa [(original s).2.2] at g

/-- 实际上升询问所要求的完整后缀界。 -/
def Returns (E : Forest) (select : ℕ → List Key → Prop) :=
  ∀ {c o : ColAddr} {k p : ℕ}, IsUpward E c k p → InLevel c k p →
    Along E c k p → c.resolve 0 p = some o → select p (query E c k) →
    suffix E c k ≤ shift p (c.num 0-p) (suffix E o (pos (row E o) (query E c k)))

def Low (p : ℕ) (Q : List Key) := p = 0 ∧ (Q = [Tree.empty] ∨ Q = two)

def Deferred (H : Forest) := Returns (decodeHead H) Low

structure Provisional (H : Forest) : Prop extends Shape H where
  legal : InL (decodeHead H)
  checked : Returns (decodeHead H) (fun p Q => ¬ Low p Q)

theorem returns_iff (s : Provisional H) :
    R5ZBTMaterial.Ordered (decodeHead H) ↔ Deferred H := by
  refine ⟨fun a _ _ _ _ i l b r _ => a i l b r,?_⟩
  intro d c o k p i l b r
  by_cases q : Low p (query (decodeHead H) c k)
  · exact d i l b r q
  exact s.checked i l b r q

/-- 共尾截界与同出口检查分开，二者在比较阶段均不需要。 -/
def Window (H : Forest) := decodeHead H < R5ZRaisedBT.limitAt (mu (decodeHead H)+1)

theorem permit_iff (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H)) :
    RealHead H ↔ Deferred H ∧ Window H := by
  rw [real_iff s.toShape t,←R5ZPaste.check_iff,←R5ZRaisedBT.local_iff,R5ZRaisedBT.Local,
    returns_iff s,and_iff_right s.legal];rfl

theorem finish {V : Word → Prop} {P : Machine Word Forest} {x : Word}
    (j : Frontier.First (yRun.Level yFace 0) V x) (s : Provisional H)
    (run : Frontier.Trial yRun bRun P V x H) (u : Tracks yFace bFace x H)
    (h : ∀ z, V z → ∀ y, limit yRun bRun P z = some y → y < H) :
    Frontier.Candidate yRun bRun yFace bFace P V x H ↔ Deferred H ∧ Window H := by
  have t := (R5ZTipTails.move_indices Codec.words_ok Codec.forests_ok j.live.fin.2 u).1
  exact ⟨fun c => (permit_iff s t).mp c.real,fun v => ⟨run,(permit_iff s t).mpr v,u,h⟩⟩
end R5ZFrontBTGate
