import R5ZStableLineY
import R5ZTipOrderY

/-! 原生 1 号根的低价、偶孩子及两级第一差。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZFrontWeakOrder
open R5ZStableScanY R5ZStableLineY R5ZTipOrder
open R5ZTipOrder.Y (weak)
open R5ZTipStruct (Tip Packet Tree)

/-- 零次根有 n 个偶孩子。正次根有 n 枚空私片。 -/
def node : ℕ → ℕ → YTree
  | 0,n => tree 0 0 (List.replicate n evenTree)
  | d+1,n => tree d (n+1)

theorem copies {X : Type} {R : X → X → Prop} {x : X} (ir : ¬ R x x) (i j : ℕ) :
    Same (· < ·) (List.Lex R) i j (List.replicate i x) (List.replicate j x) := by
  constructor
  · induction i generalizing j with
    | zero => cases j <;> simp [List.replicate_succ]
    | succ i ih =>
      cases j with
      | zero => simp
      | succ j => simp only [List.replicate_succ,lex_cons,First,ir,false_or,true_and,ih,Nat.succ_lt_succ_iff]
  exact ⟨fun h => h ▸ rfl,fun h => by simpa using congrArg List.length h⟩

theorem empty_ir : ¬ packets weak empty empty := by
  rw [empty,packet_eq];simp [First,forestLT]

theorem dual_ir : ¬ trees weak (.mk .dual empty) (.mk .dual empty) := by
  rw [tree_eq,First,tip_eq];simp [tie,empty_ir]

theorem even_def : evenTree = Tree.mk (.even two (R5ZTipCompress.YSide.encode [1,2,4]) []) empty := rfl

theorem even_ir : ¬ trees weak evenTree evenTree := by
  rw [even_def,tree_eq,First,tip_eq];simp only [tie,lt_self_iff_false,false_or,true_and,empty_ir,or_false]
  rintro ⟨u,v,p,q,h⟩
  exact h.ne (Option.some.inj (p.symm.trans q))

theorem price (d n e m : ℕ) :
    (packets weak (up (d,n)) (up (e,m)) ↔ d < e ∨ d = e ∧ n < m) ∧
    (up (d,n) = up (e,m) ↔ d = e ∧ n = m) := by
  have p := copies dual_ir d e
  have q := copies (lt_irrefl (1 : ℕ)) n m
  rw [up,up,packet_eq,Packet.mk.injEq]
  exact ⟨(p.pair q).1.symm,(p.pair q).2.symm⟩

theorem billed (d n e m : ℕ) :
    packets weak (up (d,n)) (up (e,m)) ↔ payment (d,n) < payment (e,m) := by
  rw [(price _ _ _ _).1,← order_exact,order,decide_eq_true_eq,Prod.Lex.lt_iff];rfl

theorem root (d n i e m j : ℕ) :
    (trees weak (tree d n (List.replicate i evenTree)) (tree e m (List.replicate j evenTree)) ↔
      (d < e ∨ d = e ∧ n < m) ∨ (d = e ∧ n = m) ∧ i < j) ∧
    (tree d n (List.replicate i evenTree) = tree e m (List.replicate j evenTree) ↔
      (d = e ∧ n = m) ∧ i = j) := by
  have charge_def (u v : YPacket) : R5ZTipOrder.fee (packets weak) (0,u) (0,v) ↔
      First (· < ·) (packets weak) (0 : ℕ) 0 u v := Iff.rfl
  have p := price d n e m
  have q := copies even_ir i j
  simp only [tree,tree_eq,First,tip_eq,tie,Tip.k,lt_self_iff_false,false_or,true_and,empty_ir,
    and_false,or_false,lex_cons,charge_def,Prod.mk.injEq,List.cons.injEq,Tree.mk.injEq,Tip.odd.injEq,
    and_true,p.1,p.2,← q.1,← q.2]
  simp

theorem node_order (d n e m : ℕ) :
    (trees weak (node d n) (node e m) ↔ d < e ∨ d = e ∧ n < m) ∧
    (node d n = node e m ↔ d = e ∧ n = m) := by
  cases d <;> cases e
  · simpa [node] using root 0 0 n 0 0 m
  · rename_i e
    have p := root 0 0 n e (m+1) 0
    simp only [List.replicate_zero] at p;rw [node,node,p.1,p.2];omega
  · rename_i d
    have p := root d (n+1) 0 0 0 m
    simp only [List.replicate_zero] at p;rw [node,node,p.1,p.2];omega
  rename_i d e
  have p := root d (n+1) 0 e (m+1) 0
  simp only [List.replicate_zero] at p;rw [node,node,p.1,p.2];simp
end R5ZFrontWeakOrder
