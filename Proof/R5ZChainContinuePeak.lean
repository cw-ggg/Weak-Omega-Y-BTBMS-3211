import R5ZChainContinueGate

/-! 窗口内每个末峰要么可由单个内容秩支付，要么恰是 21 的高切。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5ZChainArms (down_size down_same renew)
open OmegaY.PTO (rho)
open Ordinal
variable {T V : Table} {a x i k j : ℕ} {s : List ℕ} {h : Addr}

structure Host (T : Table) (a : ℕ) : Prop where
  size : T.n = a+1
  bound : 7 ≤ a
  same : col T a = col source 7

theorem Host.peak (o : Host T a) : T.Peak a (R5ZChain.hi 0) 5 := by
  refine ⟨?_,?_⟩
  · change col T a _ _;rw [o.same];exact Zero.root.2.bit
  intro g i p
  change col T a g i at p;rw [o.same] at p
  exact Zero.root.2.high p

theorem Host.early (o : Host T a) (b : T h i a) : i < 7 := by
  change col T a h i at b;rw [o.same] at b;exact Table.lt b

theorem Host.succ (o : Host T a) : wt 7 T = Order.succ (wt 7 (T.take a)) :=
  wt_blank o.size o.bound (fun {_ _} l e => l.not_gt (o.early e))

theorem Window.split (w : Window 0 T) (l : 0 < wt 7 T) :
    (∃ a, Host T a) ∨ (∃ x h a, T.n = x+1 ∧ T.Peak x h a ∧ 7 ≤ a) := by
  obtain ⟨i,p⟩ := w
  obtain ⟨s,_,o,q,_⟩ := descend p
  rw [original] at o
  cases o with
  | empty b => exact ((wt_empty b.le).not_gt l).elim
  | @add T a s f m _ =>
    cases q;rename_i _ r c _
    obtain ⟨x,y⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.n ≠ 0)
    rcases (show a ≤ x by omega).eq_or_lt with rfl|d
    · exact .inl ⟨_,y,f,m⟩
    obtain ⟨h,j,u⟩ := c.control y d
    right;refine ⟨_,_,_,y,u,?_⟩
    rcases c.classify y d u with b|⟨_,b,_⟩ <;> omega

theorem Window.successor (w : Window 0 T) {α : Ordinal.{0}} (p : wt 7 T = Order.succ α) :
    ∃ a, Host T a ∧ wt 7 (T.take a) = α := by
  rcases w.split (by rw [p];exact zero_le.trans_lt (Order.lt_succ _)) with ⟨a,h⟩|⟨x,g,a,m,q,l⟩
  · exact ⟨a,h,Order.succ_injective (h.succ.symm.trans p)⟩
  have k : wt 7 T ≤ α := by
    rw [wt_limit q m l];apply Ordinal.iSup_le;intro n
    exact Order.lt_succ_iff.mp ((lt_wt (term_step q m l n)).trans_eq p)
  exact (k.not_gt (p.symm ▸ Order.lt_succ _)).elim

theorem Window.child (w : Window 0 T) (e : Edge 7 V T) : Window 0 V := by
  obtain ⟨i,p⟩ := w;exact ⟨i,p.head e⟩

theorem Host.down (o : Host T a) : wt 7 o.peak.down = wt 7 T := by
  have b : o.peak.down.take a = T.take a :=
    take_eq (o.peak.down_same.trans (take_same _ _).symm) (by rw [o.peak.down_n];omega)
      (by rw [take_n,o.size];omega)
  rw [wt_blank o.peak.down_n o.bound,o.succ,b]
  intro g i l m;exact l.not_gt (o.early ((o.peak.right_iff (by omega)).mp m).1)

theorem Host.marker (o : Host T a) (b : Base T) : o.peak.down.Peak a (R5ZChain.hi 0) 4 := by
  have p : source.Peak 5 (R5ZChain.hi 0) 4 := by
    have e := R5ZChainArms.base_peak 0
    rw [Zero.arm,R5Series.native _ Zero.root.1 Zero.root.2,term_zero] at e
    exact e.transport (take_same _ _ (by decide : 5 < 7))
  have r := renew o.peak (by decide) (p.transport (b.same (by decide : 5 < 8)).symm) 0
  rw [border,zero_mul,add_zero] at r
  exact r.transport (down_same o.peak (Nat.lt_succ_self _))
end R5ZChainContinue
