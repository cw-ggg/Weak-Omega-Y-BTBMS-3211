import R5ZFeeCashFree
/-! 两试写片的饱和原单只需各自满足逐笔条件。普通结余、游标及隐项不要求续单移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {f : α → β} {read : β → List ℕ} {stop stop' : ℕ → ℕ}
    {M : Sheet α} {N : Sheet β} {C C' : Cash α} {D D' : Cash β}

omit [OrderBot α] [OrderBot β] in
theorem empty_moves (A : Table) (q d : ℕ) (plus : ℕ → Prop) (f : α → β) :
    CashMoves A q d plus f (emptyCash α) (emptyCash β) :=
  fun ⦃_ _⦄ _ _ _ _ => ⟨rfl,rfl⟩

theorem Observed.change (u : Observed A B q d f (book A M C) (book B N D) stop stop')
    (c : Admissible A M C) (c' : Admissible A M C') (e : Admissible B N D) (e' : Admissible B N D') :
    Observed A B q d f (book A M C') (book B N D') stop stop' := by
  have l := same_total c' c
  have r := same_total e' e
  refine ⟨?_,?_,?_,u.hidden,?_⟩
  · intro i b k
    rw [l,r];exact u.columns b k
  · rw [charged,charged,l,r];exact u.gross
  · rw [FeeStar.visible,FeeStar.visible,l,r];exact u.publicFees
  intro i b k H
  rw [(same_owed c' c i).later (ok:=(H ≤ ·)) (fun ⦃_ _⦄ t v => t.trans v),
      (same_owed e' e (i+d)).later (ok:=(H.map (push q d) ≤ ·)) (fun ⦃_ _⦄ t v => t.trans v)]
  exact u.readHigh b k H

theorem paid_observed (p : Pricing A B q d h (book A M C) (book B N D) f read)
    (c : Admissible A M C) (e : Admissible B N D) (k : Cuts q d M.plus N.plus stop stop') :
    Observed A B q d f (book A M C) (book B N D) stop stop' := by
  have p' : Pricing A B q d h (book A M (emptyCash α)) (book B N (emptyCash β)) f read :=
    ⟨p.copy,p.width,p.width',p.localFee,p.accept,p.order,p.current⟩
  exact (book_observed p' (empty_moves _ _ _ _ _) k).change (empty_ok _ _) c (empty_ok _ _) e
end
end R5Z.Fee

namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A B : Table} {x q d i j t : ℕ} {g h H P G : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus plus' : ℕ → Prop} {s s' : ℕ → Material γ β ν}
  {stop stop' : ℕ → ℕ} {C D : Cash (Packet γ β ν)}

theorem PiecesAt.apply_paid (u : PiecesAt A B q d g plus plus' s s' stop stop')
    (w : Window A B q d g) (r : Still A B q d) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (c : Admissible A (sheet plus s) C) (e : Admissible B (sheet plus' s') D) :
    Observed A B q d (PacketMap.packet q d) (book A (sheet plus s) C) (book B (sheet plus' s') D)
      stop stop' := by
  have k := u.apply_book w r a b (empty_moves _ _ _ _ (PacketMap.packet (γ:=γ) (β:=β) (ν:=ν) q d))
  exact k.change (empty_ok _ _) c (empty_ok _ _) e

theorem paid_trial {word : Expr} (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g) :
    let z := q+d
    ∃ (u v : Expr) (n : ℕ), word.val.take (z+1) = word.val.take z ++ [n+1] ∧
      u.val = word.val.take z ++ [n+2] ∧ Local (code u) q ∧ Local (code v) z ∧
      (code u).n = z+1 ∧ (code v).n = z+d+1 ∧ Window (code u) (code v) q d g ∧
      Still (code u) (code v) q d ∧
      body (code word) q < body (code u) q ∧ body (code v) z ≤ body (code word) z ∧
      (j < z → body (code v) z < body (code word) z) ∧
      ∀ (plus plus' : ℕ → Prop) (s s' : ℕ → Material γ β ν) (stop stop' : ℕ → ℕ)
          (C D : Cash (Packet γ β ν)),
        PiecesAt (code u) (code v) q d g plus plus' s s' stop stop' →
        Admissible (code u) (sheet plus s) C → Admissible (code v) (sheet plus' s') D →
        Observed (code u) (code v) q d (PacketMap.packet q d)
          (book (code u) (sheet plus s) C) (book (code v) (sheet plus' s') D) stop stop' := by
  obtain ⟨u,v,n,a,e,l,m,b,c,w,r,t,y,z,_⟩ := book_trial (γ:=γ) (β:=β) (ν:=ν) first top
  exact ⟨u,v,n,a,e,l,m,b,c,w,r,t,y,z,fun _ _ _ _ _ _ _ _ p => p.apply_paid w r b c⟩
end
end R5Z.Failure.FeeStar
