import R5ZFeeObserved
/-! 真实升一片与星号片。按四种实结算递推，私段后可向首低接转交。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A B : Table} {x q d i j t : ℕ} {g h H P G : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus plus' : ℕ → Prop} {s s' : ℕ → Material γ β ν}
  {stop stop' : ℕ → ℕ} {C D : Cash (Packet γ β ν)}

theorem PiecesAt.apply_book (u : PiecesAt A B q d g plus plus' s s' stop stop')
    (w : Window A B q d g) (r : Still A B q d) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (cash : CashMoves A q d plus (PacketMap.packet q d) C D) :
    Observed A B q d (PacketMap.packet q d) (book A (sheet plus s) C) (book B (sheet plus' s') D)
      stop stop' := by
  obtain ⟨read,p⟩ := u.pricing w r a b .sky
  have v : Pricing A B q d g (book A (sheet plus s) C) (book B (sheet plus' s') D)
      (PacketMap.packet q d) read := ⟨w,a,b,p.localFee,p.accept,p.order,p.current⟩
  exact book_observed v cash u.cuts

theorem book_trial {word : Expr} (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g) :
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
        CashMoves (code u) q d plus (PacketMap.packet q d) C D →
        Observed (code u) (code v) q d (PacketMap.packet q d)
          (book (code u) (sheet plus s) C) (book (code v) (sheet plus' s') D) stop stop' := by
  obtain ⟨u,n,a,e,l,H,p,t⟩ := raise_word first
  obtain ⟨V,k,m⟩ := p.virtual_exists
  obtain ⟨v,rfl⟩ := (m (code_order u)).represent
  have w := window_of_first first (code_order word) top k t (code_order v)
  have b : (code v).n = q+d+d+1 := by simpa only [Nat.add_sub_cancel_left] using k.width
  have c : (code u).n = q+d+1 := by
    have o := Table.bound top.bit
    rw [code_n] at o ⊢
    change q+d < word.val.length at o
    change u.val.length = _
    rw [e,List.length_append,List.length_singleton,List.length_take];omega
  obtain ⟨y,z⟩ := target_payment first (code_order _) k t top.bit
  exact ⟨u,v,n,a,e,l,l.copy w.slide (by omega),c,b,w,still_of_virtual k,source_payment p t top.bit,y,z,
    fun _ _ _ _ _ _ _ _ h => h.apply_book w (still_of_virtual k) c b⟩
end
end R5Z.Failure.FeeStar
