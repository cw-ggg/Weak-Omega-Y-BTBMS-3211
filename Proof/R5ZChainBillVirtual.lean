import R5ZChainBillShift

/-! 第 n 道缝可改写成一个新的第一道缝，旧份合起来就是新峰删尾的表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open OneY.Normalization (push)
variable {T V : Table} {p d x i r n : ℕ} {h : Addr}

theorem virtual_term (q : T.Peak p h r) (v : Virtual q V) (n : ℕ) :
    term v.peak n = term q (n+1) := by
  have t := v.shift (tiles v.peak n)
  rw [term, v.border_eq]
  exact term_eq q t (by rw [size_out,v.border_eq];omega)

theorem renew (q : T.Peak p (bare r 1) r) : ∃ V : Table, ∃ b : V.Peak (p+(p-r)) (bare p 1) p,
    V.n = p+(p-r)+1 ∧ ∀ n, term b n = term q (n+1) := by
  obtain ⟨V,v,_⟩ := q.virtual_exists
  refine ⟨V,?_⟩
  have a : ∃ b : V.Peak (push r (p-r) p) ((bare r 1).map (push r (p-r))) (push r (p-r) r),
      V.n = push r (p-r) p+1 ∧ ∀ n, term b n = term q (n+1) := ⟨_,v.last,virtual_term q v⟩
  rw [push_right q.left.le] at a
  simpa only [bare,Addr.map,push_at,Nat.add_sub_of_le q.left.le] using a

theorem at_copy (q : T.Peak p (bare r 1) r) (w : T.n = p+1) (n : ℕ) :
    ∃ V : Table, ∃ b : V.Peak (border p r n) (bare (rootAt r p n) 1) (rootAt r p n),
      V.n = border p r n+1 ∧ ∀ m, term b m = term q (n+m) := by
  induction n with
  | zero =>
    simp only [border,rootAt,zero_mul,add_zero,zero_add]
    exact ⟨T,q,w,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨U,e,_,k⟩ := ih
    have t := renew e
    have m : border p r n + (border p r n - rootAt r p n) = border p r (n+1) := by
      rw [border,border,rootAt,Nat.succ_mul];omega
    rw [m] at t
    obtain ⟨V,b,y,h⟩ := t
    rw [next_root q.left]
    refine ⟨V,b,y,fun t => ?_⟩
    rw [h,k,show n+(t+1) = n+1+t by omega]

theorem seam (q : T.Peak p (bare r 1) r) (w : T.n = p+1) (n : ℕ) :
    ∃ V : Table, ∃ b : V.Peak (border p r n) (bare (rootAt r p n) 1) (rootAt r p n),
      V.take (border p r n) = term q n ∧
        b.down = (term q (n+1)).take (border p r n+1) := by
  obtain ⟨V,b,_,h⟩ := at_copy q w n
  refine ⟨V,b,by rw [← term_zero b,h,add_zero],?_⟩
  rw [← h 1];exact (take_eq (R5ZChainArms.down_same b) (R5ZChainArms.down_size b) b.down_n).symm
end R5ZChainBill
