import R5SeriesTwin

/-! 末 5 的一步恰好在高位入口后添任意多个 4。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open OmegaY.PTO (child b rho)
open R5PointWeak (y)
open R5PointWeak.Seam (entry ext_values ext_zero)
noncomputable section
variable {K n i j : ℕ} {h : Addr}

def five (K : ℕ) := R5PointWeak.Seam.ext (show 1 ≤ K+1 by omega)
  (t:=5) ⟨by decide,by omega⟩

theorem five_val (K : ℕ) : (five K).val.val = R5PointWeak.X (K+3) 5 := ext_values _ _

theorem five_size (K : ℕ) : (board (five K)).n = 6 := by rw [board,code_n,len,five_val];rfl

theorem five_peak (K : ℕ) : (board (five K)).Peak 5 G 4 := by
  let s := (child (y (K+1)) 1).val
  have e : s.val = [1,K+3,2,K+3+2] := R5PointWeak.Seam.first (by omega : 1 ≤ K+1)
  have w : len s = 4 := by simp [len,e]
  have u : 0 < len s := by omega
  have v : 0 < len (snoc s u 3) := by simp
  have a : snoc s u 3 = (entry (K+1)).val := by
    apply Subtype.ext
    rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1)]
    change s.val ++ [4] = _; rw [e]; rfl
  have t : code (snoc s u 3) G 0 (len s) := by
    rw [a,w]
    have q : Attached (beginAt (K+1)) 0 2 := by
      rw [begin_eq (by omega : 1 ≤ K+1)];exact (y_attached (by omega : 1 ≤ K+1) _).take _
    exact (q le_rfl (by decide : 0 < 2) (by decide : 2 ≤ 4) (by rw [begin_n (by omega : 1 ≤ K+1)];decide)).mpr ⟨rfl,rfl⟩
  have p := twin_peak u _ v t
  have f : snoc (snoc s u 3) v (3+1) = (five K).val := by
    apply Subtype.ext;rw [five_val]
    change s.val ++ [4] ++ [5] = _;rw [e];rfl
  rw [f,snoc_len,w] at p
  exact p

def wrow (K n : ℕ) := child (five K) n

theorem wrow_eq (K n : ℕ) : board (wrow K n) = term (five_peak K) n :=
  native _ (five_size K) (five_peak K) n

theorem wrow_n (K n : ℕ) : (board (wrow K n)).n = 5+n := by
  rw [wrow_eq,term_n,border];simp

theorem wrow_zero (K : ℕ) : wrow K 0 = entry (K+1) := ext_zero _ _

theorem wrow_head (K n : ℕ) : (board (wrow K (n+1))).take (5+n) = board (wrow K n) := by
  rw [wrow_eq,wrow_eq,← show border 5 4 n = 5+n by simp [border]]
  exact term_head _ _

theorem wrow_start (K n : ℕ) : (board (wrow K n)).take 5 = beginAt (K+1) := by
  induction n with
  | zero => rw [wrow_zero]; exact take_long (begin_n (by omega : 1 ≤ K+1)).le
  | succ n ih => rw [← ih,← wrow_head K n,take_take _ (by omega)]

theorem wrow_same (K n : ℕ) : Same (board (wrow K n)) (beginAt (K+1)) 5 :=
  (take_same _ _).symm.trans (by rw [wrow_start]; exact Table.Same.refl _ _)

theorem repeated (u : 4 ≤ j) (y : j < 5+n) :
    Twin (beginAt (K+1)) (board (wrow K n)) 4 j := by
  refine ⟨((wrow_same K n).symm.restrict (by decide)),?_⟩
  intro g i
  rcases u.eq_or_lt with rfl|u
  · exact (wrow_same K n).symm (Nat.lt_succ_self _)
  rw [wrow_eq]
  let p := five_peak K
  have v : j < border 5 4 n := by simpa [border] using y
  rw [term,take_bit,and_iff_right v]
  have b := (tiles p n).block (j-5) (by omega)
  have eq : OneY.Normalization.push 4 ((j-5)*(5-4)) 5 = j := by
    rw [push_right (by decide)];omega
  have m : Same p.down (beginAt (K+1)) 5 := by
    have t := wrow_same K 0
    rw [wrow_eq] at t
    exact (p.down_same.trans (term_pre p 0).symm).trans t
  rw [← eq]
  rcases lt_or_ge i 4 with t|t
  · exact ((b.early (Nat.lt_succ_self 5) t).trans
      ((p.left_iff t).trans ((p.down_same.symm.trans m) (Nat.lt_succ_self 4)))).symm
  apply iff_of_false (fun r => t.not_gt (lt r))
  intro z
  obtain ⟨a,s,o⟩ := Span.push_range (by decide : 4 < 5) (lt z)
  obtain ⟨_,h,w,_⟩ := b.back (Nat.lt_succ_self 5) s o z
  have l : 4 ≤ a := le_of_not_gt fun v => (t.trans o.cap).not_gt ((push_left v).trans_lt v)
  exact ((p.right_iff l).mp w).2.not_ge (minG ((p.right_iff l).mp w).1)


theorem wrow_len (K n : ℕ) : len (wrow K n).val = 5+n := (code_n _).symm.trans (wrow_n K n)

theorem wrow_more (K n : ℕ) : (wrow K (n+1)).val.val = (wrow K n).val.val ++ [4] := by
  let s := (child (y (K+1)) 1).val
  have x : s.val = [1,K+3,2,K+3+2] := R5PointWeak.Seam.first (by omega : 1 ≤ K+1)
  have w : len s = 4 := by simp [len,x]
  have u : 0 < len s := by omega
  have a : snoc s u 3 = (entry (K+1)).val := by
    apply Subtype.ext
    rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1)]
    change s.val ++ [4] = _; rw [x]; rfl
  have v : 0 < len (wrow K n).val := by rw [wrow_len];omega
  have e : (board (wrow K (n+1))).Same (board (wrow K n)) (len (wrow K n).val) := by
    rw [wrow_len,← wrow_head K n];exact (take_same _ _).symm
  obtain ⟨m,b⟩ := snoc_repr (code_order _) v (by rw [code_n,wrow_len K (n+1),wrow_len];omega) e
  have j : Twin (code (snoc s u 3)) (code (snoc (wrow K n).val v m)) (len s) (len (wrow K n).val) := by
    rw [a,w,wrow_len,← b]
    exact repeated (by omega) (by omega)
  obtain rfl := twin_last u v (by rw [w,wrow_len];omega) _ _ j
  rw [code_injective b]; rfl

theorem wrow_val (K n : ℕ) : (wrow K n).val.val = R5PointWeak.A (K+3) ++ List.replicate n 4 := by
  induction n with
  | zero => rw [wrow_zero,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1)];rfl
  | succ n ih => rw [wrow_more,ih,List.replicate_succ',List.append_assoc]

end
end R5Series
