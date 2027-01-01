import R5ZChainArmsPath

/-! 所有二重落点的末峰严格回到首标记，第三次复制宽度为 1+2n+m。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open R5ZChain R5ZChain.HZY R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (child rho)
open OneY.Normalization (push)
noncomputable section
variable {V U : Table} {x a i j n m : ℕ} {h : Addr}

abbrev point (n m : ℕ) := child (arm n) m
abbrev locX (n m : ℕ) := 5+n*2+m

theorem width (n m : ℕ) : (R5Series.board (point n m)).n = locX n m + 1 := by
  rw [point,R5Series.native _ (by rw [arm_size];omega) (tip n),term_n,border,
    show 6+n*2-(5+n*2)=1 by omega,mul_one,locX];omega

/-- 旧根有且只有从 4 到它的一条最高要求。缝的右段因已降峰而严格较低。 -/
theorem renew (q : V.Peak x (hi 0) a) (u : 4 < a) (r : V.Peak a (hi 0) 4)
    (n : ℕ) : (term q (n+1)).Peak (border x a n) (hi 0) 4 := by
  let t := R5Series.tiles q (n+1)
  have sn := t.block n (Nat.le_succ _)
  have w : border x a n < border x a (n+1) := border_strict q.left (Nat.lt_succ_self n)
  have old {g i} (l : i < a) : term q (n+1) g i (border x a n) ↔ V g i a := by
    rw [term,take_bit,and_iff_right w,sn.late (Nat.lt_succ_self x) q.left.le l,q.left_iff l]
  refine ⟨(old u).mpr r.bit,?_⟩
  intro g i p
  rcases lt_or_ge i a with l|l
  · exact r.high ((old l).mp p)
  have z := (take_bit.mp p).2
  rw [border,← push_right q.left.le] at z
  obtain ⟨k,b,o⟩ := Span.push_range q.left (Table.lt z)
  have c : a ≤ k := by
    by_contra! f
    exact (l.trans o.cap).not_gt ((push_left f).trans_lt f)
  obtain ⟨_,d,e,y⟩ := sn.back (Nat.lt_succ_self x) b o z
  have f := shiftMono a (n*(x-a)) ((q.right_iff c).mp e).2
  rw [map_left (valid q.bit) (show (hi 0).size ≤ a from u)] at f
  exact ⟨y.trans f.le,fun eq => ((y.trans_lt f).ne eq).elim⟩

theorem base_peak (n : ℕ) : (R5Series.board (arm n)).Peak (5+n*2) (hi 0) 4 := by
  have p : (R5Series.board (branch 0 0)).Peak 5 (hi 0) 4 := by
    have r : (T 0).Peak 5 (hi 0) 4 := ⟨(fifth _).edge,fun e => ⟨(fifth _).bound e,
      fun _ => Nat.le_of_lt_succ (Table.lt e)⟩⟩
    rw [R5Series.board,R5ZChain.board,tilesAt,term_zero]
    exact r.transport (take_same _ _ (by decide : 5 < 8)).symm
  rw [arm,R5Series.native _ root.1 root.2]
  cases n with
  | zero => exact p.transport (term_pre _ _ (by decide : 5 < 7)).symm
  | succ n =>
    rw [show 5+(n+1)*2 = border 7 5 n by rw [border,Nat.succ_mul];omega]
    exact renew root.2 (by decide) p n

theorem third_peak (n m : ℕ) : (R5Series.board (point n m)).Peak (locX n m) (hi 0) 4 := by
  rw [point,R5Series.native _ (by rw [arm_size];omega) (tip n)]
  cases m with
  | zero => exact (base_peak n).transport (term_pre _ _ (by omega : 5+n*2 < 6+n*2)).symm
  | succ m =>
    rw [show locX n (m+1) = border (6+n*2) (5+n*2) m by
      rw [locX,border,show 6+n*2-(5+n*2)=1 by omega,mul_one];omega]
    exact renew (tip n) (by omega) (base_peak n) m
end
end R5ZChainArms
