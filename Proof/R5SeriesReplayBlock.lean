import R5SeriesRipple

/-! 每次复制均以配好的公开列起步，余下部分沿严格保序的列映射搬移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Grid
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open Layer (Points more)
noncomputable section
variable {A : Table} {e r x n a i j k d v u m z : ℕ} {h : Addr} {P Q : Points}
  {cs : List TBMS.Native.Column} {y : Cut}

theorem copies (t : Trace (A.take x) cs P) (site : P a u) (l : 2 < a) (c : Cross A 2 1)
    (p : A.Peak x h a) (s : Stamp p.down x r m) (low : P r v) (high : P m z)
    (f : repeatable cs u (dbl v z) y) (n : ℕ) :
    ∃ R, Trace (term p n) (code (child y n)).columns R ∧ (∀ {i k}, P i k → R i k) ∧
      (∀ {i k}, R i k → i < a → P i k) := by
  have q := (t.info site).2.1
  induction n with
  | zero => rw [f.1,term_zero];exact ⟨P,t,fun u => u,fun u _ => u⟩
  | succ n ih =>
    obtain ⟨R,g,u0,v0⟩ := ih
    have b := p.left
    have uw : x < border x a (n+1) := by rw [border,Nat.succ_mul];omega
    have c0 := c.next p l.le (n+1)
    have base : Trace ((term p (n+1)).take (a+(x-a)+1)) (cs ++ [dbl v z]) (more P x cs.length) := by
      rw [Nat.add_sub_of_le b.le]
      refine Trace.mark (by rw [take_n,term_n];omega) (c0.take _) ?_ ?_ low high
      · rw [take_take _ (by omega),term_cut _ _ le_rfl];exact t
      exact s.same (fun {_ _} => (((tiles p _).start (Nat.lt_succ_self _)).symm.trans
        ((take_same _ _).symm uw)).trans ((take_same _ _).symm (Nat.lt_succ_self _)))
    rw [f.2]
    obtain ⟨S,r',r1,r2,_⟩ := g.rebuild (u0 site) c0 (roll p l n) (j:=cs.length-u) base
      (by rw [List.length_append];simp;omega) (fun y t => .inl (v0 y t)) (.inr ⟨by omega,by omega⟩)
    refine ⟨S,r',fun y => r1 (.inl y),?_⟩
    intro i k t h
    exact (r2 t h).resolve_right (fun e => by omega)

theorem Trace.expose (t : Trace (A.take x) cs P) (site : P a u) (l : 2 < a) (c : Cross A 2 1)
    (p : A.Peak x G a) (f : (code y).columns = cs ++ [R5PointAnchor.bare (u+1)]) (n : ℕ) :
    ∃ R, Trace (term p n) (code (child y n)).columns R := by
  obtain ⟨_,_,r,m,v,z,k,low,high,w,z1,z2⟩ := ((t.info site).2.2).resolve_left (fun r => l.ne' r.1)
  have k0 := k.same (B:=A) (take_same _ _ p.left)
  obtain ⟨_,g,_⟩ := copies t site l c p (k0.pop p) low high (bare_repetition f w z1 z2) n
  exact ⟨_,g⟩

theorem Trace.repeat (t : Trace (A.take x) cs P) (site : P a u) (l : 2 < a) (c : Cross A 2 1)
    (p : Stamp A x r a) (k : P r v) (f : (code y).columns = cs ++ [dbl v u]) (n : ℕ) :
    ∃ R, Trace (term p.peak n) (code (child y n)).columns R := by
  obtain ⟨_,_,i,m,j,z,q,_,high,w,_,z2⟩ := ((t.info site).2.2).resolve_left (fun r => l.ne' r.1)
  have q0 := q.same (B:=A) (take_same _ _ p.peak.left)
  obtain ⟨_,g,_⟩ := copies t site l c p.peak (p.reduce q0) k high (dbl_repetition f w z2) n
  exact ⟨_,g⟩

end
end R5Series.Grid
