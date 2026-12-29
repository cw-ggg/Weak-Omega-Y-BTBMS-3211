import R5SeriesRowsSplice

/-! 每次复制均以配好的公开列起步，余下部分沿严格保序的列映射搬移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open Layer (Points more)
open Grid (roll repeatable)
noncomputable section
variable {A : Table} {e r x n a i j k d v u m z : ℕ} {h : Addr} {P Q : Points}
  {cs : List TBMS.Native.Column} {y : Cut}

variable {δ : Bool} {b : Family} {l0 : ℕ → ℕ}

theorem copies (t : Trace δ (A.take x) cs P) (site : P a u) (l : 2 < a) (c : Cross A 2 1)
    (p : A.Peak x h a) (s : Mark δ p.down x i l0 m b) (z : Lines A a i l0) (site2 : PointsTo P m b)
    (f : repeatable cs u (heads m b) y) (n : ℕ) :
    ∃ R, Trace δ (term p n) (code (child y n)).columns R ∧ (∀ {i k}, P i k → R i k) ∧
      (∀ {i k}, R i k → i < a → P i k) := by
  have q := (t.info site).2.1
  induction n with
  | zero => rw [f.1,term_zero];exact ⟨P,t,fun u => u,fun u _ => u⟩
  | succ n ih =>
    obtain ⟨R,g,u0,v0⟩ := ih
    have b0 := p.left
    have uw : x < border x a (n+1) := by rw [border,Nat.succ_mul];omega
    have c0 := c.next p l.le (n+1)
    have base : Trace δ ((term p (n+1)).take (a+(x-a)+1)) (cs ++ [heads m b]) (more P x cs.length) := by
      rw [Nat.add_sub_of_le b0.le]
      refine Trace.mark (n:=i) (f:=l0) (by rw [take_n,term_n];omega) (c0.take _) ?_ ?_ site2
      · rw [take_take _ (by omega),term_cut _ _ le_rfl];exact t
      exact s.same (fun {_ _} => (((tiles p _).start (Nat.lt_succ_self _)).symm.trans
        ((take_same _ _).symm uw)).trans ((take_same _ _).symm (Nat.lt_succ_self _)))
    rw [f.2]
    obtain ⟨S,r',r1,r2,_⟩ := g.rebuild (u0 site) c0 (roll p l n) (Clean.of_lines p z s.lines n) (j:=cs.length-u) base
      (by rw [List.length_append];simp;omega) (fun y t => .inl (v0 y t)) (.inr ⟨by omega,by omega⟩)
    refine ⟨S,r',fun y => r1 (.inl y),?_⟩
    intro i k t h
    exact (r2 t h).resolve_right (fun e => by omega)

theorem Trace.expose (t : Trace δ (A.take x) cs P) (site : P a u) (l : 2 < a) (c : Cross A 2 1)
    (p : A.Peak x G a) (f : (code y).columns = cs ++ [R5PointAnchor.bare (u+1)]) (n : ℕ) :
    ∃ R, Trace δ (term p n) (code (child y n)).columns R := by
  obtain ⟨_,_,i,k,m,v,q,ps,e,prior⟩ := ((t.info site).2.2).resolve_left (fun r => l.ne' r.1)
  have q0 := q.same (B:=A) (take_same _ _ p.left)
  have w := repeated (j:=0) (u:=fun _ => (a,u)) (y:=y) f e prior
  rw [max_eq_right (Nat.zero_le _)] at w
  have y0 : join (fun _ => (a,u)) v 0 = v := by funext i;simp [join]
  dsimp only at w
  rw [y0] at w
  obtain ⟨_,g,_⟩ := copies t site l c p (q0.pop p) q0.lines ps w n
  exact ⟨_,g⟩

theorem Trace.repeat (t : Trace δ (A.take x) cs P) (site : PointsTo P (j+1) b) (l : 2 < (b j).1)
    (c : Cross A 2 1) (p : Mark δ A x (j+1) l0 (j+1) b)
    (k : A.Peak x (Row (l0 j)) (b j).1) (f : (code y).columns = cs ++ [heads (j+1) b]) (n : ℕ) :
    ∃ R, Trace δ (term k n) (code (child y n)).columns R := by
  have a := site (Nat.lt_succ_self _)
  obtain ⟨_,_,i,h,m,v,q,ps,e,prior⟩ := ((t.info a).2.2).resolve_left (fun r => l.ne' r.1)
  have q0 := q.same (B:=A) (take_same _ _ k.left)
  have s : PointsTo P (max j m) (join b v j) := by
    intro i h
    unfold join;split
    · exact site (by omega)
    exact ps (by omega)
  obtain ⟨_,g,_⟩ := copies t a l c k (p.reduce k q0) q0.lines s (repeated f e prior) n
  exact ⟨_,g⟩

end
end R5Series.Rows
