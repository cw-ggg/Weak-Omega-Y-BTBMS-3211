import R5SeriesFigureRaise

/-! 任意深的指数嵌套与两边同下标的原生展开相容。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
open Affine (num num_take)
open TBMSY.BTBMS.NER.Raw
noncomputable section
variable {K j i m n : ℕ} {x z t : Cut} {y u v : GeneratedExpr} {p q : Data}

variable {e i a : ℕ} {g : Addr} {C : Table}
theorem Vertical.transfer (b : Vertical K e C (board v) (board u))
    (w : (board v).n = i+1) (p : (board v).Peak i g a) (l : 2 ≤ a) (n : ℕ) :
    Vertical K e C (board (OmegaY.PTO.child v n)) (board (OmegaY.PTO.child u n)) := by
  obtain ⟨q,_⟩ := Affine.align b.left b.right b.len w b.forward b.back p l
  have z := p.left
  have eq := b.len
  have ea := mv_ge (e:=e) l
  have g := b.wide
  have t : (board u).n = mv 2 e i + 1 := by unfold mv;split <;> omega
  have d : mv 2 e i - mv 2 e a = i-a := by unfold mv;split_ifs <;> omega
  rw [native v w p,native u t q]
  exact ⟨b.real.copy w p n,b.image.copy t q n,
    by rw [term_n];exact (l.trans z.le).trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,d];unfold mv;split <;> omega,
    by rw [term_cut _ _ (l.trans z.le),b.base],
    by intro _;rw [term_cut _ _ (ea.trans_lt q.left),b.front (by omega)],
    b.attached.next p l n,b.attached'.next q (g.le.trans ea) n,b.wide,b.exit.next q ea n,
    Maps.child b.left b.forward p l q n,
    move_map b.right b.back q ea p (mv_cancel (l.trans z.le)) (back_addr b.left l p.bit) (mv_cancel l) n⟩


namespace Power
theorem next_active (s : Local K q) (h : q.2 < (row K m).2) (g : Active q) :
    Active (join (2+m) (row K m) q) := by
  obtain ⟨v,z,rfl,l⟩ := s
  rw [raw_row] at h ⊢
  have b := bar K m
  obtain ⟨u,t,c,f,_⟩ := b.place l ((rank_lt _ z).mpr h)
  obtain ⟨live,i,g,a,w,p,l'⟩ := g.info
  obtain ⟨q,_⟩ := Affine.align c.left c.right c.len w c.forward c.back p l'
  have o := c.len
  have z := p.left
  rw [b.raw_join l c f]
  exact ⟨_,_,rfl,by rw [f];exact Socket.out_live live,_,_,_,by unfold mv;split <;> omega,
    q,c.wide.le.trans (mv_ge l')⟩

theorem join_next (s : Local K q) (h : q.2 < (row K m).2) (g : Active q) (n : ℕ)
    (a : Local K (next q n)) : next (join (2+m) (row K m) q) n = join (2+m) (row K m) (next q n) := by
  obtain ⟨v,z,rfl,l⟩ := s
  rw [raw_row] at h ⊢
  have b := bar K m
  obtain ⟨u,t,c,f,_⟩ := b.place l ((rank_lt _ z).mpr h)
  obtain ⟨live,i,g,a',w,p,l'⟩ := g.info
  rw [b.raw_join l c f,raw_next,raw_next]
  rw [raw_next] at a
  exact (b.raw_join a.info (c.transfer w p l' n)
    (Socket.step (by rw [b.count];omega) live f n)).symm

end Power
end
end R5Series.Figure.Nest
