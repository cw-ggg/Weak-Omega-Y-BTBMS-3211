import R5SeriesRowsTrace

/-! 先配好新复制块中根所占的列，再平移剩余公开列及出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code)
open OneY.Normalization (push)
open Layer (Points more)
open Grid (splice len_splice splice_out Roll)
noncomputable section
variable {A B : Table} {e r x n a i j k d v u m z : ℕ} {P Q : Points} {cs b : List TBMS.Native.Column}

variable {δ : Bool}

theorem splice_heads (t : u < cs.length) (a d m j : ℕ) (v : Family) :
    splice b (cs ++ [heads m v]) u j = splice b cs u j ++ [heads m (shift a d u j v)] := by
  rw [Grid.splice,Grid.splice,List.drop_append_of_le_length t,List.map_append,List.map_cons,lifted a d]
  simp

theorem Trace.rebuild (t : Trace δ A cs P) (h : P a u) (c : Cross B 2 1) (m : Roll A B a d) (clean : Clean B a d)
    (f : Trace δ (B.take (a+d+1)) b Q) (s : b.length = u+j+1) (g : ∀ {i k}, P i k → i < a → Q i k)
    (root : Q (a+d) (u+j)) :
    ∃ R, Trace δ B (splice b cs u j) R ∧ (∀ {i k}, Q i k → R i k) ∧ (∀ {i k}, R i k → i < a → Q i k) ∧
      ∀ {i k}, P i k → R (push a d i) (bump u j k) := by
  induction t generalizing B with
  | base => exact (m.base.ne' h.1).elim
  | @mark A cs P e n y f v w c0 t q site ih =>
    have d' := m.length
    have l' := m.base
    rcases h with h|⟨rfl,rfl⟩
    · obtain ⟨o,k,_⟩ := t.info h
      rw [take_n] at o
      have l : a < e := by omega
      obtain ⟨R,r',r1,r2,t'⟩ := ih h (c.take _) (m.pre l.le (by omega)) (clean.take _)
        (by rw [take_take _ (by omega)];exact f) (fun l => g (.inl l))
      rw [splice_heads k a d]
      refine ⟨_,.mark (by omega : B.n=e+d+1) c r' (q.move m clean l u j) (fun {_} b => t' (site b)),fun l => .inl (r1 l),?_,?_⟩
      · intro i k t' h';rcases t' with l|⟨rfl,rfl⟩
        · exact r2 l h'
        omega
      intro i k' u'
      rcases u' with t|⟨rfl,rfl⟩
      · exact .inl (t' t)
      exact .inr ⟨push_right l.le,by rw [len_splice k s,bump,if_neg (not_lt_of_ge k.le)]⟩
    rw [take_long (by omega)] at f
    rw [Grid.splice,List.drop_eq_nil_of_le (by simp),List.map_nil,List.append_nil]
    refine ⟨Q,f,fun y => y,fun y _ => y,?_⟩
    intro i k p
    rcases p with p|⟨rfl,rfl⟩
    · obtain ⟨b',u',_⟩ := t.info p
      rw [take_n] at b'
      rw [push_left (show i < a by omega),bump,if_pos u']
      exact g (.inl p) (by omega)
    rw [push_at,bump,if_neg (lt_irrefl _)];exact root
  | @part A cs P e r v z w t y site eq ih =>
    obtain ⟨l,k,_⟩ := t.info h
    rw [take_n] at l
    have delta : a < e := by omega
    have r := m.after delta y
    obtain ⟨R,r',r1,r2,t'⟩ := ih h (c.take _) (m.pre delta.le w) (clean.take _) (by rw [take_take _ (by omega)];exact f) g
    rw [splice_out k s]
    refine ⟨R,.part (by have := m.length;omega) r' r (t' site) ?_,r1,r2,t'⟩
    rw [← Gate.move_rank m.move m.length delta.le (by have := m.base;omega) y.cross r.cross];exact eq

end
end R5Series.Rows
