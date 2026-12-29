import R5SeriesTrace

/-! 复制的前段可以接在任意对应的已完成前段之后。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Layer
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code)
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {e r x n a i j k d v u : ℕ} {P Q : Points} {cs b : List TBMS.Native.Column}

def moved (b cs : List TBMS.Native.Column) (u j : ℕ) := b ++ (cs.drop u).map (raiseColumn (u+1) j)

theorem len_moved (t : u ≤ cs.length) (s : b.length = u+j) :
    (moved b cs u j).length = cs.length+j := by simp only [moved,List.length_append,List.length_map,List.length_drop];omega

theorem new_pair (l : 0 < u) (v j : ℕ) :
    raiseColumn (u+1) j (paircol v) = paircol (bump u j v) := by
  simp only [paircol,R5PointAnchor.bare,raiseColumn,raise,Socket.bump_succ]
  simp [bump,l.ne']

theorem moved_pair (l : 0 < u) (t : u ≤ cs.length) (v j : ℕ) :
    moved b (cs ++ [paircol v]) u j = moved b cs u j ++ [paircol (bump u j v)] := by
  rw [moved,moved,List.drop_append_of_le_length t,List.map_append,List.map_cons,new_pair l]
  simp

theorem moved_out (t : u < cs.length) (s : b.length = u+j) (v : ℕ) (z : TBMS.Native.Expr) :
    moved b (Socket.run cs v z) u j = Socket.run (moved b cs u j) (bump u j v) z := by
  rw [Socket.run,Socket.run,len_moved t.le s,moved,moved,List.drop_append_of_le_length t.le,
    List.map_append,List.map_map,List.append_assoc]
  simp only [Function.comp_def,Socket.raise_port t]

theorem Trace.rebuild (t : Trace A cs P) (h : P a u) (c : Cross B 2 1) (m : Insert A B a d)
    (f : Trace (B.take (a+d)) b Q) (s : b.length = u+j) (g : ∀ {i k}, P i k → i < a → Q i k) :
    ∃ R, Trace B (moved b cs u j) R ∧ (∀ {i k}, Q i k → R i k) ∧ (∀ {i k}, R i k → i < a → Q i k) ∧ ∀ {i k}, P i k → R (push a d i) (bump u j k) := by
  induction t generalizing B with
  | base => exact (m.base.ne' h.1).elim
  | @mark A cs P e r v w c0 t q y ih =>
    have d' := m.length
    have z := m.base
    have l : 0 < u := by
      rcases h with h|⟨rfl,rfl⟩
      · exact (((t.info h).2.2).resolve_left (fun p => z.ne' p.1)).2.1
      exact Nat.zero_lt_one.trans t.safe.1
    have k : u ≤ cs.length := by
      rcases h with h|⟨rfl,rfl⟩
      · exact (t.info h).2.1.le
      exact le_rfl
    rw [moved_pair l k]
    have delta : a ≤ e := by
      rcases h with h|⟨rfl,rfl⟩
      · have t' := (t.info h).1;rw [take_n] at t';omega
      exact le_rfl
    have sub : ∃ R, Trace (B.take (e+d)) (moved b cs u j) R ∧ (∀ {i k}, Q i k → R i k) ∧ (∀ {i k}, R i k → i < a → Q i k) ∧
        ∀ {i k}, P i k → R (push a d i) (bump u j k) := by
      have w' : e+d ≤ B.n := by omega
      rcases h with h|⟨rfl,rfl⟩
      · apply ih h (c.take _) (m.pre delta (by omega))
        · rw [take_take _ (by omega)];exact f
        exact fun l => g (.inl l)
      rw [moved,List.drop_length,List.map_nil,List.append_nil]
      refine ⟨Q,f,fun y => y,fun y _ => y,?_⟩
      intro i k p
      obtain ⟨b',u',_⟩ := t.info p
      rw [take_n] at b'
      rw [push_left (show i < a by omega),bump,if_pos u']
      exact g (.inl p) (by omega)
    obtain ⟨R,r',r1,r2,t'⟩ := sub
    refine ⟨_,.mark (by omega : B.n=e+d+1) c r' (m.endPoint delta q) (t' y),fun l => .inl (r1 l),?_,?_⟩
    · intro i k t' h';rcases t' with l|⟨rfl,rfl⟩
      · exact r2 l h'
      omega
    intro i k' u'
    rcases u' with t|⟨rfl,rfl⟩
    · exact .inl (t' t)
    exact .inr ⟨push_right delta,by rw [len_moved k s,bump,if_neg (not_lt_of_ge k)]⟩
  | @part A cs P e r v z w t y site eq ih =>
    obtain ⟨l,k,_⟩ := t.info h
    rw [take_n] at l
    have delta : a ≤ e := by omega
    have r := m.after delta y
    obtain ⟨R,r',r1,r2,t'⟩ := ih h (c.take _) (m.pre delta w) (by rw [take_take _ (by omega)];exact f) g
    rw [moved_out k s]
    refine ⟨R,.part (by have := m.length;omega) r' r (t' site) ?_,r1,r2,t'⟩
    rw [← Gate.move_rank m.move m.length delta (by have := m.base;omega) y.cross r.cross,eq]

end
end R5Series.Layer
