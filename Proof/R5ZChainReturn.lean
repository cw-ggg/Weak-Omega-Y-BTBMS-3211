import R5ZChainLast
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

open OneY.Normalization (push)
variable {d k : ℕ}

theorem required (v : Over A r k j) (b : A h i (i+1)) (u : r ≤ i) (l : i < j) :
    A (h.map (push r k)) (i+k) (i+k+1) := by
  obtain ⟨B,p,e,t⟩ := v.failed
  have a := p.carry (Nat.succ_lt_succ l) b
  rw [push_right u,push_right (u.trans (Nat.le_succ _)),Nat.add_right_comm i 1 k] at a
  rcases Nat.eq_or_lt_of_le l with y|y
  · subst j
    rw [Nat.add_right_comm i 1 k] at t
    by_contra z
    obtain ⟨m,_,q,w,_⟩ := t.1 (Nat.lt_succ_self _) a z;omega
  exact (e (by omega : i+k+1 < j+k)).mp a

theorem clip_dom {a : Addr} (f : col A (i+1) = clip A i a a)
    (e : Same B A (i+1)) (b : B a i (i+1)) : Dom (col A (i+1)) (col B (i+1)) (i+1) := by
  rw [f];rintro j g l (⟨p,y⟩|⟨rfl,k,y⟩) z
  · exact (z (Table.trans ((e (Nat.lt_succ_self _)).mpr p) b y)).elim
  exact (z (Table.lower b ((e.loc (Nat.lt_succ_self _)).mpr k) y)).elim

theorem central (v : Over (T d) 0 4 j) : False := by
  have l := v.start
  rcases Nat.lt_or_ge j 3 with b|b
  · obtain ⟨B,p,e,t⟩ := v.failed
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · exact t.not_ge (clip_dom (fifth d).form e (p.carry (by decide : 1 < 1+1) (first d).edge))
    exact t.not_ge (clip_dom (sixth d) e (p.carry (by decide : 2 < 2+1) (second_edge d)))
  have a : T d L 6 7 := required v (third_edge d) (by decide) b
  exact GL.ne' (seventh_tail.mp a)

theorem finish_return (v : Over (T d) 6 1 7) : False := by
  obtain ⟨B,p,e,t⟩ := v.failed
  have b : B G 7 8 := p.carry (Nat.lt_succ_self _) (G7 d)
  apply t.not_ge
  change Dom (col (T d) 8) (col B 8) 8
  rw [eighth]
  rintro i a _ (⟨q,_⟩|⟨rfl,k,y⟩) z
  · rcases (Nat.le_of_lt_succ (Table.lt q)).eq_or_lt with rfl|l
    · rw [seventh_tail] at q;subst a
      exfalso;exact z (Table.trans ((e (by decide : 7 < 7+1)).mpr (G7 d)) b)
    exfalso;exact z ((p.late (by decide : 7 < 7+1) (by decide : 6 ≤ 7) l).mpr q)
  exfalso;exact z (Table.lower b ((e.loc (by decide : 7 < 7+1)).mpr k) y)

theorem narrow_root (a : 4 ≤ m) (l : i < 4) (b : T d h i m) : h = G ∧ i = 0 := by
  rcases a.eq_or_lt with rfl|q
  · exact mid d b
  by_cases e : T d h i 4
  · exact mid d e
  obtain ⟨j,g,u,_,p,_⟩ := code_order (Z d) q l b e
  have := (mid d p).2;omega

theorem before (v : Over (T d) r k j) (b : 4 ≤ r+k) (l : 0 < r) (u : r < 4) : False := by
  have q := v.prior
  have y := v.start
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl
  · have p := (q.late y le_rfl (by decide : 0 < 1)).mpr (first d).edge
    exact (bare_mono 0 (Nat.succ_pos d)).ne' (narrow_root b (by decide) p).1
  · have p := (q.late y le_rfl (by decide : 1 < 2)).mpr (second_edge d)
    exact (by decide : 1 ≠ 0) (narrow_root b (by decide) p).2
  have p := (q.late y le_rfl (by decide : 2 < 3)).mpr (third_edge d)
  exact (by decide : 2 ≠ 0) (narrow_root b (by decide) p).2
end
end R5ZChain
