import R5ZChainAdvance
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Leaf
open OneY.Normalization (push)
variable {d k : ℕ}

structure Level (A : Table) (x k : ℕ) : Prop where
  hit : A (bare 4 k) 4 x
  all : ∀ ⦃g i⦄, A g i x → g = G ∨ (i = 4 ∧ ∃ m, g = bare 4 m ∧ m ≤ k)

theorem Level.peak (u : Level A x k) : A.Peak x (bare 4 k) 4 := by
  refine ⟨u.hit,?_⟩
  intro g i z
  rcases u.all z with rfl|⟨rfl,m,rfl,b⟩
  · have q : G < bare 4 k := Addr.tip_left _ (by decide : 0 < 4) _ _
    exact ⟨q.le,fun p => (q.ne p).elim⟩
  exact ⟨(bare_mono _).monotone b,fun _ => le_rfl⟩

theorem Level.shift (u : Level A x k) (e : Same B A n) (b : x < n) : Level B x k :=
  ⟨(e b).mpr u.hit,fun ⦃_ _⦄ v => u.all ((e b).mp v)⟩

theorem Level.decr (u : Level A x (k+1)) (e : Anchor A 4) : Level u.peak.down x k := by
  have p := u.peak
  refine ⟨p.edge_iff.mpr ⟨Loc.head _ _ _,bare_mono _ (Nat.lt_succ_self _)⟩,?_⟩
  intro g i v
  rcases lt_or_ge i 4 with s|s
  · exact .inl (e ((p.left_iff s).mp v)).1
  obtain ⟨y,l⟩ := (p.right_iff s).mp v
  rcases u.all y with t|⟨rfl,m,rfl,_⟩
  · exact .inl t
  exact .inr ⟨rfl,_,rfl,Nat.le_of_lt_succ ((bare_mono _).lt_iff_lt.mp l)⟩

theorem level_at (d n : ℕ) : Level (tilesAt d n) (5+n*3) (d+1) := by
  induction n with
  | zero =>
    have b : Level (T d) 5 (d+1) := by
      refine ⟨(fifth _).edge,?_⟩
      intro g i v;rcases (fifth d).slots v with ⟨h,_⟩|⟨m,t,rfl,rfl⟩
      · exact .inl h
      exact .inr ⟨rfl,_,rfl,t⟩
    exact b.shift (R5Series.term_pre _ _) (by decide)
  | succ n ih =>
    have p := R5Series.periodic (last_peak d) n
    have q := quiet_at d n
    have t : 5+n*3 < (tilesAt d n).n := by rw [tilesAt,R5Series.term_n,border];omega
    rw [show 5+(n+1)*3 = push 5 3 (5+n*3) by rw [push_right (by omega)];omega]
    refine ⟨(p.early t (by decide : 4 < 5)).mpr ih.hit,?_⟩
    intro g i v
    rcases (minG v).eq_or_lt with e|e
    · exact .inl e.symm
    obtain ⟨j,rfl⟩ := q.source v e
    obtain ⟨u,rfl⟩ := q.old (by decide) (loc v)
    rcases ih.all (p.reflect t v) with rfl|⟨rfl,m,rfl,h⟩
    · exact .inl rfl
    exact .inr ⟨rfl,m,rfl,h⟩
end Leaf
end
end R5ZChain
