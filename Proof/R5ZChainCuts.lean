import R5ZChainInterface
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

open R5WEqualityWindow (atTerm termRank)
open R5TriProbe (R)
open R5Translator (EqualRank)
open OmegaY.PTO (rho)
open Ordinal
variable {d : ℕ}

theorem at_point (d : ℕ) : EqualRank (word d) (atTerm d).val.val ↔ rho (native d) = termRank d := by
  constructor
  · rintro ⟨s,b,e,h,k⟩
    have y : s = native d := Subtype.ext (Subtype.ext e)
    have z : b = atTerm d := Subtype.ext (Subtype.ext h)
    rw [y,z,R5TriProbe.at_term] at k;exact k
  exact fun a => ⟨native d,atTerm d,rfl,rfl,a⟩

theorem branch_below (d n : ℕ) : rho (branch d n) < rho (native d) := by
  rw [← branch_limit];exact (branch_inc d (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)

theorem ord_below (d n : ℕ) : R (ordinary d n) < termRank d := by
  rw [← ordinary_limit];exact (ordinary_inc d (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)

theorem double_cut (d : ℕ) : EqualRank (word d) (atTerm d).val.val ↔
    (∀ n, ∃ m, rho (branch d n) < R (ordinary d m)) ∧
    (∀ n, ∃ m, R (ordinary d n) < rho (branch d m)) := by
  rw [at_point]
  constructor
  · intro e
    constructor
    · intro n;have a := branch_below d n;rw [e,← ordinary_limit] at a;exact Ordinal.lt_iSup_iff.mp a
    intro n;have a := ord_below d n;rw [← e,← branch_limit] at a;exact Ordinal.lt_iSup_iff.mp a
  rintro ⟨u,v⟩
  apply le_antisymm
  · rw [← branch_limit];apply Ordinal.iSup_le;intro n
    obtain ⟨m,l⟩ := u n;exact (l.trans (ord_below d m)).le
  rw [← ordinary_limit];apply Ordinal.iSup_le;intro n
  obtain ⟨m,l⟩ := v n;exact (l.trans (branch_below d m)).le

theorem cofinal_matches
    (h : ∀ i, ∃ n, i ≤ n ∧ EqualRank (candidate d n) (ordinary d n).val.val) :
    EqualRank (word d) (atTerm d).val.val := by
  apply (double_cut _).mpr
  have b (i : ℕ) : ∃ n, i ≤ n ∧ rho (branch d n) < R (ordinary d n) ∧
      R (ordinary d n) < rho (branch d (n+1)) := by
    obtain ⟨n,t,y,c,e,u,z⟩ := h i
    have a : c = ordinary d n := Subtype.ext (Subtype.ext u)
    rw [a] at z
    exact ⟨n,t,by rw [← z];exact rank_test _ e⟩
  constructor
  · intro i;obtain ⟨n,l,g,_⟩ := b i
    exact ⟨n,((branch_inc d).monotone l).trans_lt g⟩
  intro i;obtain ⟨n,l,_,g⟩ := b i
  exact ⟨n+1,((ordinary_inc d).monotone l).trans_lt g⟩

theorem zero_cut : EqualRank (word 0) (atTerm 0).val.val ↔
    (∀ n, ∃ m, rho (smallNode n) < R (ordinary 0 m)) ∧
    (∀ n, ∃ m, R (ordinary 0 n) < rho (smallNode m)) := by
  rw [double_cut]
  constructor
  · rintro ⟨u,v⟩
    constructor
    · intro i;obtain ⟨n,l⟩ := u (i+1)
      exact ⟨n,(rank_test _ (small_eq i)).2.trans l⟩
    intro i;obtain ⟨n,l⟩ := v i;exact ⟨n,l.trans (rank_test _ (small_eq n)).1⟩
  rintro ⟨u,v⟩
  constructor
  · intro i;obtain ⟨n,l⟩ := u i;exact ⟨n,(rank_test _ (small_eq i)).1.trans l⟩
  intro i;obtain ⟨n,l⟩ := v i;exact ⟨n+1,l.trans (rank_test _ (small_eq n)).2⟩
end
end R5ZChain
