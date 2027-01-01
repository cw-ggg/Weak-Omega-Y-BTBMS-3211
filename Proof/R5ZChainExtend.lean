import R5ZChainDepth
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
open R5Series (term term_n term_pre periodic)
open OmegaY.PTO (child)
variable {d k : ℕ}

abbrev site (n : ℕ) := 8+n*3+1

theorem shape (s : GeneratedExpr) (p : s.val.val = bridgeWord d n (k+4)) :
    (code s.val).n = site n+1 := by
  rw [code_n,len,p,bridgeWord,List.length_append,← formula];exact congrArg (·+2) (width d n)

theorem after_peak (e : A.Peak x h 4) (l : 5 < x) (q : A.Peak 5 (hi d) 4) :
    (term e 1).Peak (x+1) (bare x (d+1)) x := by
  have u : 5 < (term e 0).n := by rw [term_n,border];omega
  have y := (periodic e 0).restrict u
  have v : (term e 0).Peak 5 (hi d) 4 := q.transport (term_pre _ _ l).symm
  have a := y.peak (Single.push (by decide : 4 < 5) _) v
  rw [push_right (by decide : 4 ≤ 5),push_at,Nat.add_sub_of_le (by omega : 4 ≤ x),
    show 5+(x-4) = x+1 by omega] at a
  change (term e 1).Peak (x+1) (bare (push 4 (x-4) 4) (d+1)) x at a
  rw [push_at,Nat.add_sub_of_le (by omega : 4 ≤ x)] at a;exact a

theorem moved {s a : GeneratedExpr} (v : s.val.val = bridgeWord d n (k+1+4))
    (p : a.val.val = bridgeWord d n (k+4)) (b : k ≤ d) :
    Same (code (child s 1).val) (code a.val) (site n+1) ∧
    (code (child s 1).val).Peak (site n+1) (bare (site n) (d+1)) (site n) := by
  have z : (sequence d n ++ [endVal d n+2]).length = site n := by
    rw [List.length_append,← formula];exact congrArg (·+1) (width d n)
  have l := lower_code (s:=s.val) (t:=a.val) (front:=sequence d n ++ [endVal d n+2])
    (last:=k+1+4) (by rw [v,bridgeWord,List.append_assoc];rfl) (by omega)
    (by rw [p,bridgeWord,List.append_assoc,show k+1+4-1 = k+4 by omega];rfl)
  rw [z] at l
  obtain ⟨g,i,c,m⟩ := l
  obtain ⟨rfl,rfl⟩ := c.unique (cut_peak v (by omega))
  have e : Same (code s.val) (T d) 8 := ((((head_eq v).restrict (by omega)).trans
    (cover_prefix d n)).restrict (by omega)).trans (R5Series.term_pre _ _)
  have q : (code s.val).Peak 5 (hi d) 4 := by
    apply Peak.transport (A:=T d) _ (e (by decide : 5 < 8)).symm
    exact ⟨(fifth d).edge,fun b => ⟨(fifth d).bound b,fun _ => Nat.le_of_lt_succ (Table.lt b)⟩⟩
  have y : code (child s 1).val = term c 1 := R5Series.native _ (shape _ v) c _
  rw [y,← m]
  exact ⟨((take_same _ _).restrict (by unfold border site;omega)).trans (R5Series.tiles c 1).start,
    after_peak c (by unfold site;omega) q⟩
end Leaf
end
end R5ZChain
