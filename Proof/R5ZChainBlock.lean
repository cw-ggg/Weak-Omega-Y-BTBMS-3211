import R5ZChainClosing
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

theorem headA (k n : ℕ) :
    (mirror (k+1) n).val.val.take (site n+2) = bridgeWord (k+1) n (k+5) ++ [R5ZCheck.Drops.A k] := by
  obtain ⟨a,v⟩ := bridge_reached (k+1) n (k+1+4) (by omega) (by omega)
  obtain ⟨c,p⟩ := moved (s:=bridgeNode (k+1) n) (k:=k+1) (bridge_eq _ _) v le_rfl
  have w := front_value v c p le_rfl
  have t : OmegaY.Expansion.Dynamics.take (mirror (k+1) n).val (site n+1) = a.val := by
    apply code_injective;rw [code_take];exact take_eq c (le_of_lt p.bound) (shape _ v)
  have j : (mirror (k+1) n).val.val.take (site n+1) = a.val.val := congrArg Subtype.val t
  have h : R5ZCheck.Drops.A k = H k + k + (k+1) + 7 := by change H k + 2*(k+1)+6 = _;omega
  rw [List.take_add_one,j,v,h];unfold mirror;rw [w];rfl

theorem split (k n : ℕ) : ∃ xs : List ℕ, ∃ v : ℕ, xs.length = 3*n+1 ∧
    (mirror (k+1) n).val.val = bridgeWord (k+1) n (k+5) ++ [R5ZCheck.Drops.A k] ++ xs ++ [v,v+H k+1] := by
  let s := (mirror (k+1) n).val.val
  have t : s.length = cap n+1 := total _ _
  obtain ⟨v,a,b⟩ := last_step k n
  have u : site n+2 ≤ cap n-1 := by unfold site cap;omega
  refine ⟨(s.take (cap n-1)).drop (site n+2),v,?_,?_⟩
  · rw [List.length_drop,List.length_take,t,min_eq_left (by omega)];unfold site cap;omega
  rw [← headA]
  have j : s.take (site n+2) ++ (s.take (cap n-1)).drop (site n+2) = s.take (cap n-1) := by
    have e := List.take_append_drop (site n+2) (s.take (cap n-1))
    rw [List.take_take,min_eq_left u] at e;exact e
  change s = s.take (site n+2) ++ _ ++ _;rw [j]
  have q := List.take_add_one (l:=s) (i:=cap n-1)
  change s[cap n-1]? = _ at a;change s[cap n]? = _ at b
  rw [a,Nat.sub_add_cancel (by unfold cap;omega : 1 ≤ cap n)] at q
  have z := List.take_add_one (l:=s) (i:=cap n)
  rw [b,List.take_of_length_le t.le,q,List.append_assoc] at z;exact z

theorem end_down (k n : ℕ) : ∃ xs : List ℕ, ∃ v : ℕ, ∃ y : GeneratedExpr, xs.length = 3*n+1 ∧
    y.val.val = bridgeWord (k+1) n (k+5) ++ [R5ZCheck.Drops.A k] ++ xs ++ [v,v+H k] := by
  obtain ⟨xs,v,l,h⟩ := split k n
  rw [show [v,v+H k+1] = [v] ++ [v+H k+1] from rfl,← List.append_assoc] at h
  obtain ⟨y,t,r⟩ := OmegaY.PTO.lower_to h (by have := hb k;omega : 0 < v+H k) (Nat.lt_succ_self _)
  obtain ⟨j,b⟩ := (mirror (k+1) n).property
  exact ⟨xs,v,⟨y,j,b.trans (.of_desc r)⟩,l,by change y.val = _;rw [t,List.append_assoc _ [v]];rfl⟩
end Leaf
end
end R5ZChain
