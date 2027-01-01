import R5ZChainAnchor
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
variable {d k : ℕ}

theorem cut_peak {s : Expr} (p : s.val = bridgeWord d n (k+4)) (a : k ≤ d+1) :
    (code s).Peak (8+n*3+1) (bare 4 k) 4 := by
  constructor
  · change col (code s) _ _ _;rw [anchor p a,clip_at];exact ⟨Loc.head _ _ _,le_rfl⟩
  intro h i b;change col (code s) _ _ _ at b;rw [anchor p a] at b
  rcases b with ⟨g,l⟩|⟨rfl,_,l⟩
  · exact ⟨l,fun _ => (Table.lt g).le⟩
  exact ⟨l,fun _ => le_rfl⟩

open R5ZCheck.Chain (Group Legal)

def next : List Group → ℕ → ℕ
  | [],e => e
  | g :: _,_ => g.1

def block (g : Group) (gs : List Group) (e : ℕ) :=
  bridgeWord (g.1-1) (g.2-1) (next gs e+4)

theorem head {g : Group} {gs : List Group} {e : ℕ} (l : Legal (g::gs) e) :
    ∃ s : GeneratedExpr, s.val.val = block g gs e ∧ len s.val = 7+3*g.2 ∧
    (code s.val).Peak (6+3*g.2) (bare 4 (next gs e)) 4 := by
  have v := l.2.2 g (List.mem_cons_self ..)
  have b : next gs e < g.1 := by
    cases gs with
    | nil => exact v.1
    | cons h gs => exact (List.pairwise_cons.mp l.2.1).1 h (List.mem_cons_self ..)
  obtain ⟨s,r⟩ := bridge_reached (g.1-1) (g.2-1) (next gs e+4) (by omega) (by omega)
  refine ⟨s,r,?_,?_⟩
  · rw [len,r,bridgeWord,List.length_append,← formula]
    change len (branch _ _).val + 2 = _;rw [width];omega
  rw [show 6+3*g.2 = 8+(g.2-1)*3+1 by omega];exact cut_peak r (by omega)

theorem side (g : Group) (gs : List Group) (e : ℕ) (xs : List ℕ) :
    (branch (g.1-1) (g.2-1)).val.val < block g gs e ++ xs ∧
    block g gs e ++ xs < (branch (g.1-1) (g.2-1+1)).val.val := Connect.brackets _ _ _ _
end Leaf
end
end R5ZChain
