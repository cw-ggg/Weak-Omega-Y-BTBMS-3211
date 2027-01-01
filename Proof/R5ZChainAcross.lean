import R5ZChainPayment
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

theorem clip_peak (b : A.Peak (x+1) h x) : col A (x+1) = clip A x h h := by
  apply column_eq;intro g i
  rcases lt_trichotomy i x with l|rfl|l
  · rw [clip_old l];exact ⟨fun q => ⟨(Table.branch b.bit l (b.high q).1).mp q,(b.high q).1⟩,
      fun q => Table.trans q.1 b.bit q.2⟩
  · rw [clip_at];exact ⟨fun q => ⟨loc q,(b.high q).1⟩,fun q => Table.lower b.bit q.1 q.2⟩
  constructor
  · intro q;have := Table.lt q;omega
  rintro (⟨q,_⟩|⟨rfl,_⟩)
  · have := Table.lt q;omega
  omega

theorem front_value {s a : GeneratedExpr} (v : a.val.val = bridgeWord d n (k+1+4))
    (c : Same (code s.val) (code a.val) (site n+1))
    (p : (code s.val).Peak (site n+1) (bare (site n) (d+1)) (site n)) (b : k+1 ≤ d) :
    s.val.val[site n+1]? = some (H k + k + d + 7) := by
  let x := site n
  have m : 5 ≤ x := by unfold x site;omega
  have f : Same (code a.val) (T d) 8 := ((((head_eq v).restrict (by omega)).trans
    (cover_prefix d n)).restrict (by omega)).trans (R5Series.term_pre _ _)
  have y : Anchor (code a.val) 4 := fun ⦃_ _⦄ q => mid d ((f (by decide : 4 < 8)).mp q)
  have z := (f (by decide : 4 < 8)).mpr (base d).bit
  have e := align y z (anchor v (by omega))
  have q : col (code s.val) x = col (T k) 5 := (c.colEq (Nat.lt_succ_self _)).trans e
  have r : Anchor (code s.val) 4 := fun ⦃_ _⦄ q => y ((c (by unfold site;omega : 4 < site n+1)).mp q)
  have j := p.bound;rw [code_n] at j
  obtain ⟨W,w⟩ := supply (code s.val) (site n+2)
  have u : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
  have l : fee W (col (code s.val) x) + 1 = k+1+4 := by
    rw [c.colEq (Nat.lt_succ_self _)]
    apply actual_fee (by unfold site;omega) (by rw [← code_n,shape a v];exact Nat.lt_succ_self _)
      _ (w.same c.symm (by omega)) (Nat.le_succ _)
    rw [v,bridgeWord,site,← u,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl
  have i := actual_fee (by omega) j (List.getElem?_eq_getElem j) w (by omega)
  rw [clip_peak p,payment r q w (by unfold x;omega) m (code_order _)] at i
  rw [List.getElem?_eq_getElem j];congr 1;unfold x at *;omega

theorem across (d n k : ℕ) (b : k+1 ≤ d) :
    ∃ y : GeneratedExpr, y.val.val = bridgeWord d n (k+1+4) ++ [H k + k + d + 7] := by
  obtain ⟨a,v⟩ := bridge_reached d n (k+1+4) (by omega) (by omega)
  obtain ⟨s,p⟩ := bridge_reached d n (k+1+1+4) (by omega) (by omega)
  obtain ⟨c,r⟩ := moved p v b
  have w := front_value v c r b
  let y := OmegaY.PTO.child s 1
  have t : OmegaY.Expansion.Dynamics.take y.val (site n+1) = a.val := by
    apply code_injective;rw [code_take];exact take_eq c (le_of_lt r.bound) (shape _ v)
  have j : y.val.val.take (site n+1) = a.val.val := congrArg Subtype.val t
  refine ⟨⟨_,y.property.take (site n+2)⟩,?_⟩
  change y.val.val.take (site n+2) = _
  rw [List.take_add_one,j,v,w];rfl
end Leaf
end
end R5ZChain
