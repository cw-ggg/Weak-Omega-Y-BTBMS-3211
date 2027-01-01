import R5ZFeeMixedPack
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

abbrev Leaf := Lex (ℕ × Header)
abbrev Rule := ℕ → ℕ → Tariff

def leaf (σ : Atlas) (A : Table) (i : ℕ) : Leaf :=
  toLex (depth A i,publicHead (fees σ A) A (priceStop A) i)

def BilledAt (F : Rule) (σ : Atlas) (A : Table) (i : ℕ) :=
  A publicRow 2 i ∧ Pack (F (depth A i) (publicTag A i))
    (((parents A i).drop 2).map (positionOf A)) (rankedFees (fees σ A) A (priceStop A) i)

variable {F : Rule} {σ τ : Atlas} {C D : Leaf} {K L : Index}

inductive Encoded (F : Rule) : Index → Leaf → Prop where
  | mk {a m : ℕ} {X : List ℕ} {U : List Coin} : Pack (F a (2*m+1)) X U →
    Encoded F (toLex (a,m::X)) (toLex (a,toLex (2*m+1,U)))

theorem BilledAt.encoded (s : Anchors A) (o : A.Ordered) (p : BilledAt F σ A i) :
    Encoded F (stamp A i) (leaf σ A i) := by
  obtain ⟨z,u⟩ := p
  obtain ⟨r,y,w⟩ := parts s o z
  have k := (names s o z w).2.1
  have a : y ∈ pathOf A i := by rw [(s.chain o z k).2];simp
  have e := public_payer s o z k
  rw [name_index a] at e
  rw [e] at u
  rw [stamp,leaf,publicHead,e,w,List.drop_succ_cons,List.drop_zero,List.map_cons]
  exact .mk u

theorem Encoded.order (p : Encoded F K C) (q : Encoded F L D) : (K < L ↔ C < D) ∧ (K = L ↔ C = D) := by
  cases p with
  | @mk a m X U u =>
    cases q with
    | @mk b n Y V v =>
      by_cases e : a = b
      · subst b
        by_cases k : m = n
        · subst n
          have w := u.order v
          simp only [Prod.Lex.lt_iff,ofLex_toLex,List.cons_lt_cons_iff,lt_self_iff_false,
            false_or,true_and,toLex_inj,Prod.mk.injEq,List.cons.injEq,w.1,w.2]
        have k' : 2*m+1 ≠ 2*n+1 := by omega
        simp only [Prod.Lex.lt_iff,ofLex_toLex,List.cons_lt_cons_iff,lt_self_iff_false,
          false_or,true_and,toLex_inj,Prod.mk.injEq,List.cons.injEq,k,k',false_and,or_false,and_true];omega
      simp only [Prod.Lex.lt_iff,ofLex_toLex,toLex_inj,Prod.mk.injEq,e,false_and,or_false,and_self]

theorem flat (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 i) (f : Active.Flat A n) (b : i < n)
    (σ : Atlas) : BilledAt (fun _ _ => units) σ A i := by
  refine ⟨z,?_⟩
  have p := f.plain (fees σ A) b
  have eq : rankedFees (fees σ A) A (priceStop A) i =
      (((parents A i).drop 2).map (positionOf A)).map fun m => mark m (pureFee 0) := by
    rw [rankedFees,f.public b.le,aboveBare,p.over_rows,rendered,←rows_parents,←List.map_drop,
      s.remove o z,List.map_map,List.map_map,List.map_map]
    apply List.map_congr_left
    intro a v
    obtain ⟨k,l⟩ := List.mem_filter.mp v
    have u := (s.supplied o z (mem_rows.mp k).1 (of_decide_eq_true l)).2
    simp only [Function.comp_apply,rankSlot,mark,ofLex_toLex,name_index u]
    rfl
  rw [eq];exact singles _
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
