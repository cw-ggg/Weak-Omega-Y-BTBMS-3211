import R5ZFeeTreeShared
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}

def rates (σ : Atlas) (A : Table) := priceSheet A (quoteBody A (σ.fill A))

def CommonPrice (A B : Table) (q : ℕ) := ∀ (σ : Atlas) ⦃h : Addr⦄, publicAt A h.q →
    A secondRow h.q q → (rates σ B).old B q h = (rates σ A).old A q h

theorem match_price (r : Entry A q) (s : Entry B q) (e : A.Same B (q+1)) (sig : Signal A q) :
    CommonPrice A B q := by
  intro σ h z b
  rw [Sheet.old,Sheet.old,same_cover e (Nat.lt_succ_self _)]
  cases p : cover A h.q q with
  | none => rfl
  | some f =>
    obtain ⟨a,t⟩ := cover_some.mp p
    have u := t.elim Eq.le (fun w => w.left.le)
    have w := Nat.lt_succ_of_le u
    dsimp only
    rw [Sheet.issue,Sheet.issue,same_main e w]
    cases y : main A f h with
    | none => rfl
    | some g =>
      have c : Continued B f g ↔ Continued A f g := exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => (e w).symm
      simp only [rates,priceSheet,sheet,c]
      by_cases b' : Continued A f g
      · simp only [b',true_or,if_true]
      obtain ⟨v,p⟩ := same_source r s e sig (terminal_issuer a y b') u z b σ
      by_cases c0 : pricePlus A f <;> simp only [v,p,b',c0,false_or,if_false,if_true]

variable {w a b : Expr} {d n : ℕ}

/-- 同形副列的紧后一步在原落点以前自动受控。若刚好触及首败，
最短周期使旧根不晚于 q，和落点在 q 上的实格矛盾。 -/
theorem signal_at (f : FirstFrom A 2 q d j) (top : A g q (q+d)) : Signal A (q+d) := by
  intro x L z l eq t
  have time := f.time z t
  have h := f.over.start
  have u := f.short z t (by omega)
  have b : A g q x := by
    change col A x g q
    rw [eq,show x+L = q+d by omega];exact top
  have := Table.lt b
  omega

theorem cross (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n) :
    CommonPrice (code w) (code a) q ∧ CommonPrice (code w) (code b) (q+d) := by
  have W := t.window
  have o := code_order w
  obtain ⟨_,pk,y,pre⟩ := t.certificate
  have sig := signal_at f top.bit
  have sig' : Signal (code w) q := fun ⦃_ _⦄ z t => sig z (t.trans (Nat.le_add_right _ _))
  have l := W.last.earlier
  have h := first_lt.trans fee
  obtain ⟨k,m⟩ := f.next o top.bit
  obtain ⟨H,r,z⟩ := W.raised
  have s := at_next (code_order _) r.bit
  have c := W.slide.carry (by omega : q+1 < q+d+1) s
  rw [push_at,push_right (Nat.le_succ _),show q+1+d=q+d+1 by omega] at c
  have hm : ground < g.map (push q d) := (ground_map (by have := f.start;omega)).symm.trans_lt (Addr.strict W.slide.strict h)
  have hz := hm.trans (Addr.strict W.slide.strict z)
  have eq := (Relative.star_compare f o y pre).1
  exact ⟨match_price ⟨relative head,o,_,k,h⟩ ⟨t.start,code_order _,_,s,h.trans z⟩ (t.same.restrict l) sig',
    match_price ⟨relative head,o,_,m,hm⟩ ⟨t.finish,W.ord,_,c,hz⟩ (eq.symm.restrict (f.within o).1) sig⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
