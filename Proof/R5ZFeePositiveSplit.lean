import R5ZFeePositivePair
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
variable {F : Tariff} {a b' : Coin}

theorem equal_coins (p : Pack F [m,m] [a,b']) : a = b' := by
  generalize e : [m,m] = X at p
  generalize w : [a,b'] = W at p
  cases p with
  | nil => contradiction
  | @pay n i Y V _ _ t =>
    cases t with
    | nil => simp at w
    | @pay k j Z U _ _ _ =>
      have l := congrArg List.length e
      simp only [List.length_cons,List.length_nil,List.length_append,List.length_replicate] at l
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.cons.injEq] at e w
      obtain ⟨rfl,rfl,_⟩ := e
      exact w.1.trans w.2.1.symm

def one : Tariff := ⟨fun _ => 1,fun _ => pureFee,fun _ _ _ h => Prod.Lex.left _ _ h⟩

variable (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) (k : Issuer A x m H)
  (u : A secondRow x (x+1)) (σ : Atlas) (g0 : low H m = publicRow) (d0 : H.deg = 1)
include s o z k g0 d0

theorem names2 : ((parents A x).drop 2).map (positionOf A) = [positionOf A m,positionOf A m] := by
  rw [←rows_parents,←List.map_drop,s.remove o z,pair_rows s o k g0 d0];rfl

include u

theorem merged (l : H < h) (hit : A h x (x+1)) : BilledAt (fun _ _ => one) σ A x := by
  refine ⟨z,?_⟩
  rw [names2 s o z k g0 d0,pair_high s o z k u σ g0 d0 l hit]
  exact Pack.pay (a:=1) (m:=positionOf A m) le_rfl (fun _ _ t => by contradiction) Pack.nil

theorem impossible (t : SlotMax A (x+1) x g) (b : g < H.tip x 0) (c : Continued A (x+1) g)
    (P : Rule) : ¬ BilledAt P σ A x := by
  rintro ⟨_,w⟩
  rw [names2 s o z k g0 d0,pair_low s o z k u σ g0 d0 t b c] at w
  have a : mark (positionOf A m) (pureFee 0) < mark (positionOf A m) (lowFee 0 (Pieces.high (positionOf A m) : Invoice)) :=
    Prod.Lex.right _ (Prod.Lex.right _ (high_pos _))
  exact a.ne' (equal_coins w)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
