import R5ZFeePositiveCharge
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
variable (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) (k : Issuer A x m H)
  (u : A secondRow x (x+1)) (σ : Atlas)
  (g0 : low H m = publicRow) (d0 : H.deg = 1)
local notation "R" => fees σ A
include s o k g0 d0

theorem pair_rows : (FeeStar.rows A x).filter (overRow secondRow) = [(low H m,m),(H,m)] := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have p := k.last.paid
  obtain ⟨a,b,_⟩ := owner_low p.1 k.positive
  apply List.Pairwise.eq_of_mem_iff ((rows_asc A x).filter _) (by simp [Asc,b])
  rintro ⟨h,j⟩
  rw [List.mem_filter,mem_rows,overRow,decide_eq_true_eq]
  constructor
  · rintro ⟨v,w⟩
    have je : j = m := k.own v
    subst j
    have y := (s.at_public o v.1 w).1
    rw [←g0] at y
    rcases y.eq_or_lt with rfl|t
    · exact List.mem_cons_self
    obtain ⟨e,l,_⟩ := base_interval p.1 k.positive v.1 t (k.last.high v.1)
    have q := issued_here v l
    rw [e] at q
    have : h = H := (k.last.high v.1).eq_of_not_lt fun j => by
      have := issued_rise (issued_here p k.positive) q j;omega
    subst h;exact List.mem_cons_of_mem _ List.mem_cons_self
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨⟨a,fun ⦃_⦄ y => k.direct.2 ⟨_,y⟩⟩,public_lt.trans_eq g0.symm⟩
  exact ⟨p,(s.positive o p.1 k.positive).1⟩

include z u

theorem pair_high (l : H < h) (hit : A h x (x+1)) :
    rankedFees R A (priceStop A) x = [mark (positionOf A m) (pureFee 1)] := by
  have p : (R).owed x m H = [mark m (pureFee H.deg)] := high_due k.last k.positive
    (empty_ok _ _) l hit
  have v := (s.supplied o z k.last.paid.1 (s.positive o k.last.paid.1 k.positive).1).2
  have a : mark m (lowFee (H.deg-1) (Pieces.high m : Invoice)) < mark m (pureFee H.deg) :=
    Prod.Lex.right _ (private_lt k.positive _)
  rw [rankedFees,two_rows s o z k u σ (pair_rows s o k g0 d0),p,credit,if_pos a,d0]
  simp only [rendered,List.map_singleton,rankSlot,mark,ofLex_toLex,name_index v];rfl

theorem pair_low (t : SlotMax A (x+1) x g) (b : g < H.tip x 0) (c : Continued A (x+1) g) :
    rankedFees R A (priceStop A) x = [mark (positionOf A m) (lowFee 0 (Pieces.high (positionOf A m))),
      mark (positionOf A m) (pureFee 0)] := by
  have p : (R).owed x m H = [mark m (pureFee 0)] := low_due k.last t b c _
  have v := (s.supplied o z k.last.paid.1 (s.positive o k.last.paid.1 k.positive).1).2
  have a : mark m (pureFee 0) < mark m (lowFee 0 (Pieces.high m : Invoice)) :=
    Prod.Lex.right _ (Prod.Lex.right _ (high_pos m))
  rw [rankedFees,two_rows s o z k u σ (pair_rows s o k g0 d0),p,d0,credit,if_neg a.not_gt,nil_credit]
  simp only [rendered,List.map_cons,List.map_nil,rankSlot,mark,ofLex_toLex,name_index v,letter,lowFee,rank_high];rfl
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
