import R5ZFeePositiveDue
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
variable {σ : Atlas} {K : ℕ → Invoice} {τ : ℕ → ℕ}
local notation "T" => priceBook A K
local notation "S" => priceSheet A K
variable (o : A.Ordered) (s : Anchors A) (pr : PriceSource A K) (sib : (priceSheet A K).Siblings A)
  (z : A publicRow 2 q) (rev : ∀ ⦃i⦄, i ∈ pathOf A q → τ ((pathOf A q).idxOf i) = i)
include o s pr sib z rev

theorem unbill (stop : ℕ → ℕ) : (rankedFees T A stop q).map (rankSlot τ) = published T A stop secondRow q := by
  have k := (pr.tables.local_names pr.legal).public_names s o sib (empty_ok _ _) z le_rfl stop
  exact rendered_back (published_named s o sib (empty_ok _ _) z le_rfl stop) (fun t w _ p => (k t w p).1) rev

theorem unowed (l : LastPaid A q m H) (t : 0 < H.deg) :
    (rendered A q ((T).owed q m H)).map (rankSlot τ) = (T).owed q m H := by
  have k := (pr.tables.local_names pr.legal).owed s o sib (empty_ok _ _) z l t
  exact rendered_back ((owed_named s o sib (empty_ok _ _) z l t).wider (Table.lt l.paid.1))
    (fun a w _ p => (k a w p).1) rev

theorem unlimit (l : LastPaid A q m H) (t : 0 < H.deg) {a : Amount} {D : List Coin}
    (e : (T).owed q m H = mark m a :: D) :
    (byRankLimit S A q H a).map (letter (rankPacket τ)) = aboveLimit S A q H a := by
  have c := pr.tables.local_names pr.legal
  rw [byRankLimit,List.map_map];apply map_self
  intro b y
  have f : LetterNames A S useName q b := by
    rcases credit_mem y with w|w
    · obtain ⟨h,v,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (reduced_mem w))
      have p := (row_bit.mp v).1
      by_cases u : secondRow < h
      · exact c.nominal (s.supplied o z p u).2
      have v : h.q < 2 := by rcases s.low o p (le_of_not_gt u) with rfl|rfl <;> decide
      rw [chargedRow,Sheet.nominal,s.bare_price o S q v]
      split <;> exact c.pure _ _
    obtain rfl := List.mem_singleton.mp w
    exact c.owed s o sib (empty_ok _ _) z l t (mark m b) (by change mark m b ∈ (T).owed q m H; rw [e];exact List.mem_cons_self)
  have w := packet_back (σ:=(pathOf A q).idxOf) (τ:=τ) (K:=(ofLex b).2) (fun i u => rev (f u).1)
  simp only [Function.comp_apply,letter,ofLex_toLex,w];rfl

omit rev pr in
theorem bare_real (R : Receipts Invoice) (k : total R A q = total T A q)
    (u : aboveBare R A q = aboveBare T A q) :
    ∃ r i, Pays (col A q) secondRow i ∧
      BarePair (pureFee 0) (pureFee 0) r i (total R A q) (aboveBare R A q) := by
  obtain ⟨r,i,_,a,y⟩ := s.bare o z sib (empty_ok A (priceSheet A K))
  rw [s.bare_price o S _ (show ground.q < 2 by decide),s.bare_price o S _ (show secondRow.q < 2 by decide)] at y
  rw [k,u];exact ⟨r,i,a,y⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
