import R5ZFeeCursorMove
/-! 真实递推的整段、隐项后可见段及逐列游标，采用同一命名。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
open Classical
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {f : α → β} {read : β → List ℕ} {stop stop' : ℕ → ℕ}
    {M : Sheet α} {N : Sheet β} {C : Cash α} {D : Cash β}
local notation "μ" => push q d

structure Observed (A B : Table) (q d : ℕ) (f : α → β) (R : Receipts α) (T : Receipts β)
    (stop stop' : ℕ → ℕ) : Prop where
  columns : ∀ ⦃x⦄, q < x → x ≤ q+d → MovesAt q d f (total R A x) (total T B (x+d))
  gross : charged T B (q+d) = (charged R A q).map (List.map (shift q d f))
  publicFees : FeeStar.visible T B (q+d) stop' = (FeeStar.visible R A q stop).map (List.map (shift q d f))
  hidden : ∀ ⦃x⦄, q < x → x ≤ q+d → (Skipped B (q+d) T.plus stop' (x+d) ↔ Skipped A q R.plus stop x)
  readHigh : ∀ ⦃x⦄, q < x → x ≤ q+d → ∀ H, laterCharge T B (x+d) (H.map (push q d) ≤ ·) =
    (laterCharge R A x (H ≤ ·)).map (shift q d f)

local notation "leftBook" => book A M C
local notation "rightBook" => book B N D

theorem book_observed (p : Pricing A B q d h leftBook rightBook f read)
    (cash : CashMoves A q d M.plus f C D) (k : Cuts q d M.plus N.plus stop stop') :
    Observed A B q d f leftBook rightBook stop stop' := by
  have a := p.width
  have b := p.width'
  have s := p.copy.slide
  rw [← a] at s
  have e : B.n = A.n+d := by omega
  have col : ∀ ⦃x⦄, q < x → x ≤ q+d → MovesAt q d f (total leftBook A x) (total rightBook B (x+d)) := by
    intro i l r
    exact point_move p.localFee.rename.strict ((book_inputs p cash l r).receipt p.localFee.rename p.copy
      (p.copy.point a b l r) r p.accept p.order)
  refine ⟨col,charged_eq p.copy a b p.localFee.rename p.accept p.order ?_,?_,
    fun ⦃_⦄ u l => p.copy.skipped_eq a b k u l,?_⟩
  · intro i m
    obtain ⟨t,v⟩ := mem_sites.mp m
    exact book_inputs p cash v.left (by omega)
  · rw [FeeStar.visible,FeeStar.visible,e,sites_shift s,List.filter_map,List.map_map,List.map_map]
    have eq : ((sites A q A.n).filter ((fun j => decide (¬Skipped B (q+d) (rightBook).plus stop' j)) ∘ (· + d))) =
        ((sites A q A.n).filter (fun j => decide (¬Skipped A q (leftBook).plus stop j))) := by
      apply List.filter_congr
      intro j y
      obtain ⟨t,v⟩ := mem_sites.mp y
      have r := p.copy.skipped_eq a b k v.left (by omega)
      simp only [Function.comp_apply,book,r];rfl
    rw [eq]
    apply List.map_congr_left
    intro i t
    obtain ⟨u,w⟩ := mem_sites.mp (List.mem_filter.mp t).1
    exact (col w.left (by omega)).word
  intro x l t H
  exact after_shift H (book_inputs p cash l t) p.localFee.rename p.copy (p.copy.point a b l t) t p.accept p.order
end
end R5Z.Fee
