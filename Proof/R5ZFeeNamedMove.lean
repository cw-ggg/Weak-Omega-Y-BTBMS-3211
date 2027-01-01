import R5ZFeePublicNames
/-! 同一份星号片的次行名表与公开实槽。只筛出跨入公用层且未被隐藏的位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {f : α → β} {stop stop' : ℕ → ℕ} {R : Receipts α} {T : Receipts β}
    {M : Sheet α} {N : Sheet β} {C : Cash α} {D : Cash β}
local notation "μ" => push q d

def publicSites (R : Receipts α) (A : Table) (q : ℕ) (stop : ℕ → ℕ) :=
  (sites A q A.n).filter fun i => decide (A publicRow 2 i ∧ ¬ Skipped A q R.plus stop i)

def publicFees (R : Receipts α) (A : Table) (q : ℕ) (stop : ℕ → ℕ) :=
  (publicSites R A q stop).map (published R A stop secondRow)

theorem kept_copy (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (u : Publication A B q d f R T stop stop') :
    publicSites T B (q+d) stop' = (publicSites R A q stop).map (· + d) := by
  have s := w.slide
  rw [← a] at s
  have y : B.n = A.n+d := by omega
  rw [publicSites,publicSites,y,sites_shift s,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i k
  obtain ⟨v,t⟩ := mem_sites.mp k
  have l : i ≤ q+d := by omega
  simp only [Function.comp_apply,public_copy w p e t.left l,u.ordinary.hidden t.left l]

theorem fees_copy (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (u : Publication A B q d f R T stop stop') :
    publicFees T B (q+d) stop' = (publicFees R A q stop).map (List.map (shift q d f)) := by
  rw [publicFees,publicFees,kept_copy w p e a b u,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i k
  obtain ⟨v,t⟩ := mem_sites.mp (List.mem_filter.mp k).1
  have l : i ≤ q+d := by omega
  have z := (u.single t.left l secondRow).word
  rw [second_fixed p] at z;exact z

omit [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β] in
theorem source_named {P : List (Slot α)} {X : List (Slot β)}
    (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (a : Anchors A) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x)
    (u : X = P.map (shift q d f)) (v : Named B (x+d) (x+d) X) : Named A x x P := by
  intro t m
  obtain ⟨y,b⟩ := v _ (u.symm ▸ List.mem_map_of_mem (f:=shift q d f) m)
  change μ (ofLex t).1 < x+d at y
  have v0 : (ofLex t).1 < x := (pushMono q d).lt_iff_lt.mp (y.trans_eq (push_right k.le).symm)
  exact ⟨v0,path_mem.mpr ⟨v0,(enabled_copy w p e a k l z).mp (path_mem.mp b).2⟩⟩

structure Served (A B : Table) (q d : ℕ) (f : α → β) (R : Receipts α) (T : Receipts β)
    (stop stop' : ℕ → ℕ) : Prop where
  all : Publication A B q d f R T stop stop'
  positions : publicSites T B (q+d) stop' = (publicSites R A q stop).map (· + d)
  visible : publicFees T B (q+d) stop' = (publicFees R A q stop).map (List.map (shift q d f))
  names : ∀ ⦃x⦄, q < x → x ≤ q+d → A publicRow 2 x →
    (pathOf B (x+d)).filter (fun i => decide (i < q ∨ q+d ≤ i)) = (pathOf A x).map (push q d) ∧
    Named A x x (published R A stop secondRow x) ∧
    Named B (x+d) (x+d) (published T B stop' secondRow (x+d)) ∧
    MovesAt q d f (published R A stop secondRow x) (published T B stop' secondRow (x+d))

theorem served (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (s : Anchors A) (v : N.Siblings B)
    (y : Admissible B N D) (u : Publication A B q d f R (book B N D) stop stop') :
    Served A B q d f R (book B N D) stop stop' := by
  refine ⟨u,kept_copy w p e a b u,fees_copy w p e a b u,?_⟩
  intro x k l z
  have t := u.single k l secondRow
  rw [second_fixed p] at t
  have right := published_named (s.same w.same (p.trans_lt w.last.earlier)) w.ord v y
    ((public_copy w p e k l).mpr z) le_rfl stop'
  exact ⟨path_move w p e s k l z,source_named w p e s k l z t.word right,right,t⟩
end
end R5Z.Fee
