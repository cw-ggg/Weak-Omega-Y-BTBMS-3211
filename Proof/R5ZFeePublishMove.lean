import R5ZFeeRangeMove
/-! 试写移号时，分别取未满私价、已降次的首低列及本列普通投影。 -/
set_option autoImplicit false
set_option maxHeartbeats 2150000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {f : α → β} {read : β → List ℕ} {stop stop' : ℕ → ℕ}
    {M : Sheet α} {N : Sheet β} {C : Cash α} {D : Cash β} {R : Receipts α} {T : Receipts β}
local notation "μ" => push q d
local notation "L" => book A M C
local notation "V" => book B N D

theorem published_move (p : Pricing A B q d h L V f read) (a : Admissible A M C) (e : Admissible B N D)
    (t : Cuts q d M.plus N.plus stop stop') (k : q < x) (l : x ≤ q+d) (p0 : 0 < q) (b : Addr) :
    published V B stop' (b.map (μ)) (x+d) = (published L A stop b x).map (shift q d f) := by
  have c := p.copy.point p.width p.width' k l
  have z := principal_copy p.copy p.width p.width' k l
  rw [published,published,z]
  cases y : principal A x with
  | none => exact read_more p a e k l b
  | some v =>
    obtain ⟨m,g⟩ := v
    have s := principal_iff.mp y
    have u := s.direct.2 c.root
    have r := t.sat x k l
    have h0 := Table.pos s.last.paid.1
    have lc := lower_copy p.copy p.width p.width' u k p0 h0
    have low := low_move (q:=q) (d:=d) h0 m
    rw [push_right u] at low
    change (V).plus (x+d) ↔ (L).plus x at r
    simp only [Option.map_some,push_right u]
    by_cases plus : (L).plus x
    · rw [if_pos plus,if_pos (r.mpr plus)]
      by_cases reduced : Lowered A x m g
      · have w := Table.bound reduced.1.bit
        rw [p.width] at w
        rw [if_pos reduced,if_pos (lc.mpr reduced),Nat.add_right_comm x d 1]
        exact read_more p a e (by omega) (by omega) b
      rw [if_neg reduced,if_neg (mt lc.mp reduced)]
      exact read_more p a e k l b
    rw [if_neg plus,if_neg (mt r.mp plus),t.ends x k.le l,low]
    exact private_move p a e k l u p0 b (Table.valid (owner_low s.last.paid.1 s.positive).1) _

def displayed (R : Receipts α) (A : Table) (q : ℕ) (stop : ℕ → ℕ) (b : Addr) :=
  ((sites A q A.n).filter fun i => decide (¬ Skipped A q R.plus stop i)).map (published R A stop b)

structure Publication (A B : Table) (q d : ℕ) (f : α → β) (R : Receipts α) (T : Receipts β)
    (stop stop' : ℕ → ℕ) : Prop where
  ordinary : Observed A B q d f R T stop stop'
  single : ∀ ⦃x⦄, q < x → x ≤ q+d → ∀ b : Addr,
    MovesAt q d f (published R A stop b x) (published T B stop' (b.map (push q d)) (x+d))
  sequence : ∀ b : Addr, displayed T B (q+d) stop' (b.map (push q d)) =
    (displayed R A q stop b).map (List.map (shift q d f))

theorem publication (p : Pricing A B q d h L V f read) (a : Admissible A M C) (e : Admissible B N D)
    (t : Cuts q d M.plus N.plus stop stop') (p0 : 0 < q) : Publication A B q d f L V stop stop' := by
  have ordinary := paid_observed p a e t
  refine ⟨ordinary,fun ⦃_⦄ k l b => point_move p.localFee.rename.strict (published_move p a e t k l p0 b),?_⟩
  intro b
  have s := p.copy.slide
  have width := p.width
  have width' := p.width'
  rw [← width] at s
  have u : B.n = A.n+d := by omega
  rw [displayed,displayed,u,sites_shift s,List.filter_map,List.map_map,List.map_map]
  have eq : ((sites A q A.n).filter ((fun j => decide (¬Skipped B (q+d) (V).plus stop' j)) ∘ (· + d))) =
      ((sites A q A.n).filter (fun j => decide (¬Skipped A q (L).plus stop j))) := by
    apply List.filter_congr
    intro j y
    obtain ⟨z,v⟩ := mem_sites.mp y
    have r := ordinary.hidden v.left (by omega)
    simp only [Function.comp_apply,r]
  rw [eq]
  apply List.map_congr_left
  intro i h
  obtain ⟨z,v⟩ := mem_sites.mp (List.mem_filter.mp h).1
  exact published_move p a e t v.left (by omega) p0 b
end
end R5Z.Fee
