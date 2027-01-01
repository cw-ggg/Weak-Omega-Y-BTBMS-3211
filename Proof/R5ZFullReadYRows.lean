import R5ZYLiftPosition
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale Table Machine OmegaY.Expansion.Dynamics
open R5Z R5Z.OY R5Z.Failure.FeeStar R5ZStableScanY R5ZStableEntryY

/-- 在每条实际地址上保留最晚付款父，再按地址严格递增排列。 -/
def emit (c : Col) : List Row :=
  (c.filter fun p => c.all fun q => decide (p.1 = q.1 → q.2 ≤ p.2)).dedup.insertionSort
    (fun a b => a.1 ≤ b.1)

def eventsAt (y : Y) (x : ℕ) : List Row :=
  if x < y.length then emit ((CrownThin.input y).cols x) else []

theorem emit_eq {A : Table} {x : ℕ} {c : Col} (r : Reads A x c) : emit c = rows A x := by
  have m (p : Row) : p ∈ emit c ↔ p ∈ rows A x := by
    obtain ⟨h,i⟩ := p
    simp only [emit,List.mem_insertionSort,List.mem_dedup,List.mem_filter,List.all_eq_true,
      decide_eq_true_eq,mem_rows]
    constructor
    · rintro ⟨v,t⟩; exact ⟨r.mp v,fun ⦃j⦄ w => t (h,j) (r.mpr w) rfl⟩
    rintro ⟨v,t⟩;refine ⟨r.mpr v,?_⟩;rintro ⟨g,j⟩ w e;change h = g at e;subst g;exact t (r.mp w)
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  refine List.Pairwise.eq_of_mem_iff ?_ (rows_asc _ _) m
  letI : Std.Total (fun a b : Row => a.1 ≤ b.1) := ⟨fun a b => le_total _ _⟩
  letI : IsTrans Row (fun a b : Row => a.1 ≤ b.1) := ⟨fun _ _ _ => le_trans⟩
  have d : (emit c).Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)
  have l : (emit c).Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_insertionSort _ _
  apply (l.and d).imp_of_mem
  rintro ⟨h,i⟩ ⟨g,j⟩ a b ⟨le,ne⟩
  apply lt_of_le_of_ne le
  intro e;change h = g at e;subst g
  have v := mem_rows.mp ((m _).mp a)
  have w := mem_rows.mp ((m _).mp b)
  exact ne (Prod.ext rfl (le_antisymm (w.2 v.1) (v.2 w.1)))

theorem actual_rows (s : Expr) (x : ℕ) : eventsAt s.val x = rows (code s) x := by
  rw [eventsAt];split
  next a => exact emit_eq ((quickInput_ok s).shows (by rw [code_n];exact a))
  next a =>
    symm;apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun _ m => a ((Table.bound (mem_rows.mp m).1).trans_eq (code_n _))

open R5ZYLiftPosition R5ZZoneYRun

def headRows : List Row := [(stem 0,2),(stem 1,2),(stem 2,2),(extra 2,2)]
def lastRows (p : Bool) : List Row :=
  [(stem 0,3),(stem 1,3),(stem 2,3),((extra 2).tip 3 0,3),(extra 2,3),(stem 3,3)] ++
  if p then [(extra 3,3)] else []

theorem pair_rows (p : Bool) :
    eventsAt (fullHead (block p.toNat)) 3 = headRows ∧
    eventsAt (fullHead (block p.toNat)) 4 = lastRows p := by
  obtain ⟨s,e,_,r⟩ := R5ZYLiftPosition.checked 2 (p.toNat+1) (by decide) (by cases p <;> decide)
  have v : fullHead (block p.toNat) = s.val := by rw [e];cases p <;> rfl
  have b : (code s).n = 5 := r.len.symm
  rw [v,actual_rows,actual_rows,←emit_eq (r.shows (j:=3) (by omega)),
    ←emit_eq (r.shows (j:=4) (by omega))]
  cases p <;> decide +kernel
end R5ZFullReadY
