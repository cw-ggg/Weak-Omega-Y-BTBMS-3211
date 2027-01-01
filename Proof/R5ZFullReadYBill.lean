import R5ZFullReadYOrder
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale Table
open R5Z R5Z.Fee R5Z.Failure.FeeStar
variable {i j n q : ℕ} {g : Addr} {a : Row}

def path (i : ℕ) := List.range' 2 (i+1)

theorem here (i : ℕ) : i+2 ∈ path i := List.mem_range'_1.mpr ⟨by omega,by omega⟩

theorem index (i : ℕ) : (path i).idxOf (i+2) = i := by
  have l : i+2 ∉ List.range' 2 i := by simp [List.mem_range'_1];omega
  rw [path,List.range'_1_concat,Nat.add_comm 2 i,List.idxOf_append_of_notMem l];simp

theorem deg_bound (a : Active i g) : g.q ≤ i ∨ g = secondRow := by
  rcases a with rfl|rfl|⟨j,_,l,rfl|rfl⟩|⟨j,k,_,_,l,rfl⟩
  · exact .inl (Nat.zero_le _)
  · exact .inr rfl
  all_goals exact .inl l

theorem one_high (a : Active i g) (p : 0 < g.deg) : g.deg = 1 := by
  rcases a with rfl|rfl|⟨j,_,_,rfl|rfl⟩|⟨j,k,_,_,_,rfl⟩ <;> first | rfl | exact (Nat.not_lt_zero _ p).elim

/-- 每个零次价格在归约前没有双宿主。 -/
theorem low_cost (l : i < n) (m : Active (i+2) g) :
    ∃ c, price (spine n) (path i) g = some (0,c) := by
  have w : g.q ≤ i+2 := by rcases deg_bound m with h|rfl;exact h;exact Nat.succ_le_succ (Nat.zero_le _)
  rw [price];dsimp only
  by_cases u : g.q < 2
  · simp only [atCol,if_pos (show g.q+1 < 3 by omega)];exact ⟨0,rfl⟩
  obtain ⟨j,e⟩ : ∃ j, g.q = j+2 := ⟨g.q-2,by omega⟩
  rw [e,spine_at (by omega : j < n)]
  cases z : issue (line (j+2)) g with
  | none => exact ⟨0,rfl⟩
  | some a =>
    obtain ⟨h,r⟩ := a
    have v := List.mem_reverse.mp (List.mem_of_find?_eq_some z)
    obtain ⟨k,rfl⟩ := line_mem.mp v
    have z1 := List.find?_some z
    have d := one_high k (of_decide_eq_true z1).1
    have p : j+2 ∈ path i := List.mem_range'_1.mpr ⟨by omega,by omega⟩
    simp [guard,p,d,liftCost];split <;> exact ⟨_,rfl⟩

theorem last_cost (l : i < n) :
    price (spine n) (path i) (bare (i+2) 0) =
    some (if i+1 < n then highest i else (0,1)) := by
  have v : issue (line (i+2)) (bare (i+2) 0) = some (bare (i+2) 1,i+2) := by
    obtain ⟨xs,s⟩ := List.getLast?_eq_some_iff.mp (last i)
    rw [issue,s,List.reverse_append,List.reverse_singleton,List.singleton_append,List.find?_cons]
    simp [bare,Addr.deg,base,Addr.q]
  have z : plus (spine n) (i+3) = decide (i+1 < n) := by
    rcases (show i+1 ≤ n from l).eq_or_lt with rfl|t
    · rw [plus,spine_end,decide_eq_false (lt_irrefl _)];rfl
    rw [all_plus t,decide_eq_true t]
  simp only [price,show (bare (i+2) 0).q = i+2 from rfl,spine_at l,v]
  simp [guard,here,index,last,z,liftCost,show (bare (i+2) 1).deg = 1 from rfl]

theorem map_some {X Z : Type} {f : X → Option Z} {u : X → Z} {xs : List X}
    (h : ∀ x ∈ xs, f x = some (u x)) : xs.mapM f = some (xs.map u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h x List.mem_cons_self,ih (fun y m => h y (.tail _ m))];rfl

def quote (n i : ℕ) (e : Row) : Cost :=
  if e.1.deg = 0 then (price (spine n) (path i) e.1).getD (0,0) else (e.1.deg,0)

def billed (n i : ℕ) (e : Row) := (i+2,quote n i e)

def initial (i : ℕ) := header (i+2) ++ body (i+2) i ++ [(bare (i+2) 0,i+2)]

theorem end_eq (i : ℕ) : line (i+2) = initial i ++ [(bare (i+2) 1,i+2)] := by
  rw [finish,initial,List.append_assoc _ [_] [_]];rfl

theorem filtered (i n : ℕ) :
    (line (i+2)).filter (fun a => decide (a.1.deg = 0 ∨ a.1 ≠ bare (i+2) 1 ∧
      ((bare (i+2) 1).deg = 0 ∨ a.1 ≤ base (bare (i+2) 1) (i+2) ∨ plus (spine n) (i+3)))) =
    initial i := by
  have u := line_asc (i+2)
  rw [finish,List.pairwise_append] at u
  rw [finish,List.filter_append]
  congr 1
  · apply List.filter_eq_self.mpr
    intro a m
    have t : a.1 < bare (i+2) 0 := u.2.2 a m _ List.mem_cons_self
    have h : base (bare (i+2) 1) (i+2) = bare (i+2) 0 := if_neg (lt_irrefl _)
    exact decide_eq_true (.inr ⟨(t.trans (bare_mono _ Nat.zero_lt_one)).ne,.inr (.inl (h.symm ▸ t.le))⟩)
  simp [bare,Addr.deg]

theorem all_entries (l : i < n) :
    entries (spine n) (i+3) (path i) (line (i+2)) = some ((initial i).map (billed n i)) := by
  simp only [entries,last,Option.bind_eq_bind,Option.bind_some,filtered]
  apply map_some
  rintro ⟨h,j⟩ m
  have v : (h,j) ∈ line (i+2) := by rw [end_eq];exact List.mem_append_left _ m
  obtain ⟨u,rfl⟩ := line_mem.mp v
  obtain ⟨c,t⟩ := low_cost l u
  by_cases z : h.deg = 0 <;> simp [billed,quote,t,z]

def deltaFee (i : ℕ) : ℕ × Cost := (i,1,0)

def rest (n i : ℕ) : Fees :=
  if i+1 < n then [(i+2,highest i),deltaFee (i+2)] else [(i+2,0,1)]

theorem all_receive (l : i < n) :
    receive (spine n) (i+3) 2 (path i) =
      some (((body (i+2) i).map (billed n i)) ++ rest n i) := by
  simp only [receive,spine_at l,all_entries l,all_amount l,Option.bind_eq_bind,Option.bind_some]
  rw [initial,List.map_append,List.map_append]
  change some (((body (i+2) i).map (billed n i) ++ [billed n i (bare (i+2) 0,i+2)]) ++ _) = _
  simp only [billed,quote,show (bare (i+2) 0).deg = 0 from rfl,if_true,last_cost l,Option.getD_some,
    List.append_assoc,rest]
  split <;> rfl
end R5ZFullReadY
