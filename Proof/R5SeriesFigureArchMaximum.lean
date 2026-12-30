import R5SeriesFigureArchOptimal

/-! 每一步指标非增是实际闭段可继续代入的必要条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Grid (dbl)

theorem iterate_add (s q : Data) (n m : ℕ) : iterate (iterate s q n) q m = iterate s q (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ,ih,← Nat.add_assoc,iterate_succ s q (n+m)]

theorem Loop.proper (f : Loop K s c d) (h : Holds K (iterate s c n) q) :
    (roof (iterate s c n) q).2 < d.2 := by
  have e : ∃ i, 0 < i ∧ cols d = cols s ++ [R5PointAnchor.bare (i+1)] := by
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,k⟩ := f;exact ⟨_,k.pos,k.last⟩
  obtain ⟨i,g,k⟩ := e
  have m : ∃ cs, cols (roof (iterate s c n) q) = cols s ++ dbl 0 0 :: cs := by
    cases n with
    | zero => rw [h.columns,Fall.four_cols,List.append_assoc];exact ⟨_,rfl⟩
    | succ n =>
      obtain ⟨cs,y⟩ := f.stack.tail.pre n
      rw [shift,f.stack.head.columns,Fall.four_cols] at y
      rw [h.columns,Fall.four_cols,← y];simp only [List.append_assoc];exact ⟨_,rfl⟩
  obtain ⟨_,b0⟩ := m
  rw [← All.prior_iff,k,b0];apply All.prior.prepend
  rw [All.prior,List.map_cons,TBMS.Native.lexRun,All.below_bare g]

theorem Loop.no_more (f : Loop K s c d) (n : ℕ) : ¬Holds K (iterate s c n) (bump c) := by
  intro h
  have k := succ h (f.all n).cap
  obtain ⟨m,u⟩ := f.cofinal (.inl h.matched.rank) (f.proper h)
  have v := k.under m
  rw [← iterate_succ,iterate_add] at v
  exact u.not_ge (((f.order.monotone (by omega : m ≤ n+1+m))).trans v.le)

def AtLoop (K : ℕ) (s c : Data) := ∃ a d n, Loop K a c d ∧ s = iterate a c n

theorem AtLoop.holds (u : AtLoop K s c) : Holds K s c := by
  obtain ⟨_,_,_,f,rfl⟩ := u;exact f.all _

theorem AtLoop.allowed (u : AtLoop K s c) : Holds K s q ↔ Short K q ∧ q.2 ≤ c.2 := by
  refine ⟨fun h => ⟨h.cap,le_of_not_gt fun g => ?_⟩,fun ⟨m,l⟩ => u.holds.down m l⟩
  have w := u.holds.cap
  obtain ⟨_,_,_,f,rfl⟩ := u
  exact f.no_more _ (h.down w.bump (bump_le w h.cap g))

theorem AtLoop.move (u : AtLoop K s c) (d0 : Short K q) (l : q.2 ≤ c.2) : AtLoop K (roof s q) q := by
  rcases l.eq_or_lt with g|g
  · obtain rfl : q = c := Prod.ext ((d0.1.equal u.holds.cap.1).mpr g) g
    obtain ⟨a,d,n,f,rfl⟩ := u;exact ⟨a,d,n+1,f,rfl⟩
  have f := u.holds
  exact ⟨_,_,0,succ (f.down d0.bump (bump_le d0 f.cap g)) d0,rfl⟩

theorem first_loop (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2)
    (f : Short K c) (v : c.2 < (boundAt j r p q).2) : AtLoop K (roof (pack j r p q) c) c := by
  unfold boundAt at v;split at v
  · have k : AtLoop K (pack j r p q) q := ⟨_,_,0,immediate a0 g d0 l ‹_›,rfl⟩
    exact k.move f ((to_bump f d0).mp v)
  have b0 := marked a0 g d0 l
  obtain ⟨_,h,_,u,_⟩ := (high b0 ‹_›).above b0 (.inr f.1) v
  exact ⟨_,_,0,succ (h.down f.bump (bump_le f h.cap u)) f,rfl⟩

theorem in_loop (m : AtLoop K s c) (w : Walk s (bump c) ls z) (d0 : ∀ t ∈ ls, Short K t) :
    ∀ q, (c::ls).getLast? = some q → AtLoop K z q := by
  induction ls generalizing s c with
  | nil => cases w;simpa using m
  | cons a ls ih =>
    cases w with
    | more l r =>
      have k := d0 _ List.mem_cons_self
      exact ih (m.move k ((to_bump k m.holds.cap).mp l)) r (fun t h => d0 t (List.mem_cons_of_mem _ h))

theorem Seat.last (v : Seat K j r p q ls z) (e : ls.getLast? = some c) : AtLoop K z c := by
  cases ls with
  | nil => contradiction
  | cons a ls =>
    cases v.walk with
    | more l w =>
      have m := first_loop v.roof v.pos v.cap v.low (v.mem _ List.mem_cons_self) l
      exact in_loop m w (fun t h => v.mem t (List.mem_cons_of_mem _ h)) _ e

theorem Seat.allowed (v : Seat K j r p q ls z) (e : ls.getLast? = some c) :
    Holds K z t ↔ Short K t ∧ t.2 ≤ c.2 := (v.last e).allowed

end R5Series.Figure.Gate.Arch
