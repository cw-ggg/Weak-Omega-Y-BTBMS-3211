import R5ZRate
/-! 原生两个严格号的一个共同收费接口。只限制首差以前的旧费以及新方的首差行。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Failure.Bill
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
variable {α : Type} [LinearOrder α] {X Y L R U : List ℕ} {q j r d m : ℕ}
    {H g : Addr} {A B : Table}

structure Difference (X Y L R : List ℕ) (q : ℕ) (U : List ℕ) : Prop where
  before : X = L ++ R
  after : Y = L ++ q::U
  old : ∀ i ∈ R, i < q

theorem difference (a : Desc X) (v : X < Y) : ∃ L R q U, Difference X Y L R q U := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => exact (lt_irrefl _ v).elim
    | cons q U => exact ⟨[],[],q,U,rfl,rfl,by simp⟩
  | cons i X ih =>
    cases Y with
    | nil => exact (List.not_lt_nil _ v).elim
    | cons k Y =>
      rcases List.cons_lt_cons_iff.mp v with u|⟨rfl,u⟩
      · refine ⟨[],_,k,Y,rfl,rfl,?_⟩
        intro m h
        rcases List.mem_cons.mp h with rfl|h
        · exact u
        exact (a.le h).trans_lt u
      obtain ⟨L,R,q,U,f⟩ := ih a.tail u
      exact ⟨i::L,R,q,U,congrArg (i :: ·) f.before,congrArg (i :: ·) f.after,f.old⟩

theorem Difference.order (w : Difference X Y L R q U) {u v : Rate α}
    (front : reduce (raw u 0 L) = reduce (raw v 0 L)) (fresh : v L.length q ≠ []) :
    reduce (raw u 0 X) < reduce (raw v 0 Y) := by
  rw [w.before,w.after,raw_append,raw_append,reduce_split,reduce_split,front,Nat.zero_add]
  exact credit_strict _ (larger w.old fresh)

theorem Difference.cut [OrderBot α] (w : Difference X Y L R q U) {u v : Rate α} {K J : α}
    (front : reduce (raw u 0 L) = reduce (raw v 0 L)) (fresh : v L.length q ≠ [])
    (early : Early K (reduce (raw u 0 L))) (le : K ≤ J) :
    cutTail K (reduce (raw u 0 X)) < cutTail J (reduce (raw v 0 Y)) := by
  rw [w.before,w.after,raw_append,raw_append,reduce_split,reduce_split,← front,Nat.zero_add,
    credit_strict_compare early le]
  exact larger_cut w.old fresh

/-- 早格在 X 首差。旧方和新方都只取真实转交的付款行。 -/
theorem first_difference (w : Forecast A B q d j) (p : Entry A q d j r m H) (t : r+1 = j)
    (s : SlotMax A (r+1) r g) (l : H.tip r 0 ≤ g) (u : g < H)
    (s' : SlotMax A (r+1+d) (r+d) (g.map (OneY.Normalization.push q d))) :
    ∃ X Y L R k U, OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X ∧
      OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) Y ∧
      Difference X Y L R k U ∧ k < q := by
  obtain ⟨c,c',f⟩ := w.same_slot p.fromQ p.before p.left.paid p.old p.bound s l u s'
  obtain ⟨X,Y,a,b,h⟩ := w.high_strict p.fromQ p.before s.bit l f c c'
  obtain ⟨L,R,k,U,z⟩ := difference (trace_desc a) (h.resolve_left (fun x => x.1.ne t)).2
  have y := trace_limit b (fun ⦃_ _⦄ h p => c'.high p h)
  exact ⟨X,Y,L,R,k,U,a,b,z,y k (by rw [z.after];simp)⟩

/-- 升一处的首差父恰是 q，目标没有余段。 -/
theorem raised_difference {s : Expr} (w : First (code s) q d j) :
    let z := q+d
    ∃ (u : Expr) (m : ℕ) (L R : List ℕ), s.val.take (z+1) = s.val.take z ++ [m+1] ∧
      u.val = s.val.take z ++ [m+2] ∧ Local (code u) q ∧
      Difference (parents (code s) z) (parents (code u) z) L R q [] ∧ (∀ i ∈ L, q ≤ i) := by
  obtain ⟨u,m,_,L,R,a,b,g,_,_,x,y,f,l,_⟩ := raise_trace w
  exact ⟨u,m,L,R,a,b,g,⟨parents_eq x,parents_eq y,l⟩,f⟩

end R5Z.Failure.Bill
