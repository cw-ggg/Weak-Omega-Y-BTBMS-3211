import R5ZFeeRecordRange
/-! 对每枚副列根按物理列数恢复去根的真实底树区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h : Addr} {s : Symbol} {U X Y : Word} {V : List Word}

structure RootRange (A : Table) (s : Symbol) (x y : ℕ) : Prop where
  starts : records A x = s
  nonempty : x < y
  bound : y ≤ A.n
  span : ∀ i, A.BelowCol x i ↔ x < i ∧ i < y

theorem RootRange.unique {z : ℕ} (p : RootRange A s x y) (q : RootRange A s x z) : y = z := by
  apply le_antisymm
  · exact le_of_not_gt fun h => lt_irrefl _ ((q.span _).mp ((p.span _).mpr ⟨q.nonempty,h⟩)).2
  exact le_of_not_gt fun h => lt_irrefl _ ((p.span _).mp ((q.span _).mpr ⟨p.nonempty,h⟩)).2

theorem after_drop (A : Table) (x n : ℕ) : (after A x).drop n = after A (x+n) := by
  refine List.ext_getElem (by rw [List.length_drop,after_len,after_len];omega) ?_
  intro i _ _
  rw [List.getElem_drop,real,real];congr 1;omega

theorem root_range (o : A.Ordered) (l : x < A.n) (b : records A x = s)
    (e : after A x = U ++ X) (v : ∀ a ∈ U, s < a) (z : ∀ a W, X = a :: W → a ≤ s) :
    RootRange A s x (x+1+U.length) := by
  have t := after_len (A:=A) (p:=x)
  rw [e,List.length_append] at t
  refine ⟨b,by omega,by omega,fun i => ?_⟩
  rw [below_record_iff o]
  constructor
  · rintro ⟨k,m⟩
    refine ⟨k,lt_of_not_ge fun a => ?_⟩
    have u := m _ (by omega) a
    have f : ∃ W, X = records A (x+1+U.length) :: W := by
      have h := Table.bound ((first_above o k m).choose_spec)
      have y : U.length < (after A x).length := by rw [after_len];omega
      have c := real y
      cases X with
      | nil => simp [e] at y
      | cons j W =>
        simp only [e] at c
        rw [List.getElem_append_right le_rfl] at c
        simp only [Nat.sub_self,List.getElem_cons_zero] at c
        exact ⟨W,by rw [← c]⟩
    exact u.not_ge ((z _ _ f.choose_spec).trans_eq b.symm)
  rintro ⟨k,a⟩
  refine ⟨k,fun j h c => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  have w : n < U.length := by omega
  have f : n < (after A x).length := by rw [e,List.length_append];omega
  have y := real f
  simp only [e] at y
  rw [List.getElem_append_left w] at y
  change records A x < records A (x+1+n)
  rw [b,← y];exact v _ (List.getElem_mem _)

def ranges (x : ℕ) (V : List Word) : List (ℕ × ℕ) :=
  List.rec (motive:=fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun U _ rest i => (i,i+1+U.length) :: rest (i+1+U.length)) V x

theorem ranges_size (x : ℕ) (V : List Word) : (ranges x V).length = V.length := by
  induction V generalizing x with
  | nil => rfl
  | cons U V ih => exact congrArg Nat.succ (ih _)

theorem spread_range (o : A.Ordered) (e : after A f = splice s (U::V) X) (p : Spread s (U::V) X) :
    RootRange A s (f+1) (f+1+1+U.length) ∧ after A (f+1+U.length) = splice s V X := by
  rw [splice_cons] at e
  have l : f+1 < A.n := by have := after_len (A:=A) (p:=f);rw [e,List.length_cons] at this;omega
  rw [after_cons l,List.cons.injEq] at e
  refine ⟨root_range o l e.1 e.2 (p.body _ List.mem_cons_self) p.drop.start,?_⟩
  rw [← after_drop,e.2,List.drop_left]

theorem ranges_real (o : A.Ordered) (e : after A f = splice s V X) (p : Spread s V X) :
    ∀ z ∈ ranges (f+1) V, RootRange A s z.1 z.2 := by
  induction V generalizing f with
  | nil => intro _ v;contradiction
  | cons U V ih =>
    obtain ⟨a,b⟩ := spread_range o e p
    intro z v
    rcases List.mem_cons.mp v with rfl|v
    · exact a
    rw [Nat.add_right_comm (f+1) 1 U.length] at v
    exact ih b p.drop _ v
end
end R5Z.Fee
