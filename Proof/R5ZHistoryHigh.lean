import R5ZHistorySpace
/-! 对照 `physical.cpp` 的 `grade(c,z,x)` 和 `high`。先取同父前段，再累计。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d p z i : ℕ} {X A B P R T U S : Stack} {a b c : Column} {s Q : List Key}
    {D H F V E G J : Forest} {o y r : ColAddr}

def charge (x : ℕ) (R : Row Key) := amount (R.takeWhile (fun b => b.1 == x))

def TestHigh (x : ℕ) (s : List Key) (z : ℕ) (c : Column) :=
  (∃ p, PhysBT.parent (priceRow z c) 0 = some p ∧ x < p) ∨ s < charge x (priceRow z c)

theorem charge_over (R : Row Key) : s < charge x R ↔ Over R x s := by
  let M := R.takeWhile (fun b => b.1 == x)
  have sz : M.length ≤ R.length := (List.takeWhile_prefix _).length_le
  have eq : charge x R = cutQuery (keys R) M.length := by
    have y : M = R.take M.length := List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)
    rw [cutQuery,keys,← List.map_take,← y];rfl
  rw [eq]
  constructor
  · intro h
    have k : 0 < M.length := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad] at h
      exact List.not_lt_nil s h
    refine ⟨M.length-1,?_,by rw [due,Nat.sub_add_cancel k];exact h⟩
    intro j l
    obtain ⟨W,f⟩ := show M <+: R from List.takeWhile_prefix _
    have u : j < M.length := by omega
    have v : M[j].1 = x := beq_iff_eq.mp ((List.all_eq_true.mp
      (show M.all (fun b => b.1 == x) = true from List.all_takeWhile)) _ (List.getElem_mem u))
    rw [PhysBT.parent,← f,List.getElem?_append_left u,List.getElem?_eq_getElem u,Option.map_some,v]
  rintro ⟨j,f,h⟩
  apply h.trans_le (cutQuery_mono _ _)
  have k (r : Row Key) (n : ℕ) (b : ∀ k ≤ n, PhysBT.parent r k = some x) :
      n+1 ≤ (r.takeWhile (fun a => a.1 == x)).length := by
    induction n generalizing r with
    | zero =>
      cases r with
      | nil => have := b 0 le_rfl;contradiction
      | cons a r =>
        have y : a.1 = x := Option.some.inj (b 0 le_rfl)
        simp [y]
    | succ n ih =>
      cases r with
      | nil => have := b 0 (Nat.zero_le _);contradiction
      | cons a r =>
        have y : a.1 = x := Option.some.inj (b 0 (Nat.zero_le _))
        simp only [List.takeWhile_cons,y,beq_self_eq_true,ite_true,List.length_cons]
        exact Nat.succ_le_succ (ih r (fun k l => b (k+1) (Nat.succ_le_succ l)))
  exact k _ _ f

theorem high_iff : Above x s z c ↔ Noninc (tokens (priceRow z c)) ∧ TestHigh x s z c := by
  rw [Above,TestHigh,charge_over]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p,f,h,y⟩
    rcases h.eq_or_lt with h|h
    · exact .inr (y h)
    exact .inl ⟨_,f,h⟩
  rintro (⟨p,f,l⟩|u)
  · exact ⟨_,f,l.le,fun y => (l.ne y).elim⟩
  exact ⟨_,u.choose_spec.1 0 (Nat.zero_le _),le_rfl,fun _ => u⟩

theorem test_below (h : TestHigh x s z c) : PhysBT.below x c = true := by
  have l : ∃ p, PhysBT.parent (priceRow z c) 0 = some p ∧ x ≤ p := by
    rcases h with ⟨_,f,k⟩|u
    · exact ⟨_,f,k.le⟩
    exact ⟨_,((charge_over _).mp u).choose_spec.1 0 (Nat.zero_le _),le_rfl⟩
  obtain ⟨p,y,t⟩ := l
  cases c with
  | nil => contradiction
  | cons a c =>
    change some a.1 = some p at y
    simpa [PhysBT.below,Option.some.inj y] using t

def Scanned (x : ℕ) (s : List Key) (U : Stack) :=
  ∀ P c T, U = P ++ c::T → TestHigh x s (x+1+P.length) c

theorem high_below (h : Scanned x s U) : ∀ c ∈ U, PhysBT.below x c = true := by
  intro c m;obtain ⟨P,R,k⟩ := List.mem_iff_append.mp m
  exact test_below (h _ _ _ k)

theorem native_band (std : IsStd E) (a : StackAt E o A) (get : E.colAt o = some b)
    (sub : U <+: (Phys.body E o).cols) (h : Scanned A.length s U) : Band A.length s U := by
  intro P c T v
  obtain ⟨R,k⟩ := sub.trans (show (Phys.body E o).cols <+: follow E o from List.takeWhile_prefix _)
  rw [v,List.append_assoc,List.cons_append] at k
  obtain ⟨y,t,m,_⟩ := follow_place a get k.symm
  have n := native_order std y
  rw [← t.equation m,PhysBT.row,List.length_append,List.length_append,List.length_singleton] at n
  exact high_iff.mpr ⟨n,h _ _ _ v⟩

end R5Z.History
