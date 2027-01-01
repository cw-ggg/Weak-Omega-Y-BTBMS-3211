import R5ZPhysTouch

/-! 由 `InL` 的实路径和已扫前段，排除前额测试错过首个实际触点。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {E : Forest} {c o : ColAddr} {g : Port} {m : Scope} {S : Stack} {B : List ℕ}
  {C : Column} {x i p q : ℕ} {R : Row Key} {W : List Key} {y : ℕ × Key}

theorem at_real_slot (slot : R[i]? = some y) :
    (g.gate m).test (R.take i) (toLex y) = true ↔
      cutQuery (keys R) i < g.low ∧ Contact g m R i := by
  have h := (List.getElem?_eq_some_iff.mp slot)
  have before (i : ℕ) : amount (R.take i) = cutQuery (keys R) i := by rw [amount,keys,List.map_take];rfl
  have rep : R.take i ++ [y] = R.take (i+1) := by rw [← List.take_append_getElem h.1,h.2]
  rw [Gate.test,Bool.and_eq_true,decide_eq_true_eq]
  change m.live y.1 = true ∧ amount (R.take i) < g.low ∧ g.low ≤ amount (R.take i ++ [y]) ∧
    amount (R.take i ++ [y]) ≤ g.s ↔ _
  rw [before,rep,before,Contact,PhysBT.parent,slot,Option.map_some]
  simp only [due,Option.some.injEq]
  constructor
  · rintro ⟨u,b,t⟩;exact ⟨b,⟨_,rfl,u⟩,t⟩
  rintro ⟨b,⟨p,rfl,u⟩,t⟩;exact ⟨u,b,t⟩

theorem first_hit (v : InL E) (s : StackAt E c S) (a : Back g S m B) (shape : Masks S B)
    (now : ∀ p ∈ B, HostShape p (raw E c)) (slot : (row E c)[i]? = some y)
    (earlier : ∀ j < i, ¬ Contact g m (row E c) j) :
    (g.gate m).test ((row E c).take i) (toLex y) = true ↔ Contact g m (row E c) i := by
  rw [at_real_slot slot]
  exact ⟨And.right,fun t => ⟨first_below v s a shape now t earlier,t⟩⟩

theorem scanned {Y : Fees Forest} {u : Fee Forest} {f : Column → Stop (Fee Forest)}
    (seen : Pass.scan f C Y = none) (r : Y[i]? = some u) :
    (f (C ++ unpack (Y.take i))).cut u = none := by
  induction Y generalizing i C with
  | nil => simp at r
  | cons y Z ih =>
    cases e : (f C).cut y with
    | some z => rw [Pass.yes e] at seen;contradiction
    | none =>
      rw [Pass.no e,Option.map_eq_none_iff] at seen
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero,Option.some.injEq] at r
        rw [← r,List.take_zero,show unpack [] = [] from rfl,List.append_nil];exact e
      | succ i =>
        have eq : C ++ unpack ((y::Z).take (i+1)) = (C ++ [ofLex y]) ++ unpack (Z.take i) := by
          simp [unpack]
        rw [eq];exact ih seen r

theorem line_clear (v : InL E) (s : StackAt E c S) (a : Back g S m B) (shape : Masks S B)
    (now : ∀ p ∈ B, HostShape p (raw E c)) (n : ℕ)
    (no : (line g m (protect g n m.inner)).cut (tokens (raw E c)) = none) :
    Excluded g m (row E c) := by
  have pos := s.len.symm.trans a.len
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro b
    obtain ⟨q,z,_⟩ := b.1
    obtain ⟨y,t,_⟩ := Option.map_eq_some_iff.mp z
    have test := (first_hit v s a shape now t ih).mpr b
    rw [row,priceRow,List.getElem?_map] at t
    obtain ⟨⟨p,H⟩,get,rfl⟩ := Option.map_eq_some_iff.mp t
    have h : (tokens (raw E c))[i]? = some (toLex (p,H)) := by rw [tokens,List.getElem?_map,get];rfl
    have k := scanned (f := payment g m (protect g n m.inner)) (C := []) no h
    have e : [] ++ unpack ((tokens (raw E c)).take i) = (raw E c).take i := by
      simp [unpack,tokens,← List.map_take,Function.comp_def]
    rw [e] at k
    change ((inside g m (protect g n m.inner) ((raw E c).take i) p).cut H).map (fee p) = none at k
    rw [row,priceRow,← List.map_take,pos] at test
    change (g.gate m).test (priceRow m.z ((raw E c).take i)) (fee p (relKey m.z H)) = true at test
    rw [paid n a.good,if_pos test] at k
    contradiction

theorem continued (std : IsStd E) (s : StackAt E c S) (a : Back g S m B) (shape : Masks S B)
    (now : ∀ p ∈ B, HostShape p (raw E c)) (n : ℕ)
    (no : (line g m (protect g n m.inner)).cut (tokens (raw E c)) = none) :
    Back g (S ++ [raw E c]) (advance g m (tokens (raw E c))) B := by
  apply a.after
  rw [← a.len,s.len]
  exact line_clear (std_inL std) s a shape now n no

end R5Z.Phys.Protect
