import R5ZPhysMatch

/-! 直接高根真实账单、未屏蔽的水平扫描及内价上的遮罩传递。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {E : Forest} {c o : ColAddr} {g : Port} {m : Scope} {S : Stack} {B : List ℕ}
  {C : Column} {x i p q : ℕ} {R : Row Key} {W : List Key} {y : ℕ × Key}

theorem over_first (t : Above g.x g.s m.z C) :
    tokens (bill g.x g.s) < tokens (priceRow m.z C) := by
  obtain ⟨n,p,a,k,w⟩ := t
  rcases k.eq_or_lt with rfl|l
  · obtain ⟨U,⟨T,r⟩,lt⟩ := over_bill n (w rfl)
    rw [← r]
    simpa using higher_bill (p := g.x) (R := []) (by simp) lt T
  obtain ⟨u,V,z⟩ := (head_iff _ _).mp a
  rw [z]
  cases g.s with
  | nil => exact List.nil_lt_cons _ _
  | cons h W => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl l))

theorem root_test (h : m.good g.x) (t : Above g.x g.s m.z C) :
    ahead g m (tokens C) ↔ ¬ bill g.x g.s <+: priceRow m.z C := by
  have e : unpack (tokens C) = C := by simp [unpack,tokens,Function.comp_def]
  simpa only [e,ahead] using high_iff (Y := tokens C) h (by rw [e]; exact over_first t)

theorem no_old_masks (S : Stack) : Masks S [] := by simp [Masks]

theorem grow_masks (a : Masks S B) (now : ∀ p ∈ B, HostShape p C) :
    Masks (S ++ [C]) B := by
  intro q l p j k
  rw [List.length_append,List.length_singleton] at l
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|l
  · rw [List.getElem?_append_right le_rfl,Nat.sub_self];exact now p j
  rw [List.getElem?_append_left l];exact a q l p j k

theorem enter_masks (a : Masks S B) (now : ∀ p ∈ B, HostShape p C) :
    Masks (S ++ [C]) (S.length::B) := by
  intro q l p j k
  rcases List.mem_cons.mp j with rfl|j
  · rw [List.length_append,List.length_singleton] at l;omega
  exact grow_masks a now q l p j k

/-- 入口规则不需要通用路径假设。每个完整列作为下一列的实际可见前栈。 -/
theorem horizontal_first (std : IsStd E) (s : StackAt E c S) (a : Back g S m [])
    (slot : (row E c)[i]? = some y) (earlier : ∀ j < i, ¬ Contact g m (row E c) j) :
    (g.gate m).test ((row E c).take i) (toLex y) = true ↔ Contact g m (row E c) i :=
  first_hit (std_inL std) s a (no_old_masks _) (by simp) slot earlier

theorem horizontal_next (std : IsStd E) (s : StackAt E c S) (a : Back g S m []) (n : ℕ)
    (no : (line g m (protect g n m.inner)).cut (tokens (raw E c)) = none) :
    Back g (S ++ [raw E c]) (advance g m (tokens (raw E c))) [] :=
  continued std s a (no_old_masks _) (by simp) n no

end R5Z.Phys.Protect
