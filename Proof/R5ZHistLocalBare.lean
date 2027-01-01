import R5ZHistLocalUnit
/-! 对可见栈长、槽号双归纳。所有严格换父经过的列均比当前列早。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem bare_place (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b)
    (head : F.cols.head? = some [(A.length,Tree.empty)]) (v : Place (A.length+1) F B c G)
    (pay : PhysBT.parent (priceRow (A.length+1+B.length) c) i = some q) : A.length ≤ q := by
  induction d : B.length using Nat.strongRecOn generalizing B c G i q with
  | ind n ih =>
    subst n
    obtain ⟨y,t,g⟩ := inner_address st get m v
    have reach : ∀ z, A.length < z → z < (A ++ [b] ++ B).length → ∀ j q,
        PhysBT.parent (PhysBT.read (A ++ [b] ++ B) z) j = some q → A.length ≤ q ∧
          (A.length = q → due (PhysBT.read (A ++ [b] ++ B) z) j ≤ [Tree.empty]) := by
      intro z lo hi j q r
      have l : (A ++ [b]).length = A.length+1 := by simp
      have u := v
      rw [← l] at u
      obtain ⟨P,a,H,k,eq,at0⟩ := slot_place u (show (A ++ [b]).length ≤ z by omega) hi.le
      rw [List.getElem?_append_left hi] at at0
      rw [PhysBT.read,at0,Option.getD_some] at r ⊢
      rw [l] at k eq
      rw [eq] at r ⊢
      have less : P.length < B.length := by rw [List.length_append,l] at hi;omega
      exact ⟨ih _ less k r rfl,fun e => one_bound std st get m head k (e.symm ▸ r)⟩
    induction i generalizing q with
    | zero =>
      obtain ⟨_,e,l⟩ := inner_within std st get m _ _ _ v
      exact l.trans_eq (Option.some.inj (e.symm.trans pay))
    | succ i step =>
      have eq : priceRow (A.length+1+B.length) c = Phys.row E y := by
        rw [← t.equation g,List.length_append,List.length_append,List.length_singleton]
      have u := pay
      rw [eq,parent_row] at u
      have len := (List.getElem?_eq_some_iff.mp u).1
      have f := List.getElem?_eq_getElem (l := parents E y) (i := i) (by omega)
      have z := f
      rw [← parent_row,← eq] at z
      rcases (step z).eq_or_lt with l|l
      · rw [← l] at z
        obtain rfl := one_index z (one_bound std st get m head v z)
        obtain rfl := unit_sibling std st get m head v ((first_parent _).mp z)
        contradiction
      exact (g_above t reach (cutQuery_noninc _ _) (query_pos f) l (prior_g std f u)).le

theorem letter_lower (z x : ℕ) (v : ∀ B c G, Place z F B c G → ∀ p H, (p,H) ∈ c → x ≤ p)
    (d : ℕ) : ∀ e ∈ gwordAt d F, ∀ y : ℕ, BT.parent e = ↑y → x ≤ y := by
  induction t : sizeOf F using Nat.strongRecOn generalizing z F d with
  | ind n ih =>
    cases F with
    | node R =>
      have col (a : Column) (u : a ∈ R) : ∀ e ∈ gwordCol d a, ∀ y : ℕ, BT.parent e = ↑y → x ≤ y := by
        obtain ⟨P,T,rfl⟩ := List.mem_iff_append.mp u
        have slot (p : ℕ) (H : Forest) (m : (p,H) ∈ a) : x ≤ p ∧
            ∀ e ∈ gwordAt (d+1) H, ∀ y : ℕ, BT.parent e = ↑y → x ≤ y := by
          have lt : sizeOf H < n := by
            have u := List.sizeOf_lt_of_mem (show a ∈ P ++ a::T by simp)
            have k := List.sizeOf_lt_of_mem m
            rw [Tree.node.sizeOf_spec] at t;rw [Prod.mk.sizeOf_spec] at k;omega
          exact ⟨v _ _ _ (here _ _ _ _) _ _ m,ih _ lt (z+P.length+1)
            (fun _ _ _ u => v _ _ _ (inside T m u)) _ rfl⟩
        have tail (b : Column) (sub : b ⊆ a) : ∀ e ∈ gwordLater d b, ∀ y : ℕ, BT.parent e = ↑y → x ≤ y := by
          induction b with
          | nil => simp [gwordLater]
          | cons h b ih =>
            obtain ⟨p,H⟩ := h
            obtain ⟨l,k⟩ := slot p H (sub List.mem_cons_self)
            intro e m y q
            rw [gwordLater,List.mem_cons,List.mem_append] at m
            rcases m with rfl|m|m
            · exact l.trans_eq (WithBot.coe_injective q)
            · exact k _ m _ q
            exact ih (fun _ y => sub (List.mem_cons_of_mem _ y)) e m y q
        cases a with
        | nil =>
          intro e m y q
          rw [gwordCol,List.mem_singleton] at m
          subst e;exact (WithBot.bot_ne_coe q).elim
        | cons h b =>
          obtain ⟨p,H⟩ := h
          obtain ⟨l,k⟩ := slot p H List.mem_cons_self
          intro e m y q
          rw [gwordCol,List.mem_cons,List.mem_append] at m
          rcases m with rfl|m|m
          · exact l.trans_eq (WithBot.coe_injective q)
          · exact k _ m _ q
          exact tail b (fun _ y => List.mem_cons_of_mem _ y) e m y q
      rw [gwordAt]
      clear t v
      induction R with
      | nil => simp [gwordCols]
      | cons a R iR =>
        intro e m
        rw [gwordCols,List.mem_append] at m
        exact m.elim (col a List.mem_cons_self e) (iR (fun _ u => col _ (List.mem_cons_of_mem _ u)) e)

end R5Z.HistLocal
