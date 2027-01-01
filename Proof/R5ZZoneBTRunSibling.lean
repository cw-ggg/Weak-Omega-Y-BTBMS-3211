import R5ZZoneBTRunWall

/-! 一枚双裸之后同父的下一列只能是双裸或单裸。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
variable {r i j k p q : ℕ} {E F : Forest} {c o : ColAddr} {a : Column} {f : ℕ → ℕ}
    {π : List (ℕ × ℕ)} {cs ds : List Column}

theorem same_parent (std : IsStd E) (t : E.colAt o = some (pair p))
    (e : c.resolve 0 r = some o) (a : (parents E c)[0]? = some q)
    (l : p ≤ q) (u : q < r) : q = p := by
  have h := std_inL std
  have w := base_interval h (previous_paid h a) u.le (show r ≤ c.num 0 - 1 by
    have k := ColAddr.resolve_lt e;omega)
  obtain ⟨x,⟨v,g,z⟩,k⟩ := w.cases_head.resolve_left u.ne'
  obtain rfl := Option.some.inj (g.symm.trans e)
  rw [Scan.resp_eq_parents,cursor_nil_right,parents,t] at z
  obtain rfl := Option.some.inj (show some p = some x from z)
  exact (path_le h.1 k).antisymm l

theorem first_bare {n : ℕ} {H : Forest} {ds : Column} {v : List (Lex (ℕ × Key))}
    (t : tokens (priceRow n ((p,H)::ds)) ≤ toLex (p,(Tree.empty : Key)) :: v) :
    H = Tree.empty ∧ tokens (priceRow n ds) ≤ v := by
  have h : ¬ relKey n H < Tree.empty := by
    cases H with
    | node xs => cases xs with
      | nil => exact lt_irrefl _
      | cons => exact (show Tree.empty < relKey _ _ by rfl).not_gt
  obtain ⟨y,z⟩ := (cons_cases (x:=toLex (p,relKey n H)) (a:=tokens (priceRow n ds)) t).resolve_left (by
    rw [Prod.Lex.lt_iff];simp [h])
  exact ⟨relKey_injective n (congrArg Prod.snd (toLex.injective y)),z⟩

theorem pair_sibling (std : IsStd E) (t : E.colAt o = some (pair p))
    (e : c.resolve 0 r = some o) (a : (parents E c)[0]? = some p) :
    E.colAt c = some (bare p) ∨ E.colAt c = some (pair p) := by
  have l := native_sibling std a e (by rw [parents,t];rfl)
  obtain ⟨d,rfl'⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents a))
  rw [parents,rfl',Option.getD_some] at a
  cases d with
  | nil => contradiction
  | cons h ds =>
    obtain ⟨q,H⟩ := h
    obtain rfl := Option.some.inj (show some q = some p from a)
    rw [R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,t,rfl',Option.getD_some,Option.getD_some] at l
    obtain ⟨rfl,z⟩ := first_bare (p:=q) (H:=H) (ds:=ds) (n:=c.num 0)
      (v:=[toLex (0,Tree.empty)]) l
    cases ds with
    | nil => exact .inl rfl'
    | cons slot ds =>
      obtain ⟨i,G⟩ := slot
      have g : i = 0 := by
        by_contra pos
        exact z.not_gt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (Nat.pos_of_ne_zero pos))))
      subst i
      obtain ⟨rfl,w⟩ := first_bare (p:=0) (H:=G) (ds:=ds) (n:=c.num 0) (v:=[]) z
      cases ds with
      | nil => exact .inr rfl'
      | cons => exact ((List.nil_lt_cons _ _).not_ge w).elim
end R5ZZoneBTRun
