import R5ZDelta
/-! 不依赖路径 B 的内价递入。若上端为早价而内部不触界，
    则内价被截以后也不会从上方落入同一触发区间。 -/
set_option autoImplicit false
namespace R5Z.Guard
variable {α : Type} [LinearOrder α]

/-- `none` 表示未触界，`some x` 表示截到 x 并报停止。 -/
def finish (f : α → Option α) (x : α) : α := (f x).getD x

structure Stop (α : Type) [LinearOrder α] where
  cut : α → Option α
  lower : ∀ x, finish cut x ≤ x
  kept : ∀ ⦃x y⦄, cut x = some y → cut y = some y
  mono : Monotone (finish cut)

namespace Stop
variable (s : Stop α) {x y u v : α}

def blank (α : Type) [LinearOrder α] : Stop α where
  cut _ := none
  lower _ := le_rfl
  kept := by intros;contradiction
  mono := fun _ _ h => h

theorem stay (e : s.cut x = none) : finish s.cut x = x := by rw [finish,e];rfl

theorem stop (e : s.cut x = some u) : finish s.cut x = u := by rw [finish,e];rfl

theorem idempotent (x : α) : finish s.cut (finish s.cut x) = finish s.cut x := by
  cases p : s.cut x with
  | none => rw [s.stay p,s.stay p]
  | some u => rw [s.stop p,s.stop (s.kept p)]

theorem above (e : s.cut x = none) (l : x < y) : x < finish s.cut y := by
  have a := s.mono l.le
  rw [s.stay e] at a
  apply a.lt_of_ne
  intro h
  cases p : s.cut y with
  | none => exact l.ne (h.trans (s.stay p))
  | some u =>
    have k := h.trans (s.stop p)
    subst u
    have bad := e.symm.trans (s.kept p); contradiction

def protect (lo hi : α) (x : α) : Option α :=
  if lo ≤ x ∧ x ≤ hi then some lo else s.cut x

theorem hit (h : u ≤ x ∧ x ≤ v) : finish (s.protect u v) x = u := by
  rw [finish,protect,if_pos h];rfl

theorem miss (h : ¬(u ≤ x ∧ x ≤ v)) : finish (s.protect u v) x = finish s.cut x := by
  rw [finish,protect,if_neg h];rfl

theorem no_entry (f : s.cut v = none) (h : ¬(u ≤ x ∧ x ≤ v)) :
    ¬(u ≤ finish s.cut x ∧ finish s.cut x ≤ v) := by
  intro p
  have l := p.1.trans (s.lower x)
  exact (s.above f (lt_of_not_ge (fun a => h ⟨l,a⟩))).not_ge p.2

def interval (u v : α) (f : s.cut v = none) : Stop α where
  cut := s.protect u v
  lower x := by
    by_cases h : u ≤ x ∧ x ≤ v
    · rw [s.hit h];exact h.1
    rw [s.miss h];exact s.lower _
  kept := by
    intro x y p
    rw [protect] at p
    split at p
    · next h =>
      cases p
      rw [protect,if_pos ⟨le_rfl,h.1.trans h.2⟩]
    next h =>
      have r := s.no_entry f h
      rw [s.stop p] at r
      rw [protect,if_neg r];exact s.kept p
  mono := by
    intro x y p
    by_cases b : u ≤ y ∧ y ≤ v
    · rw [s.hit b]
      by_cases a : u ≤ x
      · rw [s.hit ⟨a,p.trans b.2⟩]
      have r : ¬(u ≤ x ∧ x ≤ v) := fun t => a t.1
      rw [s.miss r];exact (s.lower _).trans (le_of_not_ge a)
    rw [s.miss b]
    by_cases a : u ≤ x ∧ x ≤ v
    · rw [s.hit a]
      exact (a.1.trans a.2).trans (s.above f (lt_of_not_ge (fun h => b ⟨a.1.trans p,h⟩))).le
    rw [s.miss a];exact s.mono p

def liftFee (t : ℕ → Stop α) : Fee α → Option (Fee α) := fun z =>
  let i := (ofLex z).1
  ((t i).cut (ofLex z).2).map (fee i)

theorem lifted (t : ℕ → Stop α) (z : Fee α) :
    finish (liftFee t) z = fee (ofLex z).1 (finish (t (ofLex z).1).cut (ofLex z).2) := by
  rw [finish,liftFee,finish]
  cases (t (ofLex z).1).cut (ofLex z).2 <;> rfl

def byParent (t : ℕ → Stop α) : Stop (Fee α) where
  cut := liftFee t
  lower z := by rw [lifted];exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,(t _).lower _⟩)
  kept := by
    intro a b e
    obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e
    exact Option.map_eq_some_iff.mpr ⟨x,(t _).kept p,rfl⟩
  mono := by
    intro a b e
    rw [lifted,lifted]
    rcases Prod.Lex.le_iff.mp e with g|⟨g,w⟩
    · exact Prod.Lex.le_iff.mpr (.inl g)
    rw [g]
    exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,(t _).mono w⟩)

end Stop

namespace Pass
variable (f : BT.Row α → Stop (Fee α))

def scan (c : BT.Row α) (l : Fees α) : Option (Fees α) :=
  l.foldr (fun u (k : BT.Row α → Option (Fees α)) d =>
    match (f d).cut u with
    | some y => some [y]
    | none => (k (d ++ [ofLex u])).map (u :: ·)) (fun _ => none) c

variable {f} {c : BT.Row α} {u v : Fee α} {l m : Fees α}

theorem yes (p : (f c).cut u = some v) (l : Fees α) :
    scan f c (u::l) = some [v] := by
  rw [scan,List.foldr_cons,p]

theorem no (p : (f c).cut u = none) (l : Fees α) :
    scan f c (u::l) = (scan f (c ++ [ofLex u]) l).map (u :: ·) := by
  rw [scan,List.foldr_cons,p];rfl

theorem drop (p : (f c).cut u = some v) (l : Fees α) :
    finish (scan f c) (u::l) = [v] := by rw [finish,yes p];rfl

theorem keep (p : (f c).cut u = none) (l : Fees α) :
    finish (scan f c) (u::l) = u :: finish (scan f (c ++ [ofLex u])) l := by
  rw [finish,no p,finish]
  cases scan f (c ++ [ofLex u]) l <;> rfl

theorem above {s : Stop (Fee α)} {a b : Fee α} (t : u < v) (p : s.cut u = some a)
    (q : s.cut v = some b) : a ≤ b := by
  have r := s.mono t.le
  rw [s.stop p,s.stop q] at r;exact r

theorem lower {s : Stop (Fee α)} {a : Fee α} (p : s.cut u = some a) : a ≤ u :=
  (s.stop p).symm.trans_le (s.lower u)

variable (f)

def row (c : BT.Row α) : Stop (Fees α) where
  cut := scan f c
  lower := by
    intro l
    induction l generalizing c with
    | nil => exact le_rfl
    | cons u l ih =>
      cases p : (f c).cut u with
      | none => rw [keep p];exact OY.consLe.mpr (.inr ⟨rfl,ih _⟩)
      | some a =>
        rw [drop p]
        rcases (lower p).eq_or_lt with r|r
        · exact OY.consLe.mpr (.inr ⟨r,Gate.empty_le _⟩)
        exact OY.consLe.mpr (.inl r)
  kept := by
    intro l m e
    induction l generalizing c m with
    | nil => contradiction
    | cons u l ih =>
      cases p : (f c).cut u with
      | none =>
        rw [no p] at e
        obtain ⟨w,b,rfl⟩ := Option.map_eq_some_iff.mp e
        rw [no p,ih _ b];rfl
      | some a => rw [yes p] at e;cases e;exact yes ((f c).kept p) _
  mono := by
    intro l m e
    induction l generalizing c m with
    | nil => exact Gate.empty_le _
    | cons u l ih =>
      cases m with
      | nil => exact ((show ([] : Fees α) < u :: l from List.Lex.nil).not_ge e).elim
      | cons v m =>
        rcases OY.consLe.mp e with t|⟨rfl,t⟩
        · cases p : (f c).cut u with
          | none =>
            rw [keep p]
            cases q : (f c).cut v with
            | none => rw [keep q];exact OY.consLe.mpr (.inl t)
            | some b =>
              rw [drop q]
              exact OY.consLe.mpr (.inl (((f c).above p t).trans_eq ((f c).stop q)))
          | some a =>
            rw [drop p]
            cases q : (f c).cut v with
            | none => rw [keep q];exact OY.consLe.mpr (.inl ((lower p).trans_lt t))
            | some b =>
              rw [drop q]
              rcases (above t p q).eq_or_lt with rfl|r
              · exact le_rfl
              exact OY.consLe.mpr (.inl r)
        cases p : (f c).cut u with
        | none => rw [keep p,keep p];exact OY.consLe.mpr (.inr ⟨rfl,ih _ t⟩)
        | some a => rw [drop p,drop p]

end Pass
end R5Z.Guard
