import R5ZTipCompress
import R5ZTipTailsResolve

namespace R5ZTipOrder
variable {A B C D : Type} {p : A → Prop} {q : B → Prop}
  {r : A → A → Prop} {s : B → B → Prop}

def All (p : A → Prop) (xs : List A) := ∀ x ∈ xs, p x

def First (r : A → A → Prop) (s : B → B → Prop) (a b : A) (c d : B) :=
  r a b ∨ a = b ∧ s c d

structure Line (p : A → Prop) (r : A → A → Prop) : Prop where
  ir : ∀ {a}, p a → ¬r a a
  tri : ∀ {a b}, p a → p b → r a b ∨ a = b ∨ r b a
  tr : ∀ {a b c}, p a → p b → p c → r a b → r b c → r a c

theorem raw [LinearOrder A] : Line (fun _ : A => True) (· < ·) :=
  ⟨fun _ => lt_irrefl _,fun _ _ => lt_trichotomy _ _,fun _ _ _ => lt_trans⟩

theorem lex_cons {a b : A} {l m : List A} :
    List.Lex r (a::l) (b::m) ↔ First r (List.Lex r) a b l m := by
  constructor
  · intro h; cases h with
    | rel e => exact .inl e
    | cons e => exact .inr ⟨rfl,e⟩
  rintro (e|⟨rfl,e⟩)
  · exact .rel e
  exact .cons e

theorem Line.list (o : Line p r) : Line (All p) (List.Lex r) := by
  constructor
  · intro l h
    induction l with
    | nil => intro e; cases e
    | cons a l ih =>
      rintro e
      rcases lex_cons.mp e with e|⟨_,e⟩
      · exact o.ir (h _ (.head _)) e
      exact ih (fun _ k => h _ (.tail _ k)) e
  · intro l m h k
    induction l generalizing m with
    | nil => cases m with | nil => exact .inr (.inl rfl) | cons => exact .inl .nil
    | cons a l ih =>
      cases m with
      | nil => exact .inr (.inr .nil)
      | cons b m =>
        rcases o.tri (h _ (.head _)) (k _ (.head _)) with e|rfl|e
        · exact .inl (.rel e)
        · rcases ih (fun _ u => h _ (.tail _ u)) (fun _ u => k _ (.tail _ u)) with e|rfl|e
          · exact .inl (.cons e)
          · exact .inr (.inl rfl)
          exact .inr (.inr (.cons e))
        exact .inr (.inr (.rel e))
  intro l m n h k j f g
  induction f generalizing n with
  | nil => cases g <;> exact .nil
  | rel e =>
    cases g with
    | rel d => exact .rel (o.tr (h _ (.head _)) (k _ (.head _)) (j _ (.head _)) e d)
    | cons => exact .rel e
  | cons _ ih =>
    cases g with
    | rel d => exact .rel d
    | cons d => exact .cons (ih (fun _ u => h _ (.tail _ u)) (fun _ u => k _ (.tail _ u))
        (fun _ u => j _ (.tail _ u)) d)

theorem Line.pair (o : Line p r) (u : Line q s) :
    Line (fun x : A × B => p x.1 ∧ q x.2) (fun x y => First r s x.1 y.1 x.2 y.2) := by
  constructor
  · rintro ⟨x,y⟩ ⟨a,b⟩ (h|⟨_,h⟩)
    · exact o.ir a h
    exact u.ir b h
  · rintro ⟨x,y⟩ ⟨v,w⟩ ⟨a,b⟩ ⟨c,d⟩
    simp only [First,Prod.mk.injEq] at *
    rcases o.tri a c with e|rfl|e
    · exact .inl (.inl e)
    · rcases u.tri b d with e|rfl|e
      · exact .inl (.inr ⟨rfl,e⟩)
      · exact .inr (.inl ⟨rfl,rfl⟩)
      exact .inr (.inr (.inr ⟨rfl,e⟩))
    exact .inr (.inr (.inl e))
  rintro ⟨x,y⟩ ⟨v,w⟩ ⟨i,j⟩ ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  simp only [First] at *
  rintro (g|⟨rfl,g⟩) (h|⟨rfl,h⟩)
  · exact .inl (o.tr a c e g h)
  · exact .inl g
  · exact .inl h
  exact .inr ⟨rfl,u.tr b d f g h⟩

theorem Line.pull {f : C → A} {v : C → Prop} {t : C → C → Prop}
    (o : Line p r) (h : ∀ x, v x → p (f x)) (k : Function.Injective f)
    (e : ∀ x y, t x y ↔ r (f x) (f y)) : Line v t := by
  constructor
  · intro x a;rw [e];exact o.ir (h _ a)
  · intro x y a b;rw [e,e,← k.eq_iff];exact o.tri (h _ a) (h _ b)
  intro x y z a b c;rw [e,e,e];exact o.tr (h _ a) (h _ b) (h _ c)

def Same (r : A → A → Prop) (s : B → B → Prop) (a b : A) (x y : B) :=
  (r a b ↔ s x y) ∧ (a = b ↔ x = y)

theorem Same.pair {a b : A} {x y : B} {c d : C} {z w : D} {u : C → C → Prop} {v : D → D → Prop}
    (h : Same r s a b x y) (k : Same u v c d z w) :
    (First r u a b c d ↔ First s v x y z w) ∧ ((a = b ∧ c = d) ↔ (x = y ∧ z = w)) := by
  simp only [First,h.1,h.2,k.1,k.2,and_self]

theorem Same.list {l m : List A} {xs ys : List B} {E : A → B → Prop}
    (a : List.Forall₂ E l xs) (b : List.Forall₂ E m ys)
    (h : ∀ ⦃i x j y⦄, E i x → E j y → Same r s i j x y) :
    Same (List.Lex r) (List.Lex s) l m xs ys := by
  induction a generalizing m ys with
  | nil => cases b <;> simp [Same]
  | cons e _ ih =>
    cases b with
    | nil => simp [Same]
    | cons f g => simp only [Same,lex_cons,List.cons.injEq];exact (h e f).pair (ih g)

theorem Same.linear [LinearOrder A] [LinearOrder B] {x y : A} {u v : B}
    (h : x < y ↔ u < v) (k : y < x ↔ v < u) : Same (· < ·) (· < ·) x y u v := by
  refine ⟨h,?_⟩
  rw [le_antisymm_iff,le_antisymm_iff (a:=u),←not_lt,←not_lt,←not_lt,←not_lt,h,k]
end R5ZTipOrder
