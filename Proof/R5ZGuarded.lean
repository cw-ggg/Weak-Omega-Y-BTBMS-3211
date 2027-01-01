import R5ZInner
/-! §10.3 逐槽保护与主根前停的组合。 -/
set_option autoImplicit false
namespace R5Z.Guard
variable {α : Type} [LinearOrder α]

structure Nest (g : Gate α) where
  inner : BT.Row α → ℕ → Stop α
  early : ∀ c p, (inner c p).cut g.hi = none

namespace Nest
variable {g : Gate α} (b : Nest g)

/-- 在固定父上，只要区间外的内价可递入，外槽是否触界由实际累计决定。 -/
def price (c : BT.Row α) (i : ℕ) : Stop α :=
  if g.test c (fee i g.hi) then (b.inner c i).interval g.lo g.hi (b.early c i)
  else b.inner c i

def payment (c : BT.Row α) := Stop.byParent (b.price c)

def row (c : BT.Row α) := Pass.row b.payment c

theorem test (g : Gate α) (c : BT.Row α) (i : ℕ) (h : α) :
    g.test c (fee i h) = true ↔ g.test c (fee i g.hi) = true ∧ g.lo ≤ h ∧ h ≤ g.hi := by
  rw [Gate.at_slot,Gate.at_slot]
  change (_ ∧ _ ∧ g.lo ≤ h ∧ h ≤ g.hi) ↔ (_ ∧ _ ∧ g.lo ≤ g.hi ∧ g.hi ≤ g.hi) ∧ _
  refine ⟨fun ⟨a,w,l,r⟩ => ⟨⟨a,w,l.trans r,le_rfl⟩,l,r⟩,?_⟩
  exact fun ⟨⟨a,w,_⟩,l,r⟩ => ⟨a,w,l,r⟩

theorem price_eq (c : BT.Row α) (i : ℕ) (h : α) :
    (b.price c i).cut h = if g.test c (fee i h) then some g.lo else (b.inner c i).cut h := by
  rw [price]
  simp only [test g c i h]
  split
  · next t => simp [Stop.interval,Stop.protect,t]
  next t => simp [t]

theorem payment_eq (c : BT.Row α) (u : Fee α) :
    (b.payment c).cut u = if g.test c u then some (g.down u)
      else ((b.inner c (ofLex u).1).cut (ofLex u).2).map (fee (ofLex u).1) := by
  change ((b.price c (ofLex u).1).cut (ofLex u).2).map (fee (ofLex u).1) = _
  rw [price_eq,show fee (ofLex u).1 (ofLex u).2 = u from rfl]
  split <;> rfl

def flat (g : Gate α) : Nest g := ⟨fun _ _ => Stop.blank _,fun _ _ => rfl⟩

theorem flat_eq (g : Gate α) (c : BT.Row α) (l : Fees α) :
    finish ((flat g).row c).cut l = g.row c l := by
  induction l generalizing c with
  | nil => rfl
  | cons u l ih =>
    rw [Gate.cons]
    have k := (flat g).payment_eq c u
    split
    · next t => rw [if_pos t] at k;exact Pass.drop k l
    next t =>
      rw [if_neg t] at k
      exact (Pass.keep (show ((flat g).payment c).cut u = none from k) l).trans
        (congrArg (u :: ·) (ih _))

end Nest

/-- 主根见到真前缀即整棵前停。对严格高于 s 的直接首段，
    真前缀条件在这一域内向下封闭。 -/
theorem before_prefix (s u v : List α) (l : s < u) (r : u ≤ v) (p : s <+: v) : s <+: u := by
  induction s generalizing u v with
  | nil => exact List.nil_prefix
  | cons a s ih =>
    obtain ⟨t,rfl⟩ := p
    cases u with
    | nil => exact (List.not_lt_nil _ l).elim
    | cons b u =>
      rw [List.cons_append,OY.consLe] at r
      rw [List.cons_lt_cons_iff] at l
      rcases l with x|⟨rfl,x⟩
      · exact (r.elim (fun y => x.not_gt y) (fun y => x.ne y.1.symm)).elim
      have e := ih _ _ x ((r.resolve_left (lt_irrefl _)).2) (List.prefix_append s t)
      obtain ⟨t,h⟩ := e; exact ⟨t,by rw [List.cons_append,h]⟩

structure Direct (α : Type) [LinearOrder α] where
  ahead : Fee α → Bool
  initial : ∀ ⦃u v⦄, u ≤ v → ahead v = true → ahead u = true
  cut : BT.Row α → Stop (Fee α)
  stays : ∀ ⦃c u v⦄, ahead u = false → (cut c).cut u = some v → ahead v = false

namespace Direct
variable (f : Direct α)

def prestop (l : Fees α) : Fees α := l.takeWhile (fun x => ! f.ahead x)

theorem before (u : Fee α) (l : Fees α) (p : f.ahead u = true) :
    f.prestop (u :: l) = [] := by simp [prestop,p]

theorem after (u : Fee α) (l : Fees α) (p : f.ahead u = false) :
    f.prestop (u :: l) = u :: f.prestop l := by simp [prestop,p]

theorem prefix_le (l : Fees α) : f.prestop l ≤ l := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    cases b : f.ahead u with
    | true => rw [f.before u l b];exact Gate.empty_le _
    | false => rw [f.after u l b];exact OY.consLe.mpr (.inr ⟨rfl,ih⟩)

theorem prefix_mono : Monotone f.prestop := by
  intro l m p
  induction l generalizing m with
  | nil => exact Gate.empty_le _
  | cons u l ih =>
    cases a : f.ahead u with
    | true => rw [f.before u l a];exact Gate.empty_le _
    | false =>
      cases m with
      | nil => exact ((show ([] : Fees α) < u :: l from List.Lex.nil).not_ge p).elim
      | cons v m =>
        have e : u ≤ v := (OY.consLe.mp p).elim (fun x => x.le) (fun z => z.1.le)
        have b : f.ahead v = false := Bool.eq_false_iff.mpr
          (fun y => by have h := f.initial e y;rw [a] at h;contradiction)
        rw [f.after u l a,f.after v m b]
        exact OY.consLe.mpr ((OY.consLe.mp p).imp_right (fun z => ⟨z.1,ih z.2⟩))

def delta (c : BT.Row α) (l : Fees α) : Fees α := finish (Pass.scan f.cut c) (f.prestop l)

theorem stable (c : BT.Row α) (l : Fees α) : f.prestop (f.delta c l) = f.delta c l := by
  induction l generalizing c with
  | nil => rfl
  | cons u l ih =>
    rw [delta]
    cases a : f.ahead u with
    | true => rw [f.before _ _ a];rfl
    | false =>
      rw [f.after _ _ a]
      cases p : (f.cut c).cut u with
      | none => rw [Pass.keep p,f.after _ _ a];exact congrArg (u :: ·) (ih _)
      | some v => rw [Pass.drop p,f.after _ _ (f.stays a p)];rfl

theorem mono (c : BT.Row α) : Monotone (f.delta c) :=
  (Pass.row f.cut c).mono.comp f.prefix_mono

theorem lower (c : BT.Row α) (l : Fees α) : f.delta c l ≤ l :=
  ((Pass.row f.cut c).lower _).trans (f.prefix_le l)

theorem fixed (c : BT.Row α) (l : Fees α) : f.delta c (f.delta c l) = f.delta c l := by
  rw [delta,f.stable]
  exact (Pass.row f.cut c).idempotent _

theorem restore (c : BT.Row α) (l m : Fees α) (h : f.delta c l ≤ m) :
    f.delta c l ≤ f.delta c m := by
  have b := f.mono c h
  rw [f.fixed] at b;exact b

theorem barrier (c : BT.Row α) (l m t : Fees α) (e : f.delta c l ≤ m) (fixed : f.delta c t = t)
    (up : m < t) (copy : t ≤ l) : False := by
  have h := f.mono c copy
  rw [fixed] at h
  exact up.not_ge (h.trans e)

end Direct
end R5Z.Guard
