import R5ZRenameY
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZRenameYFull
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a : ℕ} {f g : ℕ → ℕ}

/-- 每个略去的间隔都在下一保留位置以前退出。区首也保留。 -/
structure Grid (s : Expr) (n : ℕ) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  zero : f 0 = 0
  size : f n = len s
  tail : ∀ i, n ≤ i → f (i+1) = f i+1
  free : ∀ ⦃i a j h⦄, i < n → f i < a → a < f (i+1) → f (i+1) ≤ j → ¬ (code s) h a j

structure Reduced (t s : Expr) (n : ℕ) (f : ℕ → ℕ) : Prop where
  size : len t = n
  digit : ∀ i, i < n → num t.val i = num s.val (f i)
  span : Span (code t) (code s) f n
  old : ∀ ⦃h i j⦄, (code s) h i (f j) → ∃ g k, h = g.map f ∧ i = f k ∧ (code t) g k j

theorem ins_num (p : Ins (code t) (code s) m d) (l : i < len t) :
    num t.val i = num s.val (push m d i) := by
  have w := p.width;rw [code_n,code_n] at w
  have b := p.size;rw [code_n] at b
  rcases lt_or_ge i m with a|a
  · rw [push_left a];exact same_num p.same.symm b (by omega) a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  have u := congrArg (fun v : Word => v[j]?) (ins_digits p)
  simp only [List.getElem?_drop] at u
  rw [push_right a,show m+j+d=m+d+j by omega,num,num,u]

theorem Grid.reduce {s : Expr} {f : ℕ → ℕ} (q : Grid s n f) : ∃ t, Reduced t s n f := by
  by_cases u : ∀ i, f (i+1) = f i+1
  · have h : f = id := by
      funext i;induction i with
      | zero => exact q.zero
      | succ i ih => rw [u,ih];rfl
    subst f
    exact ⟨s,q.size.symm,fun _ _ => rfl,Span.id _ _,fun ⦃h i _⦄ b => ⟨h,i,(Addr.map_id h).symm,rfl,b⟩⟩
  push Not at u
  obtain ⟨i,b⟩ := u
  have l := lt_of_not_ge fun h => b (q.tail _ h)
  have c : f i < f (i+1) := q.mono (Nat.lt_succ_self i)
  let m := f i+1
  let d := f (i+1)-m
  have k : m+d = f (i+1) := by unfold d m;omega
  have pos : 0 < d := by unfold d m;omega
  have w : f (i+1) ≤ len s := (q.mono.monotone l).trans_eq q.size
  have a : (code s).Free m d := fun ⦃_ _ _⦄ h e z => q.free l h (e.trans_eq k) (k ▸ z)
  obtain ⟨B,p⟩ := a.omit (by rw [code_n];omega)
  obtain ⟨v,rfl⟩ := (p.ordered (code_order _)).represent
  have z := p.width;rw [code_n,code_n] at z
  let g := fun j => if j ≤ i then f j else f j-d
  have eq : push m d ∘ g = f := by
    funext j;unfold Function.comp g
    split
    next e => exact push_left (Nat.lt_succ_of_le (q.mono.monotone e))
    next e => have := q.mono.monotone (show i+1 ≤ j by omega);rw [push_right (by omega : m ≤ f j-d)];omega
  have mg : StrictMono g := fun j k h => (pushMono m d).lt_iff_lt.mp (by
    change (push m d ∘ g) j < (push m d ∘ g) k;rw [eq];exact q.mono h)
  have vq : Grid v n g := by
    refine ⟨mg,by simp [g,q.zero],by simp [g,not_le.mpr l,q.size,z],?_,?_⟩
    · intro j h;have t := q.tail j h;have : f (i+1) ≤ f j := q.mono.monotone (l.trans_le h : i+1 ≤ j)
      unfold g;split_ifs <;> omega
    intro j x r h y jx xr r₀ bit
    have u := p.rel.mpr bit
    apply q.free y _ _ _ u
    · rw [←eq];exact pushMono _ _ jx
    · rw [←eq];exact pushMono _ _ xr
    rw [←eq];exact (pushMono _ _).monotone r₀
  obtain ⟨t,h⟩ := vq.reduce
  have lim (j) (y : j < n) := (mg y).trans_eq vq.size
  rw [←eq]
  refine ⟨t,h.size,fun j y => (h.digit j y).trans (ins_num p (lim j y)),
    h.span.join p.slide (by rw [code_n];exact lim),?_⟩
  intro H x j bit
  obtain ⟨a,b,rfl,rfl,r⟩ := p.old bit
  obtain ⟨a,b,rfl,rfl,r₀⟩ := h.old r
  exact ⟨a,b,Addr.map_map _ _ _,rfl,r₀⟩
termination_by len s
decreasing_by rw [←code_n,←code_n s];have := p.width;omega

theorem eq_digits (a : len s = n) (b : len t = n)
    (e : ∀ i, i < n → num s.val i = num t.val i) : s = t := by
  apply Subtype.ext;apply List.ext_getElem (a.trans b.symm)
  intro i l r;rw [←val_num l,←val_num r];exact e i (l.trans_eq a)

theorem Reduced.back (h : Reduced t s n f) (a : r < n) (b : i < n)
    (p : (code s).Return (f r) (f i)) : (code t).Return r i := by
  intro g j l;unfold col;rw [←h.span.base a,←h.span.base b];exact p (h.span.strict l)

theorem Reduced.forward (h : Reduced t s n f) (p : (code t).Return r i) :
    (code s).Return (f r) (f i) := by
  intro g j l;constructor <;> intro v <;> obtain ⟨z,k,rfl,rfl,u⟩ := h.old v
  · have b := (p (h.span.strict.lt_iff_lt.mp l)).mp u
    exact h.span.carry ((bound b).trans_eq ((code_n _).trans h.size)) b
  have b := (p (h.span.strict.lt_iff_lt.mp l)).mpr u
  exact h.span.carry ((bound b).trans_eq ((code_n _).trans h.size)) b
end R5ZRenameYFull
