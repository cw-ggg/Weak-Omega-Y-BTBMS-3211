import R5ZRaisedYLocal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun R5Z.Outer.Y
open R5Z.Letter (Blocks Double Sorted addCap)
variable {c : State} {x y : ℕ} {v w d e : Word} {xs ds : Blocks}

/-- 升高当前可见差二以前，最近的严格较小数字不会被同值旧位替换。 -/
def Gap (c : State) := ∀ y, 7 < y → delta c y = 2 → owner (y+1) c.rev = owner y c.rev

theorem gap_start : Gap initial := by
  intro y b _;simp [initial,owner_cons,show 4 < y by omega,show 4 < y+1 by omega]

theorem Gap.next (a : Gap c) (b : delta c x ≠ 2) : Gap (advance c x) := by
  intro y l d
  by_cases v : x < y
  · change owner (y+1) (x::c.rev) = owner y (x::c.rev)
    rw [owner_cons,owner_cons,if_pos v,if_pos (by omega)]
  have s : ¬ Outer.Y.hidden (advance c x) y := by
    intro h;rw [delta,if_pos h] at d;contradiction
  have r : ¬ Outer.Y.hidden c y := by
    intro h
    by_cases m : Outer.Y.hidden c x
    · apply s;unfold Outer.Y.hidden;rw [advance];simp only [if_pos m];exact h
    have k : x ≤ c.weak := le_of_not_gt fun g => m ⟨h.1,g⟩
    exact v (k.trans_lt h.2)
  rw [delta,if_neg s] at d
  change y - owner y (x::c.rev) = 2 at d
  change owner (y+1) (x::c.rev) = owner y (x::c.rev)
  rw [owner_cons,owner_cons]
  rcases (le_of_not_gt v).eq_or_lt with rfl|k
  · rw [owner_cons,if_neg (lt_irrefl _)] at d
    exact (b (by rw [delta,if_neg r];exact d)).elim
  rw [if_neg (by omega),if_neg k.not_gt]
  rw [owner_cons,if_neg k.not_gt] at d
  exact a y l (by rw [delta,if_neg r];exact d)

theorem gap_up (a : Gap c) (l : 7 < x) (e : delta c x = 2) (b : c.weak ≠ x) :
    delta c (x+1) = 3 := by
  have k := a _ l e
  unfold delta at e ⊢
  have n : ¬ Outer.Y.hidden c x := by intro g;rw [if_pos g] at e;contradiction
  have f : ¬ Outer.Y.hidden c (x+1) := by
    intro g;exact n ⟨g.1,by have := g.2;omega⟩
  rw [if_neg n] at e
  rw [if_neg f,k];omega

def Attached (c : State) := c.weak = 0 ∨ owner (c.weak+1) c.rev = c.weak

theorem Attached.next (a : Attached c) (x : ℕ) : Attached (advance c x) := by
  by_cases h : Outer.Y.hidden c x
  · have e : advance c x = ⟨x::c.rev,c.weak⟩ := by rw [advance,if_pos h]
    rw [e];right
    change owner (c.weak+1) (x::c.rev) = c.weak
    rw [owner_cons,if_neg (by have := h.2;omega)]
    exact a.resolve_left h.1.ne'
  rw [advance,if_neg h];split
  · next z =>
      rw [delta,if_neg h] at z
      right;change owner (x-1+1) (x::c.rev) = x-1
      rw [owner_cons,if_neg (by omega),Nat.sub_add_cancel (by omega)];omega
  exact .inl rfl

theorem seek_spec (a : Gap c) (b : Attached c) (v : Word) :
    High c (seek c v) ∧ Outer.Y.hat c (seek c v) ≤ v := by
  induction v generalizing c with
  | nil => exact ⟨⟨by simp [seek,Above],trivial⟩,le_rfl⟩
  | cons x v ih =>
    rw [seek_cons];split
    · exact ⟨⟨by simp [Above],trivial⟩,le_of_not_gt (List.not_lt_nil _)⟩
    next l =>
      split
      · next z =>
          have y : c.weak ≠ x := by
            intro e
            have h := a _ (by omega : 7 < x) z
            unfold Attached at b;rw [e,h] at b
            unfold delta at z;split at z <;> omega
          have u := gap_up a (by omega) z y
          rw [hat_one,if_pos u,high_cons,cons_le]
          exact ⟨⟨by omega,by omega,⟨by simp [Above],trivial⟩⟩,
            .inr ⟨rfl,le_of_not_gt (List.not_lt_nil _)⟩⟩
      next z =>
        obtain ⟨m,k⟩ := ih (a.next z) (b.next _)
        refine ⟨high_cons.mpr ⟨by omega,z,m⟩,?_⟩
        cases e : seek (advance c x) v with
        | nil =>
          rw [hat_one,cons_le];split
          · exact .inl (by omega)
          exact .inr ⟨rfl,le_of_not_gt (List.not_lt_nil _)⟩
        | cons => rw [hat_cons,cons_le,←e];exact .inr ⟨rfl,k⟩

theorem cut_add (a : Above 7 v) (b : cut7 w = ([],xs)) : cut7 (v ++ w) = (v,xs) := by
  induction v with
  | nil => exact b
  | cons x v ih =>
    have h := a x List.mem_cons_self
    rw [List.cons_append,cut_cons,ih (fun _ y => a _ (.tail _ y)),split7,if_neg h.ne']

theorem cut_flat (a : Sevens xs) : cut7 xs.flatten = ([],xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,rfl,h⟩ := a _ List.mem_cons_self
    rw [List.flatten_cons,List.cons_append,cut_cons,cut_add h (ih (fun _ y => a _ (.tail _ y)))];rfl

def CanRise (d : Word) := R5ZYZone.Internal d ∧ Seven (raiseY d) ∧ Rows (raiseY d) d

theorem read_append (h : Above 7 v) (a : ∀ d ∈ ds, CanRise d) :
    raisedLetters (base v ++ (ds.map raiseY).flatten) = some (topped v ds) := by
  have p : Sevens (ds.map raiseY) := by
    intro x m
    obtain ⟨d,k,rfl⟩ := List.mem_map.mp m;exact (a d k).2.1
  have f : Pairs (ds.map raiseY) ds := by
    clear p
    induction ds with
    | nil => exact .nil
    | cons d ds ih =>
      obtain ⟨i,s,r⟩ := a d List.mem_cons_self
      exact .cons ((pair_iff s).mpr ⟨r,i⟩) (ih (fun _ m => a _ (.tail _ m)))
  rw [base,List.append_assoc];exact letters (cut_add h (cut_flat p)) f

theorem skipped (h : Outer.Y.hat initial v ≤ w) (n : hat (base v) ≠ 4 :: w) :
    topped v ((4 :: w) :: ds) = (4 :: w) :: ds := by
  rw [topped];split
  · rfl
  next k =>
    rw [hat_base,if_neg k] at n
    have l := h.lt_of_ne (fun e => n (congrArg _ e))
    rw [addCap,if_pos (show Letter.Earlier (cap v) (4::w) from List.Lex.cons l)]

def pending (d : Word) (ds : Blocks) := if hat (demand d) = d then ds else d :: ds

theorem inverse_cons (i : Double d) (q : hat (demand d) = d → ∀ e ∈ ds.head?, e ≤ d)
    (a : ∀ x ∈ pending d ds, CanRise x) :
    raisedLetters (raisedRestore (d :: ds)) = some (d :: ds) := by
  obtain ⟨w,rfl,_⟩ := i
  obtain ⟨h,l⟩ := seek_spec gap_start (.inl rfl) w
  rw [raisedRestore]
  by_cases e : hat (demand (4::w)) = 4::w
  · have y := q e
    rw [pending,if_pos e] at a
    rw [if_pos e,demand,List.tail_cons,read_append h.1 a]
    rw [demand,List.tail_cons,hat_base] at e
    split at e
    · contradiction
    next n =>
      rw [topped,if_neg n,show cap (seek initial w) = 4::w from e]
      cases ds with
      | nil => rfl
      | cons x xs => rw [addCap,if_neg (show ¬ Letter.Earlier (4::w) x from (y x rfl).not_gt)]
  rw [pending,if_neg e] at a
  rw [if_neg e,demand,List.tail_cons,read_append h.1 a,skipped l e]

theorem inverse (q : Sorted ds) (a : ∀ d ∈ ds, CanRise d) :
    raisedLetters (raisedRestore ds) = some ds := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    apply inverse_cons (a d List.mem_cons_self).1.1
    · intro _ e m
      exact le_of_not_gt ((List.pairwise_cons.mp q).1 e (List.mem_of_mem_head? m))
    intro x m
    rw [pending] at m;split at m
    · exact a _ (.tail _ m)
    exact a _ m
end R5ZRaisedY
