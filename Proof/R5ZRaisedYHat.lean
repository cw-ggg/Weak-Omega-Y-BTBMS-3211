import R5ZRaisedYScan
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun R5Z.Outer.Y
variable {u v w t r : Word} {x y : ℕ} {c : State}

def seek (c : State) (w : Word) : Word :=
  w.foldr (fun x next s => if x ≤ 7 then [] else if delta s x = 2 then [x+1]
    else x :: next (advance s x)) (fun _ => []) c

theorem seek_cons : seek c (x :: t) = if x ≤ 7 then [] else if delta c x = 2 then [x+1]
    else x :: seek (advance c x) t := rfl

theorem high_cons : High c (x :: t) ↔ 7 < x ∧ delta c x ≠ 2 ∧ High (advance c x) t := by
  simp only [High,Above,List.forall_mem_cons,scan_cons];tauto

theorem upper (k : 5 ∉ c.rev) (l : 7 < x) (h : delta c x = 3) : 7 < x-1 := by
  by_contra! a
  have z : owner x c.rev = 5 := by unfold delta at h;split at h <;> omega
  generalize e : c.rev = w at k z
  clear e
  induction w with
  | nil => contradiction
  | cons i w ih =>
    rw [owner_cons] at z
    split at z
    · exact k (by simp [z])
    exact ih (by simp_all) z

theorem nofive (k : 5 ∉ c.rev) (l : 7 < x) : 5 ∉ (advance c x).rev := by
  simp [advance,k,show 5 ≠ x by omega]

theorem hat_data (h : High c v) (k : 5 ∉ c.rev) :
    Above 7 (Outer.Y.hat c v) ∧ Outer.Y.hat c v ≤ v ∧ seek c (Outer.Y.hat c v) = v := by
  induction v generalizing c with
  | nil => exact ⟨by simp [Above],le_rfl,rfl⟩
  | cons x t ih =>
    obtain ⟨l,d,h⟩ := high_cons.mp h
    cases t with
    | nil =>
      rw [hat_one]
      split
      · next a =>
        have b := upper k l a
        rw [seek_cons,if_neg b.not_ge,if_pos (lower_three a).2,cons_le]
        exact ⟨by simpa [Above],.inl (by omega),by rw [Nat.sub_add_cancel (by omega)]⟩
      exact ⟨by simpa [Above],le_rfl,by rw [seek_cons,if_neg l.not_ge,if_neg d];rfl⟩
    | cons y t =>
      obtain ⟨b,z,r⟩ := ih h (nofive k l)
      rw [hat_cons,seek_cons,if_neg l.not_ge,if_neg d,r,cons_le]
      exact ⟨List.forall_mem_cons.mpr ⟨l,b⟩,.inr ⟨rfl,z⟩,rfl⟩

theorem seek_stop (b : Stop 7 t) (a : w ≤ t) : seek c w = [] := by
  cases w with
  | nil => rfl
  | cons x w =>
    cases t with
    | nil => exact (a.not_gt List.Lex.nil).elim
    | cons y t =>
      have d := b y rfl
      rw [cons_le] at a
      rw [seek_cons,if_pos (by rcases a with h|⟨h,_⟩ <;> omega)]

/-- 抹帽时，首枚字母只需在修正帽与原升层词之间。 -/
theorem between (h : High c v) (k : 5 ∉ c.rev) (s : Stop 7 t)
    (a : Outer.Y.hat c v ≤ w) (b : w ≤ v ++ t) : seek c w = v := by
  induction v generalizing c w with
  | nil => exact seek_stop s b
  | cons x v ih =>
    obtain ⟨l,d,h⟩ := high_cons.mp h
    rw [List.cons_append] at b
    cases w with
    | nil => cases v <;> exact (a.not_gt List.Lex.nil).elim
    | cons y w =>
      rw [cons_le] at b
      cases v with
      | nil =>
        rw [hat_one,cons_le] at a
        by_cases e : y = x
        · subst y
          rw [seek_cons,if_neg l.not_ge,if_neg d,seek_stop s ((b.resolve_left (lt_irrefl _)).2)]
        have m : y < x := b.elim id (fun b => (e b.1).elim)
        split at a
        · next q =>
          have z : y = x-1 := by rcases a with p|⟨p,_⟩ <;> omega
          subst y
          rw [seek_cons,if_neg (upper k l q).not_ge,if_pos (lower_three q).2,Nat.sub_add_cancel (by omega)]
        rcases a with p|⟨p,_⟩ <;> omega
      | cons z v =>
        rw [hat_cons,cons_le] at a
        obtain ⟨rfl,a₁⟩ := a.resolve_left (by rcases b with p|⟨p,_⟩ <;> omega)
        rw [seek_cons,if_neg l.not_ge,if_neg d,ih h (nofive k l) a₁ ((b.resolve_left (lt_irrefl _)).2)]

theorem separate (h : High c v) (j : High c w) (k : 5 ∉ c.rev) (s : Stop 7 t)
    (l : v < w) : v ++ t < Outer.Y.hat c w := by
  have b := (hat_data h k).2.1.trans (le_of_not_gt (List.prefix_append v t).le)
  have q := between h k s b le_rfl
  have z : v ++ t < w := by simpa using R5ZTreeY.extend_lt (w:=[]) s j.1 l
  by_contra! a
  have y := between j k (t:=[]) (by simp [Stop]) a (by simpa using z.le)
  exact l.ne (q.symm.trans y)

theorem hat_lt (h : High c v) (j : High c w) (k : 5 ∉ c.rev) :
    Outer.Y.hat c v < Outer.Y.hat c w ↔ v < w := by
  have q (a b : Word) (f : High c a) (g : High c b) (l : a < b) :
      Outer.Y.hat c a < Outer.Y.hat c b :=
    (hat_data f k).2.1.trans_lt (by simpa using separate f g k (t:=[]) (by simp [Stop]) l)
  refine ⟨fun z => ?_,q _ _ h j⟩
  rcases lt_trichotomy v w with l|rfl|l
  · exact l
  · exact (lt_irrefl _ z).elim
  exact (z.not_ge (q _ _ j h l).le).elim

def anchor : Word := [1,2,4]
def base (v : Word) := anchor ++ v

def hat (t : Word) : Word := if t = anchor then [] else 4 :: Outer.Y.hat initial (t.drop 3)
def demand (d : Word) := base (seek initial d.tail)

theorem hat_base (v : Word) : hat (base v) = if v = [] then [] else 4 :: Outer.Y.hat initial v := by
  cases v <;> simp [hat,base,anchor]

theorem demand_hat (h : High initial v) : demand (hat (base v)) = base v := by
  rw [hat_base];split
  · next e => rw [e];rfl
  exact congrArg base (hat_data h (by decide)).2.2
end R5ZRaisedY
