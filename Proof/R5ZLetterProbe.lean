import R5ZLetterLeaf

/-! 对像内首字母可直接逐位试帽。试探词无需预先满足相对返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t a : Expr} {d e h r b : Word} {w v : Blocks} {i j : ℕ}

def OverFour (h : Word) := ∀ x ∈ h, 4 < x

theorem make_high (g : OverFour h) (m : h ≠ []) : ∃ s : Expr, s.val = 1 :: 2 :: h ∧ AllHigh s := by
  let s : Expr := ⟨_,.inr ⟨2 :: h,rfl,by
    intro x l;rcases List.mem_cons.mp l with rfl|y
    · decide
    exact Nat.zero_lt_of_lt (g _ y)⟩⟩
  have e : s.val = 1 :: 2 :: h := rfl
  have f : ∀ ⦃j⦄, 2 ≤ j → ∀ a : j < len s, 4 < s.val[j] := by
    intro j l w
    apply g
    change s.val[j] ∈ s.val.drop 2
    exact List.mem_drop_iff_getElem.mpr ⟨j-2,by change j-2+2 < len s;omega,by simp [Nat.add_sub_of_le l]⟩
  refine ⟨_,e,⟨⟨⟨⟨_,e⟩,?_⟩,?_,fun ⦃_⦄ l w => (f l w).le⟩,f⟩⟩
  · rw [e];simp;exact fun h => (by decide : ¬4 < 1) (g _ h)
  unfold len;rw [e];simp [List.length_pos_iff.mpr m]

def TryCap (d h : Word) := h = [] ∨ ∃ (s : Expr) (e : Word),
  s.val = 1 :: 2 :: h ∧ AllHigh s ∧ DirectCap s e ∧ ¬Earlier d e

theorem tryCap_down (u : TryCap d h) (g : OverFour r) (l : Earlier r h) : TryCap d r := by
  by_cases m : r = []
  · exact .inl m
  obtain ⟨s,y,b⟩ := make_high g m
  obtain ⟨t,v,f,p,k,z⟩ := u.resolve_left (by rintro rfl;cases l)
  obtain ⟨e,c,_⟩ := cap_total b
  have w : Dynamics.Lex s t := by change Earlier s.val t.val;rw [y,f];exact .cons (.cons l)
  exact .inr ⟨_,_,y,b,(direct_cap b).mpr c,fun a => z (earlier_trans a (cap_order b p c ((direct_cap p).mp k) w))⟩

theorem tryCap_first (u : TryCap d (r ++ i :: b)) (g : OverFour r) (l : 4 < j) (v : j ≤ i) :
    TryCap d (r ++ [j]) := by
  have a : OverFour (r ++ [j]) := by
    intro x k
    rcases List.mem_append.mp k with k|k
    · exact g _ k
    rw [List.mem_singleton.mp k];exact l
  rcases v.eq_or_lt with rfl|v
  · cases b with
    | nil => exact u
    | cons x t => exact tryCap_down u a ((append_iff _).mpr (.cons .nil))
  exact tryCap_down u a ((append_iff _).mpr (.rel v))

def FindCap (d h : Word) := OverFour h ∧ TryCap d h ∧ ¬TryCap d (h ++ [5]) ∧
  ∀ r i b, h = r ++ i :: b → ¬TryCap d (r ++ [i+1])

theorem FindCap.step (p : FindCap d (r ++ i :: b)) (l : 4 < j) : TryCap d (r ++ [j]) ↔ j ≤ i := by
  have g : OverFour r := fun _ a => p.1 _ (List.mem_append_left _ a)
  have t := p.1 i (List.mem_append_right _ List.mem_cons_self)
  refine ⟨?_,tryCap_first p.2.1 g l⟩
  intro f
  by_contra! u
  exact p.2.2.2 _ _ _ rfl (tryCap_first f g (by omega) u)

theorem FindCap.bound (p : FindCap d h) (u : TryCap d b) (g : OverFour b) : ¬Earlier h b := by
  intro l
  rcases first_change l with ⟨x,v,rfl⟩|⟨r,i,j,w,v,rfl,rfl,k⟩
  · exact p.2.2.1 (tryCap_first u p.1 (by decide) (g x (List.mem_append_right _ List.mem_cons_self)))
  have a := p.1 i (List.mem_append_right _ List.mem_cons_self)
  exact p.2.2.2 _ _ _ rfl (tryCap_first u (fun _ a => p.1 _ (List.mem_append_left _ a)) (by omega) k)

theorem FindCap.unique (p : FindCap d h) (q : FindCap d b) : h = b :=
  Std.Trichotomous.trichotomous _ _ (p.bound q.2.1 q.1) (q.bound p.2.1 p.1)

theorem find_head (u : Strong s) (q : Relative s) (f : Letters s (d :: w)) :
    ∃ h, (headWord s).val = 1 :: 2 :: h ∧ FindCap d h := by
  obtain ⟨h,y,b⟩ := header u
  have large (v : Word) (l : Earlier h v) : ¬TryCap d v := by
    rintro (rfl|⟨r,e,z,g,c,a⟩)
    · cases l
    apply a
    apply letters_bound u q g ((direct_cap g).mp c) _ f
    change Earlier (headWord s).val r.val;rw [y,z];exact .cons (.cons l)
  refine ⟨_,y,b,?_,large _ (prefix_strict ⟨_,rfl⟩ (by simp)),?_⟩
  · rcases (letters_level u q f).1 with e|⟨v,_,a,p,z⟩
    · rw [y] at e;exact .inl (by simpa using e)
    exact .inr ⟨_,_,y,v,(direct_cap v).mpr p,z⟩
  rintro r i t rfl
  exact large _ ((append_iff _).mpr (.rel (Nat.lt_succ_self _)))
end R5Z.Letter
