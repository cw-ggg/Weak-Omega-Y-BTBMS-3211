import R5ZFanSkip

/-! 由首字母辨认高前缀。给出原代码 joinLetters 的实际跳帽及回装规格。 -/
set_option maxHeartbeats 1300000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x a b : Cut} {d : Forest} {ds : List Forest}

def joinAt (a : Forest) (d : Forest) (ds : List Forest) : Forest :=
  .node (a.cols ++ emit a.cols.length (if a ≠ rootBT ∧ lift a = d then ds else d :: ds))

def Fits (a : Cut) (d : Forest) : Prop :=
  Strong a.val.val ∧ doubleRoot ∉ a.val.val.cols ∧ lift a.val.val ≤ d

def Origin (a : Cut) (d : Forest) : Prop := Fits a d ∧ ∀ t, Fits t d → R t ≤ R a

theorem origin_unique (u : Origin a d) (v : Origin b d) : a = b :=
  R5Series.Figure.Gate.Anchor.eq_rank ((v.2 _ u.1).antisymm (u.2 _ v.1))

theorem DoubleBlock.bottom (p : DoubleBlock d) : lift rootBT ≤ d := by
  obtain ⟨cs,e⟩ := p.start
  obtain ⟨v⟩ := d;rw [Tree.cols] at e;subst v
  change Tree.node [doubleRoot] ≤ (Tree.node (doubleRoot :: cs) : Forest)
  rw [board_le];exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))

theorem high_trivial (s : Strong x.val.val) :
    high x.val.val ≠ rootBT ↔ 1 < cut x.val.val := by
  obtain ⟨a,e,k,_⟩ := high_spec s
  obtain ⟨cs,g,_⟩ := clean_cols ((strong_raw _).mp k).1
  rw [← cut_len,e,← show Tree.node a.val.val.cols = a.val.val by cases a.val.val;rfl,g]
  simp [rootBT,Tree.cols,List.length_pos_iff]

theorem hat_or_doubles (s : Strong x.val.val) (e : letters x.val.val = d :: ds) :
    (high x.val.val ≠ rootBT ∧ lift (high x.val.val) = d ∧ doubles x.val.val = ds) ∨
    (doubles x.val.val = d :: ds ∧ (high x.val.val = rootBT ∨ lift (high x.val.val) < d)) := by
  rw [letters] at e
  split at e
  · next h =>
    generalize doubles x.val.val = ws at e ⊢
    cases ws with
    | nil => exact .inl ⟨(high_trivial s).mpr h,List.cons.inj e⟩
    | cons c cs =>
      rw [prepend] at e;split at e
      · exact .inl ⟨(high_trivial s).mpr h,List.cons.inj e⟩
      next k => exact .inr ⟨e,.inr ((lt_of_not_ge k).trans_eq (List.cons.inj e).1)⟩
  next n => exact .inr ⟨e,.inl (by_contra fun h => n ((high_trivial s).mp h))⟩

theorem high_origin (s : Strong x.val.val) (e : letters x.val.val = d :: ds) :
    ∃ a : Cut, high x.val.val = a.val.val ∧ Origin a d := by
  obtain ⟨a,k,u,_,n⟩ := high_spec s
  refine ⟨a,k,⟨u,n,?_⟩,?_⟩
  · rw [← k]
    rcases hat_or_doubles s e with ⟨_,w,_⟩|⟨_,w|w⟩
    · exact w.le
    · rw [w];exact (letters_block s (by rw [e];exact .head _)).bottom
    exact w.le
  intro t h
  rcases hat_or_doubles s e with ⟨_,w,_⟩|⟨g,_⟩
  · by_contra! f
    have z := lift_strict (head_empty ((strong_raw _).mp u).1) (head_empty ((strong_raw _).mp h.1).1)
      ((R5TriProbe.compare _ _).mp f)
    rw [← k,w] at z;exact h.2.2.not_gt z
  obtain ⟨b,v,l,j,_⟩ := first_admission s g
  obtain rfl := raw_injective (k.symm.trans l)
  exact support_lower (letters_block s (by rw [e];exact .head _)) j h.1 h.2.1 h.2.2

theorem join_high (s : Strong x.val.val) (e : letters x.val.val = d :: ds) :
    joinAt (high x.val.val) d ds = x.val.val := by
  have t := rebuild s
  rw [joinAt]
  rcases hat_or_doubles s e with ⟨u,v,k⟩|⟨u,v⟩
  · rw [if_pos ⟨u,v⟩,← k];exact t
  have n : ¬(high x.val.val ≠ rootBT ∧ lift (high x.val.val) = d) :=
    fun w => v.elim w.1 (fun h => h.ne w.2)
  rw [if_neg n,← u];exact t

theorem recover (s : Strong x.val.val) (e : letters x.val.val = d :: ds) (u : Origin a d) :
    joinAt a.val.val d ds = x.val.val := by
  obtain ⟨t,k,v⟩ := high_origin s e
  rw [origin_unique u v,← k];exact join_high s e

theorem recover_least (s : Strong x.val.val) (e : letters x.val.val = d :: ds) (u : Least d a)
    (hat : lift (high x.val.val) = d → ∀ t : Cut, high x.val.val = t.val.val → ∃ b, Admission t b d) :
    joinAt a.val.val d ds = x.val.val := by
  obtain ⟨t,k,v⟩ := high_origin s e
  obtain ⟨b,h⟩ := u.1
  have l := support_lower (letters_block s (by rw [e];exact .head _)) h v.1.1 v.1.2.1 v.1.2.2
  have f : ∃ b, Admission t b d := by
    rcases hat_or_doubles s e with ⟨_,w,_⟩|⟨g,_⟩
    · exact hat w _ k
    obtain ⟨z,c,r,j,_⟩ := first_admission s g
    obtain rfl := raw_injective (k.symm.trans r)
    exact ⟨_,j⟩
  obtain ⟨w,p⟩ := f
  obtain rfl := R5Series.Figure.Gate.Anchor.eq_rank (l.antisymm (u.2 _ _ p))
  exact recover s e v
end R5ZFan
