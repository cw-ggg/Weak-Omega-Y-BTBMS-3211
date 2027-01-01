import R5ZLetterProject

/-! 有限逐位试探。以 3 为起点，候选通过分列比较后递增，到第一次超过输入时退一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r : Expr} {a b c d : Word} {x y : ℕ}

def Clean (w : Word) := ∀ i ∈ w, 2 < i

def Trial (t : Expr) (w : Word) := ∃ s : Expr, s.val = 1 :: w ∧ Test t s

theorem make_roof (h : Clean a) : ∃ s : Expr, s.val = 1 :: a ∧ Roof s :=
  ⟨⟨_,.inr ⟨a,rfl,fun _ y => Nat.zero_lt_of_lt (h _ y)⟩⟩,rfl,a,rfl,h⟩

theorem trial_iff (h : s.val = 1 :: a) : Trial t a ↔ Test t s := by
  refine ⟨?_,fun y => ⟨_,h,y⟩⟩
  rintro ⟨r,f,y⟩;rwa [show s = r from Subtype.ext (h.trans f.symm)]

theorem Test.mono (u : Test t s) (g : Roof r) (l : Dynamics.Lex r s) : Test t r := by
  rcases g.cases with z|p
  · exact .inl z
  obtain ⟨q,v,h,b⟩ := u.resolve_left (g.not_one l)
  obtain ⟨w,y,_⟩ := open_exists p
  exact .inr ⟨p,w,y,fun e => b (earlier_trans e (open_strict p q y h l))⟩

theorem trial_down (u : Trial t a) (g : Clean b) (l : Earlier b a) : Trial t b := by
  obtain ⟨r,h,k⟩ := make_roof g
  obtain ⟨s,z,y⟩ := u
  apply (trial_iff h).mpr
  apply y.mono k
  change Earlier r.val s.val;rw [h,z];exact .cons l

theorem trial_prefix (u : Trial t (a ++ b)) (g : Clean a) : Trial t a := by
  cases b with
  | nil => simpa using u
  | cons i b => exact trial_down u g (prefix_strict ⟨_,rfl⟩ (by simp))

theorem trial_first (u : Trial t (a ++ x :: b)) (g : Clean a) (l : 2 < y) (v : y ≤ x) :
    Trial t (a ++ [y]) := by
  have f : Clean (a ++ [y]) := by
    intro i r
    rcases List.mem_append.mp r with r|r
    · exact g i r
    rw [List.mem_singleton.mp r];exact l
  rcases v.eq_or_lt with rfl|m
  · apply trial_prefix (b:=b) _ f;simpa using u
  exact trial_down u f ((append_iff _).mpr (.rel m))

def Scan (t : Expr) (h : Word) := Clean h ∧ Trial t h ∧ ¬ Trial t (h ++ [3]) ∧
  ∀ a x b, h = a ++ x :: b → Trial t (a ++ [x]) ∧ ¬Trial t (a ++ [x+1])

theorem Project.scan (p : Project t s) (k : s.val = 1 :: a) : Scan t a := by
  obtain ⟨b,h,r⟩ := p.1
  rw [k] at h
  obtain rfl := (List.cons.inj h).2
  have rise (v : Word) (c : Clean v) (l : Earlier a v) : ¬Trial t v := by
    obtain ⟨q,y,z⟩ := make_roof c
    rw [trial_iff y]
    apply p.2.2 _ z
    change Earlier s.val q.val;rw [k,y];exact .cons l
  refine ⟨r,(trial_iff k).mpr p.2.1,rise _ ?_ (prefix_strict ⟨_,rfl⟩ (by simp)),?_⟩
  · intro i m
    rcases List.mem_append.mp m with m|m
    · exact r i m
    rw [List.mem_singleton.mp m];decide
  rintro c i d rfl
  have v : Clean c := fun j z => r j (List.mem_append_left _ z)
  have l := r i (List.mem_append_right _ List.mem_cons_self)
  refine ⟨trial_first ((trial_iff k).mpr p.2.1) v l le_rfl,rise _ ?_ ((append_iff _).mpr (.rel (Nat.lt_succ_self _)))⟩
  intro j m
  rcases List.mem_append.mp m with m|m
  · exact v j m
  rw [List.mem_singleton.mp m];omega

theorem first_change (l : Earlier a b) : (∃ x c, b = a ++ x :: c) ∨
    ∃ h i j r v, a = h ++ i :: r ∧ b = h ++ j :: v ∧ i < j := by
  induction l with
  | nil => exact .inl ⟨_,_,rfl⟩
  | rel h => exact .inr ⟨[],_,_,_,_,rfl,rfl,h⟩
  | @cons i _ _ _ ih =>
    rcases ih with ⟨_,_,rfl⟩|⟨h,_,_,_,_,rfl,rfl,l⟩
    · exact .inl ⟨_,_,rfl⟩
    exact .inr ⟨i::h,_,_,_,_,rfl,rfl,l⟩

theorem scan_iff (k : s.val = 1 :: a) : Scan t a ↔ Project t s := by
  refine ⟨?_,fun p => p.scan k⟩
  rintro ⟨r,u,m,b⟩
  refine ⟨⟨_,k,r⟩,(trial_iff k).mp u,?_⟩
  rintro v ⟨w,h,g⟩ l y
  have z := (trial_iff h).mpr y
  change Earlier s.val v.val at l;rw [k,h] at l
  rcases first_change (List.lex_cons_iff.mp l) with ⟨x,_,rfl⟩|⟨c,i,j,d,_,rfl,rfl,f⟩
  · exact m (trial_first z r (by decide) (g x (List.mem_append_right _ List.mem_cons_self)))
  have t := r i (List.mem_append_right _ List.mem_cons_self)
  exact (b c i d rfl).2 (trial_first z (fun _ h => r _ (List.mem_append_left _ h)) (by omega) f)
end R5Z.Letter
