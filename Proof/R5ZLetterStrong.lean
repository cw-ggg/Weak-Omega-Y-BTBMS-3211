import R5ZLetterTwo

/-! arithmetic.cpp 的 strong 数学图。在标准 ε 域上有限切口与末列分列均强制。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
variable {s t r : Expr} {i j : ℕ}

theorem two_unique (e : Epsilon s) (a : i < len s) (b : j < len s)
    (l : s.val[i] = 2) (m : s.val[j] = 2) : i = j := by
  obtain ⟨u,f,h,q,y⟩ := two_suffix e a l
  obtain ⟨v,g,k,p,z⟩ := two_suffix e b m
  have eq := unique h.toThin q k.toThin p ((equal_iff _ _).mp (y.trans z.symm))
  have w := congrArg List.length (f.symm.trans ((congrArg Subtype.val eq).trans g))
  simp only [List.length_cons,List.length_drop] at w
  unfold len at a b;omega

def fromTwo (v : List ℕ) := 1 :: v.drop (v.idxOf 2)

def OpenStrong (s t : Expr) := if 2 ∈ s.val then t.val = fromTwo s.val else OpenRoot s t

theorem fromTwo_sound (e : Epsilon s) (m : 2 ∈ s.val) :
    ∃ r : Expr, r.val = fromTwo s.val ∧ Strong r ∧ Relative r ∧ normal r = s :=
  two_suffix e (List.idxOf_lt_length_iff.mpr m) (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr m))

theorem strong_iff (e : Epsilon s) : OpenStrong s t ↔ Strong t ∧ Relative t ∧ normal t = s := by
  unfold OpenStrong
  split
  · next m =>
      obtain ⟨r,k,u,p,z⟩ := fromTwo_sound e m
      refine ⟨fun b => ?_,?_⟩
      · rw [show t = r from Subtype.ext (b.trans k.symm)]
        exact ⟨u,p,z⟩
      rintro ⟨v,q,y⟩
      rw [unique v.toThin q u.toThin p ((equal_iff _ _).mp (y.trans z.symm)),k]
  next m => exact open_iff ⟨e.wide,e.single.2,m⟩ e.1

theorem strong_total (e : Epsilon s) : ∃! t, OpenStrong s t := by
  simp only [strong_iff e]
  exact epsilon_iff.mp e

theorem strong_rank (e : Epsilon s) (u : OpenStrong s t) : rank t = rank s :=
  ((normal_iff _ _).mp ((strong_iff e).mp u).2.2).2.symm

theorem strong_order {v : Expr} (e : Epsilon s) (f : Epsilon r)
    (u : OpenStrong s t) (w : OpenStrong r v) : Dynamics.Lex s r ↔ Dynamics.Lex t v := by
  obtain ⟨a,b,rfl⟩ := (strong_iff e).mp u
  obtain ⟨c,d,rfl⟩ := (strong_iff f).mp w
  exact normal_order a.toThin b c.toThin d

theorem open_normal (u : Strong t) (q : Relative t) : OpenStrong (normal t) t :=
  (strong_iff u.image).mpr ⟨u,q,rfl⟩

theorem strong_inverse (u : Strong t) (q : Relative t) :
    ∃! s, Epsilon s ∧ OpenStrong s t := by
  refine ⟨_,⟨u.image,open_normal u q⟩,?_⟩
  rintro s ⟨e,b⟩
  exact ((strong_iff e).mp b).2.2.symm
end R5Z.Letter
