import R5SeriesFigureAnyWall

/-! 弱侧的独立判据只使用生成性、五项前缀、初始上界和原始数字间的差。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.PTO (rho)
open Affine (num num_take)
variable {s t : List ℕ} {p q : Data} {y v : GeneratedExpr} {K j i n m r N : ℕ}

structure Word (K : ℕ) (s : List ℕ) : Prop where
  real : ∃ y : GeneratedExpr, s = y.val.val
  head : s.take 5 = R5PointWeak.A (K+4)
  ceiling : s < R5PointWeak.A (K+4) ++ [8]
  gap : ∀ j, 5 ≤ j → j < s.length → Gap s j

theorem compareY : rho y < rho v ↔ y.val.val < v.val.val := by
  rw [OmegaY.PTO.rho,OmegaY.PTO.rho,Ordinal.typein_lt_typein]
  exact (List.lt_iff_lex_lt _ _).symm

theorem word (a : Good K p) : Word K p.1 := by
  have d := (double a).below
  have z : p.1.take 5 = R5PointWeak.A (K+4) := (digits_eq a (i:=0) a.wide).symm
  have e := a.len
  have h (j : ℕ) (l : 5 ≤ j) (w : j < p.1.length) : Gap p.1 j := by
    have q := gap a (i:=j-2) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at q
  refine ⟨?_,z,?_,h⟩
  · obtain ⟨y,_,rfl,_⟩ := a;exact ⟨_,rfl⟩
  obtain ⟨y,x,rfl,b⟩ := a
  have l : rho y < rho (eight (K+1)) := by
    rw [b.eq rfl,eight_eq];exact (Nest.rank_lt _ _).mpr d
  have v : (eight (K+1)).val.val = R5PointWeak.A (K+4) ++ [8] := Ladder.y_eq Eight.ranks K none
  rw [← v];exact compareY.mp l

theorem Word.wide (a : Word K s) : 5 ≤ s.length := by
  have b := congrArg List.length a.head
  rw [List.length_take] at b;change min 5 s.length = 5 at b;omega

theorem at_two (a : Word K s) : num s 2 = 2 := by
  rw [← num_take _ (by decide : 2 < 5),a.head];rfl

theorem Word.min (a : Word K s) (l : 4 ≤ j) (w : j < s.length) : 4 ≤ num s j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases l.eq_or_lt with rfl|l
    · rw [← num_take _ (by decide : 4 < 5),a.head];rfl
    obtain ⟨i,b,v,f⟩ := a.gap j l w
    rcases lt_or_ge i 2 with h|h
    · have y := f 2 h (by omega)
      rw [at_two a] at y
      have t : 1 ≤ num s i := by
        rw [← num_take _ (by omega : i < 5),a.head]
        rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
        · rfl
        change 1 ≤ K+4;omega
      omega
    rcases h.eq_or_lt with rfl|h
    · rw [at_two a] at v;omega
    rcases (show 3 ≤ i from h).eq_or_lt with rfl|h
    · have t : 2 ≤ num s 3 := by
        rw [← num_take _ (by decide : 3 < 5),a.head];change 2 ≤ K+6;omega
      omega
    have t := ih i b h (b.trans w);omega

theorem take_le (e : s ≤ t) (n : ℕ) : s.take n ≤ t.take n := by
  rcases e.eq_or_lt with rfl|l
  · exact le_rfl
  replace l := (List.lt_iff_lex_lt _ _).mp l
  clear e
  induction l generalizing n with
  | nil => cases n with
    | zero => exact le_rfl
    | succ n => exact le_of_lt ((List.lt_iff_lex_lt _ _).mpr .nil)
  | rel a => cases n with
    | zero => exact le_rfl
    | succ n => exact le_of_lt ((List.lt_iff_lex_lt _ _).mpr (.rel a))
  | cons _ ih =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      rw [List.take_succ_cons,List.take_succ_cons]
      rcases (ih n).eq_or_lt with u|u
      · rw [u]
      exact le_of_lt ((List.lt_iff_lex_lt _ _).mpr (.cons ((List.lt_iff_lex_lt _ _).mp u)))

theorem cofinalY (h : s = y.val.val) (l : s < v.val.val) :
    ∃ n, s ≤ (OmegaY.PTO.child v n).val.val := by
  subst s
  have e := (compareY (y:=y) (v:=v)).mpr l
  have a : v.val.val ≠ [] := by intro t;rw [t] at l;simp at l
  by_contra! t
  apply e.not_ge
  apply (OmegaY.PTO.first_cofinal v a).2
  rintro _ ⟨n,rfl⟩
  exact Order.succ_le_iff.mpr (compareY.mpr (t n))

theorem Fan.coverY (f : Fan K i p) (w : s.length = N+2) (a : i ≤ N)
    (u : s = y.val.val) (h : s < p.1) : s ≤ (cut (next p (N-i)) N).1 := by
  obtain ⟨v,x,rfl⟩ := f.real
  obtain ⟨n,b⟩ := cofinalY (v:=v) u h
  have k := f.long (N-i)
  rw [← f.same (le_max_right n _) a (by omega),raw_next]
  have g := OmegaY.PTO.child_mono v (le_max_left n (N-i))
  have m : (OmegaY.PTO.child v n).val.val ≤ (OmegaY.PTO.child v (max n (N-i))).val.val :=
    le_of_not_gt fun h => g.not_gt (compareY.mpr h)
  have t := take_le (b.trans m) (N+2)
  rw [List.take_of_length_le w.le] at t;exact t

theorem Word.bound (a : Word K s) (w : s.length = N+2) : s ≤ (seed K (N-3)).1 := by
  have z := a.wide
  have v : (eight (K+1)).val.val = R5PointWeak.A (K+4) ++ [8] := Ladder.y_eq Eight.ranks K none
  obtain ⟨y,t⟩ := a.real
  have k := (mother K).coverY w (by omega) t (show s < (eight (K+1)).val.val by rw [v];exact a.ceiling)
  rw [raw_next,← raw_seed,(good_seed _ _).full (by rw [width_seed];omega)] at k;exact k

end R5Series.Figure.All
