import R5SeriesFigureZero

/-! 基列出口的原始数字逐项加一，包括任意多个内部空位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open Affine (num num_take)
open Nest (Vertical)
open R5Global.Power (down)
variable {K e i j a : ℕ} {A B C : Table} {s t : Expr} {u v : GeneratedExpr}

theorem end_value (u : Attached (code s) 0 2) (v : Attached (code t) 0 2)
    (r : Attached (code t) 2 e) (d : 2 < e)
    (f : Maps 2 e (code s) (code t) (code s).n) (b : Maps e 2 (code t) (code s) (code t).n)
    (l : 2 ≤ i) (w : len s = i+1) (z : len t = mv 2 e i + 1) :
    num t.val (mv 2 e i) + 1 = num s.val i + num t.val 2 := by
  generalize m : num s.val i = n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    have y : e ≤ mv 2 e i := mv_ge l
    have sc : Cross (code s) 2 e := fun ⦃_ _ _⦄ k p t =>
      ⟨((u (Nat.zero_le _) k p (bound t)).mp t).1,by omega⟩
    have tc : Cross (code t) e 2 := by
      intro h i j k p x
      rcases lt_or_ge i 2 with a|a
      · exact ⟨((v (Nat.zero_le _) a (d.le.trans p) (bound x)).mp x).1,by decide⟩
      exact ⟨((r a k p (bound x)).mp x).1,by decide⟩
    have wa : (code s).n = i+1 := (code_n _).trans w
    have wb : (code t).n = mv 2 e i + 1 := (code_n _).trans z
    rcases active_or (code s) 2 i with no|⟨g,k,k0,x⟩
    · have first : (code s).Peak i G 0 := by
        refine ⟨(u le_rfl (by decide) l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
        intro h j o
        rcases lt_or_ge j 2 with c|c
        · obtain ⟨rfl,rfl⟩ := (u (Nat.zero_le _) c l (bound o)).mp o
          exact ⟨le_rfl,fun _ => le_rfl⟩
        exact (no c o).elim
      have h : (code t).Peak (mv 2 e i) G 2 := by
        refine ⟨(r le_rfl d y (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
        intro h j o
        rcases lt_or_ge j e with c|c
        · refine ⟨(tc c y o).1.le,fun _ => ?_⟩
          rcases lt_or_ge j 2 with a|a
          · exact a.le
          exact ((r a c y (bound o)).mp o).2.le
        have t := b c (bound o) o
        rw [mv_cancel l] at t;exact (no (mv_ge c) t).elim
      have e' := Move.two w first
      rw [Affine.base z (by decide : 0 < 2) h];omega
    obtain ⟨h,a,p⟩ := (split_last (code s) i).resolve_left (fun t => t x)
    have o := sc.active p k0 x
    have y' := mv_ge (e:=e) o
    obtain ⟨q',f',b'⟩ := Affine.align sc tc (by rw [wa,wb];unfold mv;split <;> omega) wa f b p o
    obtain ⟨s',w',x',_,r1⟩ := Affine.reduce w p
    obtain ⟨t',z',x0,r0,r2⟩ := Affine.reduce z q'
    have u' : Attached (code s') 0 2 := by rw [x'];exact down u p o
    have v' : Attached (code t') 0 2 := by rw [x0];exact down v q' (d.le.trans y')
    have g' : Attached (code t') 2 e := by rw [x0];exact down r q' y'
    rw [← x',← x0] at f' b'
    have recur := ih _ (by omega : num s'.val i < n) u' v' g' f' b' w' z' rfl
    rw [r0 2 (d.trans_le y)] at recur
    omega

theorem digit (a : Vertical K e C (board v) (board u)) (w : 2+i < v.val.val.length) :
    num u.val.val (e+i) = num v.val.val (2+i)+1 := by
  let s := OmegaY.Expansion.Dynamics.take v.val (2+i+1)
  let t := OmegaY.Expansion.Dynamics.take u.val (e+i+1)
  have d : mv 2 e (2+i+1) = e+i+1 := by unfold mv;split <;> omega
  have q : mv 2 e (2+i) = e+i := by unfold mv;split <;> omega
  have l := a.len
  have h := a.wide
  rw [board,code_n,len,board,code_n,len] at l
  have f : Maps 2 e (code s) (code t) (code s).n := by
    unfold s t;rw [code_take,code_take,← d];exact Nest.cut_map a.forward _
  have b : Maps e 2 (code t) (code s) (code t).n := by
    unfold s t;rw [code_take,code_take,← d];exact Nest.cut_flip a.back (by omega)
  have r := end_value (s:=s) (t:=t) (by unfold s;rw [code_take];exact a.attached.take _)
    (by unfold t;rw [code_take];exact a.attached'.take _)
    (by unfold t;rw [code_take];exact a.exit.take _) h f b (by omega : 2 ≤ 2+i)
    (by change (v.val.val.take _).length = _;rw [List.length_take,min_eq_left w])
    (by change (u.val.val.take _).length = _;rw [List.length_take,q];omega)
  rw [q] at r
  change num (u.val.val.take (e+i+1)) (e+i)+1 = num (v.val.val.take (2+i+1)) (2+i) +
    num (u.val.val.take (e+i+1)) 2 at r
  rw [num_take _ (by omega),num_take _ (by omega),num_take _ (by omega),
    top_two a.attached' (by rw [board,code_n,len];omega)] at r;omega

theorem word (a : Vertical K e C (board v) (board u)) :
    u.val.val.drop e = (v.val.val.drop 2).map Nat.succ := by
  have m := a.len
  rw [board,code_n,len,board,code_n,len] at m
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_drop];omega)
  intro i r b
  rw [List.length_drop] at r
  have h := digit a (i:=i) (by omega)
  rw [num,num,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega),Option.getD_some,
    Option.getD_some] at h
  rw [List.getElem_drop,List.getElem_map,List.getElem_drop];exact h

end R5Series.Figure.Gate.Zero
