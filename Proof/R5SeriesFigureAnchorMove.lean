import R5SeriesFigureAnchor

/-! 任意局部秩的弱侧平移。允许内部另有任意多局部空位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Move
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr)
open Affine (num num_take)
open Layer (After)
variable {A B : Table} {e r i j k a d n : ℕ} {g h : Addr} {s t : Expr}

theorem lower (p : A.Peak i g a) : (term p 1).take (i+1) = p.down := by
  have w : i+1 ≤ (term p 1).n := by rw [term_n,border,one_mul];have := p.left;omega
  exact take_eq (((take_same _ _).restrict (w.trans_eq (term_n p 1))).trans (tiles p 1).start) w rfl

theorem blank (w : len s = i+1) (l : 0 < i) (b : (code s).Blank i) : num s.val i = 1 := by
  obtain ⟨t,u,m,d,rfl⟩ := Digit.Adjacent.split w l
  subst i
  cases m with
  | zero =>
    change (t.val ++ [1])[t.val.length]?.getD 0 = 1
    rw [List.getElem?_concat_length];rfl
  | succ m =>
    obtain ⟨_,_,p,_⟩ := snoc_down u m
    exact (b p.bit).elim

theorem two (w : len s = i+1) (p : (code s).Peak i G 0) : num s.val i = 2 := by
  obtain ⟨u,l,h,_,e⟩ := Affine.reduce w p
  rw [e,blank l p.left]
  rw [h]
  intro g j t
  exact (minG ((p.right_iff (Nat.zero_le j)).mp t).1).not_gt ((p.right_iff (Nat.zero_le j)).mp t).2

theorem end_value (u : Attached (code s) 0 2) (v : After (code t) e r)
    (f : Maps 2 e (code s) (code t) (code s).n) (b : Maps e 2 (code t) (code s) (code t).n)
    (l : 2 ≤ i) (w : len s = i+1) (z : len t = mv 2 e i + 1) :
    num t.val (mv 2 e i) + 1 = num s.val i + num t.val r := by
  generalize m : num s.val i = n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    have d := v.early
    have q := v.root
    have y : e ≤ mv 2 e i := mv_ge l
    have sc : Cross (code s) 2 e := fun ⦃_ _ _⦄ k p t =>
      ⟨((u (Nat.zero_le _) k p (bound t)).mp t).1,by omega⟩
    have tc : Cross (code t) e 2 := fun ⦃_ _ _⦄ k p t => ⟨(v.limit k p t).1,by decide⟩
    have wa : (code s).n = i+1 := (code_n _).trans w
    have wb : (code t).n = mv 2 e i + 1 := (code_n _).trans z
    rcases active_or (code s) 2 i with no|⟨g,k,k0,x⟩
    · have a : (code s).Peak i G 0 := by
        refine ⟨(u le_rfl (by decide) l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
        intro h j o
        rcases lt_or_ge j 2 with c|c
        · obtain ⟨rfl,rfl⟩ := (u (Nat.zero_le _) c l (bound o)).mp o
          exact ⟨le_rfl,fun _ => le_rfl⟩
        exact (no c o).elim
      have h : (code t).Peak (mv 2 e i) G r := by
        refine ⟨v.site y (by omega),?_⟩
        intro h j o
        rcases lt_or_ge j e with c|c
        · have z := v.limit c y o;exact ⟨z.1.le,fun _ => z.2⟩
        have t := b c (bound o) o
        rw [mv_cancel l] at t;exact (no (mv_ge c) t).elim
      have e' := two w a
      rw [Affine.base z (by omega : 0 < r) h];omega
    obtain ⟨h,a,p⟩ := (split_last (code s) i).resolve_left (fun t => t x)
    have o := sc.active p k0 x
    have t0 := p.left
    have y' := mv_ge (e:=e) o
    obtain ⟨q',f',b'⟩ := Affine.align sc tc (by rw [wa,wb];unfold mv;split <;> omega) wa f b p o
    obtain ⟨s',w',x',_,r1⟩ := Affine.reduce w p
    obtain ⟨t',z',x0,r0,r2⟩ := Affine.reduce z q'
    have u' : Attached (code s') 0 2 := by rw [x',← lower p];exact (u.next p o 1).take _
    have v' : After (code t') e r := by rw [x0,← lower q'];exact (v.next q' y' 1).take _
    rw [← x',← x0] at f' b'
    have recur := ih _ (by omega : num s'.val i < n) u' v' f' b' w' z' rfl
    rw [r0 r (d.trans_le y)] at recur
    omega

theorem value (u : Attached (code s) 0 2) (v : After (code t) e r)
    (f : Maps 2 e (code s) (code t) (code s).n) (b : Maps e 2 (code t) (code s) (code t).n)
    (m : (code s).n + e = (code t).n + 2) (l : 2 ≤ i) (w : i < len s) :
    num t.val (mv 2 e i)+1 = num s.val i + num t.val r := by
  let a := OmegaY.Expansion.Dynamics.take s (i+1)
  let c := OmegaY.Expansion.Dynamics.take t (mv 2 e i+1)
  have k := v.early
  have h := mv_ge (e:=e) l
  have d : mv 2 e (i+1) = mv 2 e i+1 := by unfold mv;split_ifs <;> omega
  have f' : Maps 2 e (code a) (code c) (code a).n := by
    unfold a c;rw [code_take,code_take,← d];exact Nest.cut_map f _
  have b' : Maps e 2 (code c) (code a) (code c).n := by
    unfold a c;rw [code_take,code_take,← d];exact Nest.cut_flip b (by omega)
  rw [code_n,code_n] at m
  have z : mv 2 e i < len t := by unfold mv;split <;> omega
  have q := end_value (s:=a) (t:=c) (by unfold a;rw [code_take];exact u.take _)
    (r:=r) (by unfold c;rw [code_take];exact v.take _) f' b' l
    (by change (s.val.take _).length = _;rw [List.length_take,min_eq_left w])
    (by change (t.val.take _).length = _;rw [List.length_take,min_eq_left z])
  change num (t.val.take (mv 2 e i+1)) (mv 2 e i)+1 = num (s.val.take (i+1)) i +
    num (t.val.take (mv 2 e i+1)) r at q
  rwa [num_take _ (by omega),num_take _ (by omega),num_take _ (by omega)] at q

end R5Series.Figure.Gate.Move
