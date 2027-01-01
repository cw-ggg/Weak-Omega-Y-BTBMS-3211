import R5ZTreeYGap
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem Early.down (c : Early A) (p : A.Peak x h a) : Early p.down := by
  intro g i j l y
  have z := bound y
  rw [p.down_n] at z
  rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|z
  · rcases lt_or_ge i a with t|t
    · exact c l ((p.left_iff t).mp y)
    exact c l ((p.right_iff t).mp y).1
  exact c l ((p.down_same z).mp y)

theorem last_bias (k : (code s).Slide (code t) 2 L (x+1)) (c : Early (code s))
    (f : Middle (code t) L) (z : (code s).Touch 2 x) (y : 2 < x)
    (w : len s = x+1) (v : len t = x+L+1) (locs : Loc (code s) 2 G) :
    num t.val (x+L) + num s.val 2 = num s.val x + num t.val (2+L) := by
  generalize e : num s.val x = n
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    have u := z
    obtain ⟨_,q⟩ := u
    obtain ⟨h,a,p⟩ := (split_last _ _).resolve_left (fun b => b q)
    have t' := k.peak (Single.push y L) p
    by_cases m : a = 2 ∧ h = G
    · obtain ⟨rfl,rfl⟩ := m
      have g : (code t).Peak (x+L) G (2+L) := by
        rw [push_right y.le,push_at] at t';exact t'
      rw [low_digit w p] at e
      have r := low_digit v g
      omega
    have z' : StopBelow (code s) (code t) (push 2 L) a h := by
      by_cases l : a = 2
      · subst a;apply k.below_of_early (by omega)
        intro g i t b;rw [push_at] at b;rw [f t b]
        exact (minG p.bit).lt_of_ne (fun r => m ⟨rfl,r.symm⟩)
      exact Slide.stop_of_ne _ _ l
    have d := k.down (Single.push y L) p t' z' (open_gap k c f p.bit)
    have g : (code t).Peak (x+L) (h.map (push 2 L)) (push 2 L a) := by rwa [push_right y.le] at t'
    rw [move_down (push_right y.le) rfl t' g] at d
    have r : p.down.Touch 2 x := by
      by_cases l : a = 2
      · subst a;exact touch (p.edge_iff.mpr ⟨locs,(minG p.bit).lt_of_ne (fun e => m ⟨rfl,e.symm⟩)⟩)
      exact p.survives z (Ne.symm l)
    have b := c.down p
    have f' : Middle g.down L := fun ⦃_ _⦄ a h => f a ((g.down_same (by omega : 2+L < x+L)).mp h)
    have loc' := (p.down_same.loc y).mpr locs
    obtain ⟨s',w',a',s₀,s₁⟩ := Figure.Affine.reduce w p
    obtain ⟨t'',v',b',t₀,t₁⟩ := Figure.Affine.reduce v g
    have d' : (code s').Slide (code t'') 2 L (x+1) := by rw [a',b'];exact d
    rw [←a'] at r b loc';rw [←b'] at f'
    have h' := ih _ (by omega : num s'.val x < n) d' b f' r w' v' loc' rfl
    rw [s₀ 2 y,t₀ _ (by omega : 2+L < x+L)] at h';omega

theorem digit (k : (code s).Slide (code t) 2 L (x+1)) (h : Input s) (f : Middle (code t) L)
    (l : 2 < x) (w : x < len s) (v : x+L < len t) :
    num t.val (x+L) + 4 = num s.val x + num t.val (2+L) := by
  let a := Dynamics.take s (x+1)
  let r := Dynamics.take t (x+L+1)
  have k' : (code a).Slide (code r) 2 L (x+1) := by
    unfold a r;rw [code_take,code_take]
    apply (k.source (take_same _ _)).target (take_same _ _).symm
    intro i b;unfold push;split <;> omega
  have u : Same (code a) (code s) (x+1) := by unfold a;rw [code_take];exact take_same _ _
  have z := under_digits (s:=s) l w (by rw [h.four];exact fun _ i y => h.body i (y.trans_lt w))
  have c : Early (code a) := by
    unfold a;rw [code_take];exact fun ⦃_ _ _⦄ l y => early h l (take_bit.mp y).2
  have y := last_bias k' c (by unfold r;rw [code_take];exact fun ⦃_ _⦄ z t => f z (take_bit.mp t).2)
    (z.change u (Nat.lt_succ_self _)) l (List.length_take.trans (min_eq_left w))
    (List.length_take.trans (min_eq_left v)) ((u.loc (Nat.lt_succ_of_lt l)).mpr
      (base_loc h.strong.toThin (l.trans w)))
  change num (t.val.take _) _ + num (s.val.take _) _ = num (s.val.take _) _ + num (t.val.take _) _ at y
  rwa [num_take _ (by omega),num_take _ (by omega),num_take _ (by omega),num_take _ (by omega),h.four] at y
end R5ZTreeY
