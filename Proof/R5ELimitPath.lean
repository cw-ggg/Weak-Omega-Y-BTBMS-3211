import R5ELimitOne
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Global.Layers.ELimit
open R5Series
open R5Series.Figure (Data raw width)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
variable {a b u : Expr} {c d : Column} {p n j : ℕ} {x y z : Cut} {cs ds ts : List Column}

structure Crosses (b : Expr) (x y : Cut) : Prop where
  long : 1 < (code x).columns.length
  last : (code x).columns.getLast? ≠ some duo
  inside : (code x).columns ++ [duo] <+: (code y).columns
  left : ¬ (code x).columns ++ [duo] <+: b.columns
  more : (code x).columns.length+1 < (code y).columns.length

theorem Crosses.width (w : Crosses (b.snoc d) x y) (k : b.columns <+: (code y).columns) :
    b.columns.length ≤ (code x).columns.length := by
  by_contra! h
  apply w.left
  have f := List.prefix_or_prefix_of_prefix w.inside k
  apply List.IsPrefix.trans _ (show b.columns <+: (b.snoc d).columns from List.prefix_append _ _)
  rcases f with l|l
  · exact l
  exact (l.eq_of_length ((show b.columns.length = ((code x).columns ++ [duo]).length from
    l.length_le.antisymm (by rw [List.length_append,List.length_singleton];omega)))).symm ▸ List.prefix_refl _

theorem Crosses.impossible (w : Crosses (b.snoc d) x y) (e : code y = b.snoc c) : False := by
  have t := w.width (by rw [e];exact List.prefix_append _ _)
  have k := w.more;rw [e,Expr.columns,List.length_append,List.length_singleton] at k;omega

theorem spliceCap {q : Data} (e : q.2 = x.val.val) (w : Crosses (b.snoc (c.snoc p a)) x y)
    (g : Generated (b.snoc (c.snoc p a)))
    (h : splice 0 (b.snoc (c.snoc p a)) ⟨p,b.columns.length+1,c,0,false⟩ n = some (code y)) : OnB q := by
  let d := c.snoc p a
  have t := (Scope.last_fits (Scope.ok_snoc.mp (Scope.generated_ok g)).2)
  have pos : 0 < p := t.1
  have lim : p ≤ b.columns.length := by have z : p < 0+b.columns.length+1 := t.2.1;omega
  have src : Expr.ofColumns ((b.snoc d).columns.drop p) = (Expr.ofColumns (b.columns.drop p)).snoc d := by
    apply Scope.cols_inj
    rw [TBMSY.Band.list_columns,Expr.columns,List.drop_append_of_le_length lim,Expr.columns,
      TBMSY.Band.list_columns]
  unfold splice at h
  dsimp only at h
  split at h
  · contradiction
  rw [Nat.sub_zero,src,if_neg (by simp),replace,fixed0] at h
  have a0 := congrArg Expr.columns (Option.some.inj h).symm
  rw [TBMSY.Band.list_columns] at a0
  have k := w.width ⟨_,a0.symm⟩
  rcases lim.eq_or_lt with u|u
  · rw [List.drop_eq_nil_of_le u.ge,show Expr.ofColumns [] = .nil from rfl,← u,Nat.add_sub_cancel_left] at a0
    rw [Expr.columns,List.getElem?_append_left (by omega)] at a0
    exact (oneStep u g w.long w.last w.inside k a0).elim
  exact position a0 (follows_loop pos u t.2.2.2.1 _ _ _) w.inside k e

theorem crossCap {q : Data} (e : q.2 = x.val.val) (w : Crosses (b.snoc (c.snoc p a)) x y)
    (g : Generated (b.snoc (c.snoc p a))) (h : Raw.fs (b.snoc (c.snoc p a)) n = some (code y)) : OnB q := by
  rw [Raw.fs,Raw.run,Nat.zero_add] at h
  cases z : locate (b.columns.length+1) a with
  | none => rw [z] at h;exact spliceCap e w g h
  | some f =>
    rw [z] at h;dsimp only at h
    split at h
    · exact (w.impossible (Option.some.inj h).symm).elim
    split at h
    · obtain ⟨_,_,j⟩ := Option.map_eq_some_iff.mp h;exact (w.impossible j.symm).elim
    obtain ⟨_,j⟩ := Ordinary.limited h;exact (w.impossible j).elim

theorem descendB {q : Data} (e : q.2 = x.val.val) (h : 1 < (code x).columns.length)
    (m : (code x).columns.getLast? ≠ some duo) (d : code z = (code x).snoc duo)
    (l : R z < R y) : (code z).columns <+: (code y).columns ∨ OnB q := by
  induction y using R5WEqualityWindow.orderF.wf.induction with
  | h y ih =>
    by_cases v : (code z).columns <+: (code y).columns
    · exact .inl v
    right
    have ne : code y ≠ .nil := fun b => l.not_ge ((R5PointAnchor.rank_nil b).trans_le bot_le)
    obtain ⟨n,s⟩ := R5PointAnchor.cofinal l
    rcases R5PointAnchor.split_word (code y) with a|⟨b,a⟩|u
    · contradiction
    · have k := R5PointAnchor.drop _ a n
      have j : ¬ (code z).columns <+: (code (child y n)).columns := by
        rw [k];exact fun t => v (by rw [a];exact t.trans (List.prefix_append _ _))
      exact (ih _ (R5PointAnchor.prior ne n) (s.lt_of_ne fun t => j (by rw [Figure.Gate.Anchor.eq_rank t]))).resolve_left j
    have r := s.trans_lt (R5PointAnchor.increasing u (Nat.lt_succ_self n))
    rcases ih _ (R5PointAnchor.prior ne (n+1)) r with j|j
    · obtain ⟨b,c,p,k,t⟩ := u
      have g := R5PointAnchor.gen y
      have w := R5PointAnchor.fs y (n+1)
      have sz := Ordinary.long j r
      rw [d,Expr.columns,List.length_append,List.length_singleton] at sz
      rw [d,Expr.columns] at j v
      rw [t] at g w v
      exact crossCap e ⟨h,m,j,v,sz⟩ g w
    exact j

theorem unitB {q : Data} (e : q.2 = x.val.val) (d : code x = one) : OnB q := by
  have g : Raw.fs (code (R5TriProbe.node 0)) 2 = some (one.snoc (duo.snoc 1 .nil)) := by rw [Ord.node_eq];rfl
  have m := R5PointAnchor.copy_two duo
  rw [← R5PointAnchor.next_code g] at m
  exact nextCap (c:=raiseColumn 1 1 duo) (y:=child (child (R5TriProbe.node 0) 2) 2) e
    (by rw [d,R5PointAnchor.next_code m];exact List.prefix_refl _) (by decide)

open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Global.Level (J)
open OneY.PairPTO (epsilonAbove)
open Eps (LastY cert door last_iff)

theorem ordAll {K : ℕ} {s : GeneratedExpr} (m : Beyond.Inner K (raw s x)) (h : LastY s.val.val)
    (l : epsilonAbove (R x) < J K) : OnB (raw s x) := by
  obtain ⟨_,z,d⟩ := door (cert m h.1)
  have size : 1 < (code x).columns.length ∨ code x = one := by
    obtain ⟨cs,f⟩ := d.outer.1
    cases cs with
    | nil => exact .inr (Scope.cols_inj f)
    | cons => left;rw [f];simp
  rcases size with k|k
  · have last : (code x).columns.getLast? ≠ some duo := ((last_iff m).mp h).2.2
    have b : R z < R (Ord.Jk (K+1)) := d.rank.trans_lt (l.trans_eq (jump_eq _))
    rcases descendB (q:=raw s x) (x:=x) rfl k last d.col b with c|c
    · have r := Ordinary.long c b;rw [d.col,Expr.columns,Ord.Jcols] at r;simp at r;omega
    exact c
  exact unitB (x:=x) rfl k

end R5Global.Layers.ELimit
