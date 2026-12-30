import R5GlobalFigure

/-! 任意等秩后段的精确消去律。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Translator (EqualRank)
open R5Series.Figure (Data raw)
open BTBMS BTBMS.Scan BTBMS.Closure
open scoped Ordinal
variable {s y : GeneratedExpr} {b t : Cut} {x z : Forest} {w : List ℕ}

def suffix (n : ℕ) (x : Forest) : Forest := Tree.map (· - n) (.node (x.cols.drop n))

theorem suffix_plus (x z : Forest) : suffix x.cols.length (plus x z) = z := by
  unfold suffix plus
  rw [Tree.cols,List.drop_left]
  have v : Tree.node (shift 0 x.cols.length z).cols = shift 0 x.cols.length z := by
    cases shift 0 x.cols.length z;rfl
  rw [v,shift,map_map_D7,show (fun p => p - x.cols.length) ∘ shiftVal 0 x.cols.length = id by
    funext p;simp [shiftVal],treeMap_id]

theorem plus_cols (x z : Forest) : (plus x z).cols.length = x.cols.length + z.cols.length := by
  obtain ⟨cs⟩ := z
  simp [plus,shift,Tree.map,Tree.cols,treeMapCols_eq_map]

def join (p q : Data) : Data := (p.1 ++ q.1,plus p.2 q.2)

def Head (p : Data) : Prop := ∃ s b, p = raw s b ∧ Room s b

theorem Head.rank {p : Data} (h : Head p) : EqualRank p.1 p.2 := by
  obtain ⟨s,b,rfl,h⟩ := h;exact ⟨s,b,rfl,rfl,h.eq⟩

theorem Head.join {p q : Data} (h : Head p) (u : EqualRank q.1 q.2)
    (l : q.1 < p.1 ++ [2]) : EqualRank (join p q).1 (join p q).2 := by
  obtain ⟨s,b,rfl,h⟩ := h
  obtain ⟨a,c,e,f,g⟩ := u
  unfold R5Global.join
  rw [← e,← f]
  exact h.add g ((h.less a).mpr (by rw [e];exact l))

theorem WeakRoom.interval {v : GeneratedExpr} (r : WeakRoom s v) (a : rho s ≤ rho y) (l : rho y < rho s * ω) :
    ∃ u : GeneratedExpr, y.val.val = s.val.val ++ u.val.val ∧ rho u < rho s * ω ∧
      rho y = rho s + rho u := by
  have z := (Ordinal.sub_le_self (rho y) (rho s)).trans_lt l
  obtain ⟨u,e,_⟩ := OmegaY.PTO.below (z.trans_eq r.rank.symm)
  have p := e.trans_lt z
  obtain ⟨y',d,k⟩ := r.add (p.trans_eq r.rank.symm)
  have g : rho y = rho s + rho u := by rw [e,Ordinal.add_sub_cancel_of_le a]
  have q : y = y' := (Ordinal.typein_inj OmegaY.PTO.Before).mp (g.trans k.symm)
  exact ⟨u,by rw [q,d],p,g⟩

theorem Room.cancel (h : Room s b) (d : w < [2]) :
    EqualRank (s.val.val ++ w) (plus b.val.val x) ↔ EqualRank w x ∧ w < s.val.val ++ [2] := by
  refine ⟨?_,fun ⟨e,l⟩ => Head.join (p:=raw s b) (q:=(w,x)) ⟨s,b,rfl,h⟩ e l⟩
  rintro ⟨v,c,hv,hc,g⟩
  have lb : rho s ≤ rho v := by
    apply le_of_not_gt
    intro o
    have k : v.val.val < s.val.val := (Ordinal.typein_lt_typein OmegaY.PTO.Before).mp o
    rw [hv] at k;exact (List.prefix_append s.val.val w).le k
  have ub : rho v < rho s * ω := by
    rw [h.less,hv];exact List.Lex.append_left (· < ·) d _
  obtain ⟨y,o⟩ := h.weak
  obtain ⟨u,e,z,r⟩ := o.interval lb ub
  have ew : u.val.val = w := List.append_cancel_left (e.symm.trans hv)
  let t := R5WEquality.iso u
  have m : rho u = R t := (R5HighIntegrate.rank R5WEquality.iso u).symm
  have q := h.add m z
  have k : plus b.val.val t.val.val = plus b.val.val x :=
    (q.identify (show EqualRank (s.val.val ++ w) (plus b.val.val x) from ⟨v,c,hv,hc,g⟩)).mp (by rw [ew])
  have t0 := congrArg (suffix b.val.val.cols.length) k
  rw [suffix_plus,suffix_plus] at t0
  exact ⟨⟨u,t,ew,t0,m⟩,by rw [← ew];exact (h.less _).mp z⟩

end R5Global
