import R5SeriesFigureDepth
import R5SeriesFigureAdjacent

/-! 末数减一时，第二父号也沿自己的第二父链向上一步，直到只剩底行。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Series.Figure.Digit
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr)
open Grid (Stamp)
variable {u i j m K f : ℕ} {s : Expr} {x : BTBMS.Forest} {p : Data}

theorem base_diff (w : len s = u+1+1) (q : Stamp (code s) (u+1) u 2) (b : Base s) :
    s.val[u+1]? = s.val[u]?.map (fun n => n + 2) := by
  obtain ⟨t,w',e,g,h⟩ := down w q.peak
  have z := root_step b q
  have y := adjacent w' (by rw [e];exact z)
  rw [h,y,g,Option.map_map];rfl

theorem by_height (w : len s = u+1+1) (q : Stamp (code s) (u+1) u (m+2))
    (a : Public m) (v : Branch s x u) (b : Base s) (l : m ≤ f) :
    s.val[u+1]? = s.val[u]?.map (fun n => n + (height x f m + 2)) := by
  induction f generalizing s m with
  | zero =>
    obtain rfl : m=0 := by omega
    rw [hzero];exact base_diff w q b
  | succ f ih =>
    rcases a with rfl|a
    · rw [hzero];exact base_diff w q b
    obtain ⟨t,w',e,g,h⟩ := down w q.peak
    have d : m+2 ≤ u := q.order
    obtain ⟨r,z,o⟩ := v a d
    have q' := q.reduce z
    have e' : Same (code t) (code s) (u+1) := by rw [e];exact q.peak.down_same
    rw [← e] at q'
    have r' := lt z.high
    have b' : Base t := fun {_ _} h => b ((e' (by omega : 2 < u+1)).mp h)
    have ih' := ih w' q' o (v.same e') b' (by omega)
    rw [h,ih',g,hsucc _ _ (by omega : 0 < m),Option.map_map]
    congr 1

theorem formula (a : Reach K p) (l : 3 ≤ i) (w : i < width p) :
    p.1[i+2]? = p.1[i+1]?.map (fun n => n+jump p.2 i) := by
  have g := a.good
  obtain ⟨y,z,rfl,v⟩ := a.good
  obtain ⟨q,b,t,h⟩ := Branch.of_reach a v l w
  let r := OmegaY.Expansion.Dynamics.take y.val (i+2+1)
  have w' : len r = i+1+1+1 := by
    change (y.val.val.take (i+2+1)).length = _
    have e := g.len
    change y.val.val.length = _ at e
    rw [List.length_take];omega
  have f : Same (code r) (board y) (i+2+1) := by
    unfold r;rw [code_take];exact take_same _ _
  have u := q.same (f (Nat.lt_succ_self (i+2))).symm
  have t' : Branch r z.val.val (i+1) := t.same (f.restrict (by omega))
  have c : Base r := fun {_ _} v => h ((f (by omega : 2 < i+2+1)).mp v)
  have m : parent z.val.val i ≤ i := (g.earlier (by omega) w).le
  have d := by_height w' u b t' c m
  change (y.val.val.take (i+2+1))[i+2]? = (y.val.val.take (i+2+1))[i+1]?.map
    (fun n => n+jump z.val.val i) at d
  rw [List.getElem?_take_of_lt (by omega : i+2 < i+2+1),
    List.getElem?_take_of_lt (by omega : i+1 < i+2+1)] at d
  exact d

end R5Series.Figure.Digit
