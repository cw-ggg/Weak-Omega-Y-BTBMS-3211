import R5SeriesFigureArchInput

/-! 任意完整正父号代换后，可再接双零父号位和任意不超过原指标的移位闭段。非紧邻情形恢复更大指标界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}

def Near (j r : ℕ) (p : Data) := j = r+1 ∧ All.first p.2 r = 0
instance (j r : ℕ) (p : Data) : Decidable (Near j r p) := by unfold Near;infer_instance

def cap (j r : ℕ) (p q : Data) := if Near j r p then q else four (pack j r p q)

noncomputable section
open Cycle (Deck Copy)

theorem far {d : Cut} {P : Points} {m : ℕ} (c : Copy K v t r y x A d)
    (p0 : Trace (board v) (code t).columns P) (s0 : P m.succ.succ m) (g : m ≤ r)
    (f : Stamp (board v) (r+2+1) (r+2) (m+2)) (e : (code t).columns[r+1]? = some (dbl r m))
    (l : Short K (four (raw v t))) : Holds K (raw v t) (four (raw v t)) := by
  have k := Wave.root_zero p0
  have n := Trace.mark c.size (c.step.over.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code t).columns P by rw [c.step.over.front];exact p0)
    c.step.mark k k
  rw [← c.head] at n
  refine double c.step ⟨_,p0,k⟩ ((c.second f e).flatten n ?_).1 l
  rcases g.eq_or_lt with rfl|g
  · have q := (List.getElem?_eq_some_iff.mp e).1
    rw [c.root,Cycle.Copy.count (by omega : m < (code t).columns.length)]
    exact .inr ⟨rfl,rfl⟩
  rw [push_left (by omega : m+2 < r+2),TBMSY.BTBMS.NER.bump,if_pos g]
  exact .inl s0

theorem start (a : Roof K j r p) (g : 0 < r) (m : Short K q) (l : q.2 < p.2) :
    let s := pack j r p q
    q.2 < s.2 ∧ Holds K s (cap j r p q) ∧ Holds K s q := by
  obtain ⟨y,x,rfl,k⟩ := anchor a g
  obtain ⟨u,b,rfl,m⟩ := Zero.real m
  obtain ⟨v,t,C,e,o,f,h⟩ := input k m ((Nest.rank_lt _ _).mpr l)
  have s := Fall.marked a g m l
  have pr := (s.occ.window a g).before s.limit.matched.1.rank
  rw [e] at pr s
  dsimp only [cap]
  rw [e]
  have he : r < j := o.early
  obtain ⟨i,w,n⟩ := o.base
  obtain ⟨P,c,z0⟩ := o.trace
  obtain ⟨w',d,A,d',z⟩ := n.move c
  rcases (show i+1 ≤ j by omega).eq_or_lt with rfl|u0
  · have eq0 : i = r := by omega
    subst i
    have q0 : (cols (raw y x))[r]? = some (dbl 0 0) := by
      rw [← List.getElem?_take_of_lt he,← pr,List.getElem?_take_of_lt he];exact n.col
    have t0 := near o z f m
    rw [if_pos (show Near (r+1) r (raw y x) from ⟨rfl,All.left_dbl q0⟩)]
    exact ⟨h,t0,t0⟩
  obtain ⟨j',y0,n',d0,e0⟩ := o.following n u0
  have z1 := far z c (z0 y0 (by omega)) n' d0 e0 s.short.2
  have w0 : (raw v t).2 < (four (raw v t)).2 := by
    have w1 := (Cycle.blocks s 0).step 0
    rw [Wave.row_zero,Wave.row_one] at w1;exact w1
  have k0 := z1.down m (h.trans w0).le
  exact ⟨h,by split <;> assumption,k0⟩

theorem enter (a : Roof K j r p) (g : 0 < r) (m : Short K q) (l : q.2 < p.2)
    (b : Short K s) (h : s.2 ≤ (cap j r p q).2) : Holds K (pack j r p q) s :=
  (start a g m l).2.1.down b h

end
end R5Series.Figure.Gate.Arch
