import R5SeriesFigureCycleDirect

/-! 在双零父号列之后保留一个任意闭段。复制时同步平移两向表映射。 -/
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

def roof (s q : Data) : Data :=
  ((four s).1 ++ (q.1.drop 2).map (· + 3), placeB (width s+1) (width s) (four s).2 q.2)

noncomputable section

structure Link (K : ℕ) (v : GeneratedExpr) (z : Cut) (y : GeneratedExpr) (x : Cut)
    (u : GeneratedExpr) (b : Cut) (w : GeneratedExpr) (t : Cut) : Prop where
  step : Step K v z y x
  trace : ∃ P, Trace (board v) (code z).columns P ∧ P 2 0
  cap : Short K (raw u b)
  bridge : ∃ C, Bridge K (board y).n (board v).n C (board u) (board w)
  front : (board w).take (board y).n = board y
  out : code t = Socket.out (code x).columns (code z).columns.length (code b)

def Holds (K : ℕ) (s q : Data) := ∃ v z y x u b w t, s = raw v z ∧ q = raw u b ∧ Link K v z y x u b w t

theorem moved {h : Addr} {k : ℕ} (f : Bridge K e r C A B) (v : Roll B D a d) (l : a < e)
    (g : 2 ≤ i) (b : A h i k) : (h.map (mv 2 e)).map (push a d) = h.map (mv 2 (e+d)) := by
  rw [Addr.map_map]
  apply f.left.mapEq _ _ g b
  · intro _ _;have := v.base;simp [mv,push,show 0 < a by omega]
  intro n m
  rw [Function.comp_apply,push_right (l.le.trans (mv_ge m))];unfold mv;split <;> omega

theorem shifted (f : Bridge K e r C A B) (v : Roll B D a d) (l : a < e)
    (z : Slice K D) : Bridge K (e+d) (push a d r) (D.take (e+d+1)) A D := by
  have w := f.len
  have x := v.length
  have u := v.base
  have b := v.after l f.exit
  have c : Cross D (e+d) 2 := fun ⦃_ _ _⦄ i j h => ⟨(b.limit i j h).1,by decide⟩
  refine ⟨f.real,z.real,f.lower,by omega,f.base,fun _ => rfl,f.attached,z.attached,b,?_,?_⟩
  · intro h i k g m y
    have q := v.move.carry (bound (f.forward g m y)) (f.forward g m y)
    have t {n : ℕ} (i : 2 ≤ n) : push a d (mv 2 e n) = mv 2 (e+d) n := by
      rw [push_right (l.le.trans (mv_ge i))];unfold mv;split <;> omega
    rw [moved f v l g y,t g,t (g.trans (Table.lt y).le)] at q;exact q
  intro h i k g m y
  have ge := g.trans (Table.lt y).le
  have h' : k-d < B.n := by omega
  have y' : B (h.map (mv (e+d) e)) (i-d) (k-d) := by
    apply v.move.reflect h'
    have q : (h.map (mv (e+d) e)).map (push a d) = h := by
      rw [Addr.map_map]
      refine (c.mapEq (t:=id) (by intro _ _;simp [mv,push,show 0 < a by omega,show 0 < e+d by omega]) ?_ g y).trans (Addr.map_id _)
      intro n t
      rw [Function.comp_apply,push_right (l.le.trans (mv_ge t))];unfold mv;split <;> simp only [id_eq] <;> omega
    rw [q,push_right (by omega : a ≤ i-d),push_right (by omega : a ≤ k-d),Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)];exact y
  have k0 := f.back (by omega : e ≤ i-d) h' y'
  have eq : (h.map (mv (e+d) e)).map (mv e 2) = h.map (mv (e+d) 2) := by
    rw [Addr.map_map];apply c.mapEq _ _ g y
    · intro _ _;simp [mv,show 0 < e by omega,show 0 < e+d by omega]
    intro n t;unfold Function.comp mv;split_ifs <;> omega
  rw [eq,show mv e 2 (i-d) = mv (e+d) 2 i by unfold mv;split_ifs <;> omega,
    show mv e 2 (k-d) = mv (e+d) 2 k by unfold mv;split_ifs <;> omega] at k0
  exact k0

end
end R5Series.Figure.Gate.Arch
