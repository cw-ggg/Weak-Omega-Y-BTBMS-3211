import R5SeriesFigureCycleAdjacent

/-! 双列迭代的两种真实上确界地址。首组已在入口中时，母项恰是下一个完整代换像。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace Stamp dbl)
open Fall (Mark)
open Wave (peak)
variable {K j r a u m i : ℕ} {v y : GeneratedExpr} {z x t : Cut}
  {cs : List TBMS.Native.Column} {p s : Data}

def Tight (j r : ℕ) (s : Data) := j = r+1 ∧ width s = j+1 ∧
  (cols s)[r]? = some (TBMS.Native.Column.snoc (.snoc .nil 1 .nil) 1 .nil)

instance (j r : ℕ) (s : Data) : Decidable (Tight j r s) := by unfold Tight;infer_instance

def crest (s : Data) := top (peak s)

def limit (j r : ℕ) (s : Data) := if Tight j r s then top s else crest s

theorem Deck.early_iff (b : Deck K (r+1) r v t z cs) :
    (code t).columns.length = r+1+1 ↔ R z = 1 := by
  rw [b.out,Socket.run,List.length_append,List.length_map,b.size,Nat.add_left_cancel_iff]
  constructor
  · intro h
    obtain ⟨ds,e⟩ := R5Global.Ordinary.front b.pos
    rw [e,List.length_cons,Nat.succ_inj] at h;rw [List.length_eq_zero_iff.mp h] at e
    obtain ⟨q,d,g,_⟩ := Nest.Floor.one_exists K
    have f : z = q := R5PointAnchor.code_inj (TBMSY.BTBMS.NER.Raw.Scope.cols_inj (by rw [e,d];rfl))
    rw [f,g]
  intro h;rw [ordinary_one h];rfl

theorem immediate (m : Mark K j r p s) (h : Tight j r s) : Loop K s := by
  obtain ⟨v,t,z,cs,rfl,b⟩ := deck m
  obtain ⟨rfl,o,y⟩ := h
  obtain ⟨u,i,g,_,_,e⟩ := b.at_col b.live b.early
  change (code t).columns[r]? = some (dbl 0 0) at y
  rw [y] at e;cases e
  exact b.first (b.early_iff.mp o) ⟨b.live,b.level,g,y,b.next⟩

theorem delayed (m : Mark K j r p s) (h : ¬ Tight j r s) : Loop K (peak s) := by
  obtain ⟨v,t,z,cs,rfl,b⟩ := deck m
  obtain ⟨u,w,k⟩ := b.base
  obtain ⟨P,c,f⟩ := b.trace
  obtain ⟨y,x,A,d,q⟩ := k.move c
  have l := b.early
  rcases (show u+1 ≤ j by omega).eq_or_lt with rfl|l0
  · obtain rfl : r = u := by omega
    have g : 1 ≤ R z := by rw [← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one];exact Order.succ_le_iff.mpr b.pos
    exact b.adjacent q (g.lt_of_ne (fun m => h ⟨rfl,b.early_iff.mpr m.symm,k.col⟩))
  obtain ⟨i,e,n,t0,d0⟩ := b.following k l0
  exact q.later c (f e (by omega)) n t0 d0

theorem upper (m : Mark K j r p s) : Nest.Matched K (limit j r s) := by
  unfold limit;split
  · exact (immediate m ‹_›).upper
  exact (delayed m ‹_›).upper

theorem immediate_eq (m : Mark K j r p s) (h : Tight j r s) :
    Occupied K j r p (top s) ∧ Affine.num p.1 (r+2) + 1 = 5 := by
  obtain ⟨t,c,y,k⟩ := m.expansion
  have l : (top s).2 = t.2 := by
    apply All.cols_inj (p:=top s) (q:=t)
    rw [top_cols,k,h.2.1,h.1,show r+1+1-2=r by omega]
  have f := ((immediate m h).upper.rank.identify (c.matched m.roof m.pos).rank).mpr l
  have eq : top s = t := Prod.ext f l
  rw [← eq] at c
  rw [y] at f;change s.1 ++ [5] = _ at f
  exact ⟨c,by simpa using f.symm⟩

end R5Series.Figure.Gate.Cycle
