import R5SeriesFigureAnchorMove

/-! 单出口上界以下的每个正序数都可作为指标。内部允许后继和任意多个空列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Level Bridge Matched)
open OmegaY.PTO (rho b)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K j r n : ℕ} {y u v : GeneratedExpr} {x t z : Cut} {p q : Data}

def Index (K : ℕ) (q : Data) := ∃ v z, q = raw v z ∧ 0 < R z ∧ rho v = b (K+2) * ω ^ R z

theorem Index.info (a : Index K (raw v z)) : 0 < R z ∧ rho v = b (K+2)*ω ^ R z := by
  obtain ⟨u,x,g,w⟩ := a
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj g;exact w

theorem root_positive (K : ℕ) : 0 < b (K+2) := by
  rw [← fixed (by omega : 1 ≤ K+2)];exact opow_pos _ omega0_pos

theorem Index.lt (a : Index K p) (d : Index K q) : p.1 < q.1 ↔ p.2 < q.2 := by
  obtain ⟨u,x,rfl,_,v⟩ := a
  obtain ⟨y,z,rfl,_,f⟩ := d
  change u.val.val < y.val.val ↔ x.val.val < z.val.val
  rw [← All.compareY,v,f,(isNormal_mul_right (root_positive K)).strictMono.lt_iff_lt,
    (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt,Nest.rank_lt]

theorem Index.equal (a : Index K p) (d : Index K q) : p.1 = q.1 ↔ p.2 = q.2 := by
  constructor
  · intro h;exact le_antisymm (le_of_not_gt (fun u => h.not_gt ((d.lt a).mpr u)))
      (le_of_not_gt (fun u => h.not_lt ((a.lt d).mpr u)))
  intro h;exact le_antisymm (le_of_not_gt (fun u => h.not_gt ((d.lt a).mp u)))
    (le_of_not_gt (fun u => h.not_lt ((a.lt d).mp u)))

theorem Index.matched (a : Matched K p) : Index K p := by
  obtain ⟨y,x,rfl,l⟩ := a
  refine ⟨_,_,rfl,(root_positive K).trans l.upper,?_⟩
  rw [← core,wt_power (cross_zero _ _) (by decide : 0 < 2) l.attached,l.base,l.fixed.eq]
  rw [show wt 0 (R5Series.base (K+2)) = b (K+2) from core _]

theorem level (g : Good K p) : Matched K p := by
  obtain ⟨y,x,rfl,s⟩ := g
  obtain ⟨_,t,_⟩ := s.trace
  exact ⟨y,x,rfl,s.beginY,t.chain,s.attached,Grid.solve _ t rfl⟩

namespace Anchor

theorem shape_at (a : Anchor K j r y x) : Roof K j r (raw y x) := by
  refine ⟨⟨y,x,rfl,a.shape⟩,a.wide,a.len,?_⟩
  change (code x).columns[j]? = _
  have b := a.count
  conv => lhs;rw [a.col]
  rw [List.getElem?_append_right b.le,b,Nat.sub_self];rfl

theorem place (a : Anchor K j r y x) (g : 0 < R z) (h : R z < R x) :
    ∃ v u, ∃ t : Cut, Index K (raw v z) ∧ Bridge K (j+2) (r+2) a.mark.peak.down (board v) (board u) ∧
      code t = Socket.out ((code x).columns.take j) r (code z) ∧ R t < R x ∧ wt 2 (board v) = R z := by
  obtain ⟨n,v0⟩ := R5PointAnchor.cofinal h
  have w := a.earlier
  obtain ⟨t,d,f⟩ := Rows.shrink (by rw [a.count];exact w) (a.next_code n) v0
  have ne : code x ≠ .nil := by
    intro b;have k := a.len;rw [b,TBMS.Native.Expr.columns] at k;contradiction
  obtain ⟨A,B,c,m⟩ := (a.bridge n).descend (v0.trans_eq (a.fixed n).eq.symm)
  obtain ⟨u,rfl⟩ := c.image
  obtain ⟨v,rfl⟩ := c.real
  refine ⟨v,u,t,⟨_,_,rfl,g,?_⟩,c,f,d.trans_lt (R5PointAnchor.smaller ne _),m⟩
  rw [← core,wt_power (cross_zero _ _) (by decide : 0 < 2) c.attached,c.base,m]
  rw [show wt 0 (R5Series.base (K+2)) = b (K+2) from core _]

theorem start (a : Anchor K j r y x) (c : Bridge K (j+2) (r+2) a.mark.peak.down (board v) (board u))
    (w : 2 < (board v).n) : (board u).take (j+2) = (board y).take (j+2) := by
  have d := c.len
  rw [← take_take _ (Nat.le_succ (j+2)),c.front w]
  exact take_eq (a.mark.peak.down_same.trans (take_same _ _).symm)
    (by rw [Peak.down_n];omega) (by rw [take_n,a.size];omega)

theorem result (a : Anchor K j r y x) (c : Bridge K (j+2) (r+2) a.mark.peak.down (board v) (board u))
    (w : 2 < (board v).n) (h : wt 2 (board v) = R z)
    (f : code t = Socket.out ((code x).columns.take j) r (code z)) : Level K (board u) t := by
  have e := a.start c w
  have d := c.len
  have q := a.wide
  obtain ⟨_,m,g⟩ := a.site
  have s := Grid.Trace.part (A:=board u) (by omega : j+2 ≤ (board u).n)
    (by rw [e];exact m) c.exit g (c.rank.symm.trans h)
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ j+2),e,take_take _ (by omega),a.shape.beginY],
    s.chain,c.attached',Grid.solve _ s (by rw [f,Socket.out_cols])⟩

end Anchor
end
end R5Series.Figure.Gate
