import R5SeriesFigureBridge

/-! 共同前缀与局部秩。指定的较小秩下降到位后，秩唯一性确定原始生成词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5PointAnchor (code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B C : Table} {K d e r i j x n : ℕ} {v u : GeneratedExpr} {z : Cut} {p : Data}

structure Level (K : ℕ) (A : Table) (z : Cut) : Prop where
  front : A.take 5 = beginAt (K+2)
  linked : Linked A 2 A.n
  attached : Attached A 0 2
  fixed : EqualFixed A z

def Matched (K : ℕ) (p : Data) := ∃ v z, p = raw v z ∧ Level K (board v) z

theorem Level.wide (s : Level K A z) : 5 ≤ A.n := by
  have w := congrArg Table.n s.front
  rw [take_n,begin_n (by omega : 1 ≤ K+2)] at w;omega

theorem Level.base (s : Level K A z) : A.take 2 = R5Series.base (K+2) := by
  rw [← take_take _ (by decide : 2 ≤ 5),s.front,begin2 (by omega : 1 ≤ K+2)]

theorem Level.upper (s : Level K A z) : OmegaY.PTO.b (K+2) < R z := by
  have h := wt_take (d:=2) (A:=A) (m:=4) (by decide) (by have := s.wide;omega)
  rw [← take_take _ (by decide : 4 ≤ 5),s.front,begin4 (by omega : 1 ≤ K+2),
    lifted (by omega : 1 ≤ K+2),s.fixed.eq] at h
  exact h

theorem restore (a : Attached (board v) 0 2) (h : (board v).take 2 = R5Series.base (K+2))
    (t : wt 2 (board v) = R z) (f : ω ^ R z = R z) (b : OmegaY.PTO.b (K+2) < R z) : rho v = R z := by
  rw [← core,wt_power (cross_zero _ _) (by decide : 0 < 2) a,h,t,
    show wt 0 (R5Series.base (K+2)) = OmegaY.PTO.b (K+2) from core _]
  exact R5TriAnchor.attach_fixed (fixed (by omega)) f b

theorem Level.rank (s : Level K (board v) z) : rho v = R z :=
  restore s.attached s.base s.fixed.eq s.fixed.fixed s.upper

theorem Level.header (s : Level K (board v) z) : v.val.val.take 5 = R5PointWeak.A (K+4) := by
  have t : OmegaY.Expansion.Dynamics.take v.val 5 = (R5PointWeak.Seam.entry (K+2)).val := by
    apply code_injective;rw [code_take];exact s.front
  exact (congrArg Subtype.val t).trans (R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2))

theorem Matched.rank (s : Matched K p) : R5Translator.EqualRank p.1 p.2 := by
  obtain ⟨v,z,rfl,l⟩ := s;exact ⟨v,z,rfl,rfl,l.rank⟩

theorem Matched.header (s : Matched K p) : p.1.take 5 = R5PointWeak.A (K+4) := by
  obtain ⟨v,z,rfl,l⟩ := s;exact l.header

theorem Matched.tier (s : Matched K p) : tierY p.1 = K := by
  rw [tierY,← List.getElem?_take_of_lt (by decide : 1 < 5),s.header]
  change K+4-4 = K;omega

theorem Matched.root (s : Matched K p) : Affine.num p.1 2 = 2 := by
  rw [← Affine.num_take _ (by decide : 2 < 5),s.header];rfl

theorem Matched.length (s : Matched K p) : 5 ≤ p.1.length := by
  obtain ⟨v,z,rfl,l⟩ := s
  have w := l.wide;rw [board,code_n] at w;exact w

theorem of_reach (s : Reach K p) : Matched K p := by
  obtain ⟨v,z,rfl,t⟩ := s.good
  obtain ⟨_,c,_⟩ := t.trace
  exact ⟨_,_,rfl,t.beginY,c.chain,t.attached,Grid.solve _ c rfl⟩

theorem Bridge.identify (b : Bridge K e r C A B) (l : Level K (board v) z)
    (t : wt 2 A = R z) : A = board v := by
  obtain ⟨u,rfl⟩ := b.real
  have q : rho u = R z := restore b.attached b.base t l.fixed.fixed l.upper
  have h := R5WEquality.iso.injective ((R5Series.image R5WEquality.iso q).trans (R5Series.image R5WEquality.iso l.rank).symm)
  rw [h]

theorem Bridge.send (b : Bridge K e r C A B) (l : Level K (board v) z)
    (t : R z ≤ wt 2 A) : ∃ u, Bridge K e r C (board v) (board u) := by
  obtain ⟨D,E,f,h⟩ := b.descend t
  obtain ⟨w,rfl⟩ := f.image
  rw [f.identify l h] at f
  exact ⟨_,f⟩

end
end R5Series.Figure.Nest
