import R5SeriesFigureArchSpan

/-! 字面界生成的充要条件，实际母项与原指标后继像的关系。 -/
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
open R5Translator (EqualRank)
open Wave (Real)
variable {t0 : Data}

def limit (j r : ℕ) (p q : Data) :=
  if Near j r p then pack j r p (bump q) else peak (pack j r p q)

theorem possible (b : Mark K j r p s) (a0 : Real K t0) (e : t0.2 = (peak s).2) : ¬Near j r p := by
  intro h
  obtain ⟨_,_,d0,_,_,k⟩ := near_bound b h
  obtain ⟨_,f⟩ := d0.cofinal a0 (e.trans_lt k)
  exact (f.trans (d0.stack.inside _)).ne e

theorem ordinary_peak (b : Mark K j r p s) : (∃ z : Cut, z.val.val = (peak s).2) ↔ ¬Near j r p := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨v,rfl⟩ := R5WEquality.iso.surjective z
    exact possible b (.inl (show EqualRank (raw v (R5WEquality.iso v)).1 (raw v (R5WEquality.iso v)).2 from
      ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩)) e
  intro h;obtain ⟨_,z,e,_⟩ := (high b h).matched;exact ⟨_,(congrArg Prod.snd e).symm⟩

theorem weak_peak (b : Mark K j r p s) : (∃ v : GeneratedExpr, v.val.val = (peak s).1) ↔ ¬Near j r p := by
  constructor
  · rintro ⟨v,e⟩ h
    obtain ⟨_,_,d0,_,_,k⟩ := near_bound b h
    have a0 : Real K (raw v (R5WEquality.iso v)) := .inl ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩
    obtain ⟨_,g⟩ := d0.cofinal a0 (((compare b a0).mp e.le).trans_lt k)
    exact ((a0.upper (d0.all _).before.matched.1 g).trans (d0.stack.above _)).ne e
  intro h;obtain ⟨v,_,e,_⟩ := (high b h).matched;exact ⟨_,(congrArg Prod.fst e).symm⟩

theorem limit_ok (a0 : Roof K j r p) (g : 0 < r) (m : Short K q) (l : q.2 < p.2) :
    Matched K (limit j r p q) ∧ (limit j r p q).2 < p.2 := by
  have k := Fall.marked a0 g m l
  unfold limit;split
  · exact occupy a0 g m.bump.1 (under_bump a0 g m.1 l)
  exact ⟨(high k ‹_›).matched,bound k le_rfl⟩

theorem to_peak (a0 : Roof K j r p) (g : 0 < r) (m : Short K q) (l : q.2 < p.2)
    (b : Real K t0) (u0 : t0.2 < (limit j r p q).2) :
    t0.1 < (peak (pack j r p q)).1 ∧ t0.2 < (peak (pack j r p q)).2 := by
  unfold limit at u0;split at u0
  · have h := immediate a0 g m l ‹_›
    obtain ⟨n,c⟩ := h.cofinal b u0
    exact ⟨(b.upper (h.all n).before.matched.1 c).trans (h.stack.above _),c.trans (h.stack.inside _)⟩
  exact ⟨b.upper (high (Fall.marked a0 g m l) ‹_›).matched u0,u0⟩

end R5Series.Figure.Gate.Arch
