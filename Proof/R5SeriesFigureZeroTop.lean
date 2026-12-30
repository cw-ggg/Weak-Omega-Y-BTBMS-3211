import R5SeriesFigureZeroCut

/-! 整秩层包含所有双头、正父号任意单出口和零父号整秩幂式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank)
open R5Global (Atom)
open Affine (num)
open BTBMS (Forest)
variable {K k j i r : ℕ} {p q s : Data}

inductive Top (K : ℕ) : Data → Prop
  | good {p : Data} (g : Good K p) : Top K p
  | port {j r : ℕ} {p q : Data} (a : Roof K j r p) (g : 0 < r) (d : Form K q)
      (l : q.2 < p.2) : Top K (pack j r p q)
  | power {j : ℕ} {p q : Data} (a : Roof K j 0 p) (d : Form K q)
      (l : q.2 < p.2) : Top K (whole j p q)

theorem Top.old (t : Piece K false p) : Top K p := by
  cases t with
  | good g => exact .good g
  | port a g d l => exact .port a g (seed d) l

theorem Window_tier (a : Window K j r s p) (e : EqualRank s.1 s.2) : tierB s.2 = K := by
  have w := a.roof.wide
  have k := a.roof.good.tier.2
  rw [tierB,← List.getElem?_take_of_lt (by omega : 1 < j)] at k ⊢
  have h := a.before e
  unfold cols at h;rw [h];exact k

theorem Top.rank (t : Top K p) : EqualRank p.1 p.2 := by
  cases t with
  | good g => exact g.rank
  | port a g d l => exact (occupy a g d.short.1 l).1.rank
  | power a d l => exact (point a d.short.1 l).1

theorem matched_atom (a : Nest.Matched K p) : Atom p.1 := by
  obtain ⟨v,z,rfl,d⟩ := a
  apply (R5Global.atom_iff v).mpr
  rw [d.rank]
  exact ⟨(root_positive _).trans d.upper,d.fixed.fixed ▸ Ordinal.isPrincipal_add_omega0_opow _⟩

theorem Top.atom (t : Top K p) : Atom p.1 := by
  cases t with
  | good g => exact matched_atom (level g)
  | port a g d l => exact matched_atom (occupy a g d.short.1 l).1
  | power a d l => exact (point a d.short.1 l).2.1

theorem Top.tier (t : Top K p) : tierY p.1 = K ∧ tierB p.2 = K := by
  have r := t.rank
  cases t with
  | good g => exact g.tier
  | port a g d l =>
    have w := Occupied.window ⟨_,d.short.1,l,rfl⟩ a g
    exact ⟨w.tier,Window_tier w r⟩
  | power a d l =>
    have w := Image.window a ⟨_,d.short.1,l,rfl⟩
    exact ⟨w.tier,Window_tier w r⟩

theorem Top.band (t : Top K p) : Band K p := by
  have r := t.rank
  cases t with
  | good g => exact (Piece.good g).band
  | port a g d l =>
    obtain ⟨m,u⟩ := occupy a g d.short.1 l
    exact ⟨r,m.header.symm.trans_le (pre_le _ _),(lt r (eight K)).mpr (u.trans (All.double a.good).below)⟩
  | power a d l =>
    obtain ⟨u,h⟩ := (point a d.short.1 l).2.2
    have b := (Piece.good (a.good.pre a.wide)).band
    exact ⟨r,b.low.trans ((lt b.rank r).mpr u).le,(lt r (eight K)).mpr (h.trans (All.double a.good).below)⟩

def check (K j : ℕ) (p : Data) := decide (R5Translator.doubles.toOrdinary p.1 = some p.2 ∧
  tierY p.1 = K ∧ 3 ≤ j ∧ width p = j+1 ∧ top p j = 0 ∧ All.first p.2 j = 0)

theorem check_iff (K j : ℕ) (p : Data) : check K j p = true ↔ Roof K j 0 p := by
  rw [check,decide_eq_true_eq,show R5Translator.doubles.toOrdinary = All.toOrdinary from rfl,All.graph]
  constructor
  · rintro ⟨⟨k,g⟩,e,l,w,h,d⟩
    change Good k p at g
    obtain rfl : k = K := g.tier.1.symm.trans e
    have q := (All.column g (i:=j) (by omega) (by omega)).2.2.2.2
    rw [Digit.parent_eq,h,d] at q;exact ⟨g,l,w,q⟩
  intro a;exact ⟨⟨_,a.good⟩,a.good.tier.1,a.wide,a.len,top_dbl a.mark,a.public.1⟩

end R5Series.Figure.Gate.Zero
