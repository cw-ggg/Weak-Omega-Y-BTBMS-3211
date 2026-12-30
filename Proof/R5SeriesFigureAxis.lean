import R5SeriesFigureLoops

/-! 两类容器的共同原始格式。两种下端都把内部词的第二位以后仿射搬入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Nest
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Affine (num num_take)
open BTBMS (Forest Tree)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
variable {K j k m n : ℕ} {p q : Data} {δ τ : Bool}

inductive Axis (K : ℕ) : Bool → ℕ → Data → Prop
  | base (m : ℕ) : Axis K true (2+m) (Power.row K m)
  | site {j : ℕ} {p : Data} (a : Last j p) (r : tierY p.1 = K) : Axis K false j p

def place (τ : Bool) (j : ℕ) (p q : Data) : Data :=
  (mountY j p.1 q.1,.node (p.2.cols.take j ++ [(if τ then 0 else j-1,.empty)] ::
    (BTBMS.Scan.shift 0 j q.2).cols.tail))

theorem Axis.attach (a : Axis K τ j p) (w : τ = false ∨ δ = true)
    (t : Block K true q) (h : q.2 < p.2) : Block K δ (place τ j p q) := by
  cases a with
  | base m => obtain rfl := w.resolve_left (by decide);exact .raise t h
  | site a r => exact .attach a r t h

theorem Axis.wide (b : Axis K τ j p) : 2 ≤ j := by
  cases b with
  | base m => omega
  | site a _ => have := a.wide;omega

theorem Local.header (t : Local K q) : q.1.take 4 = Program.v K := by
  obtain ⟨v,z,rfl,l⟩ := t;exact l.front

theorem Local.length (t : Local K q) : 4 ≤ q.1.length := by
  have e := congrArg List.length t.header
  rw [List.length_take] at e
  change min 4 q.1.length = 4 at e;omega

theorem Local.root (t : Local K q) : num q.1 2 = 2 := by
  rw [← num_take _ (by decide : 2 < 4),t.header];rfl

theorem Local.identify (s : Local K p) (t : Local K q) : p.1 = q.1 ↔ p.2 = q.2 := by
  obtain ⟨v,z,rfl,l⟩ := s
  obtain ⟨u,x,rfl,o⟩ := t
  constructor
  · intro e
    obtain rfl : v = u := Subtype.ext (Subtype.ext e)
    suffices z = x by rw [this]
    letI := R5WEqualityWindow.orderF
    apply Ordinal.typein_injective R5WReselectReview.below
    rw [← R5TriProbe.position,← R5TriProbe.position,← l.eq,← o.eq]
  intro e
  obtain rfl : z = x := Subtype.ext (Subtype.ext e)
  rw [o.determined l.attached l.base l.eq]

theorem Axis.inner (b : Axis K τ j p) : Local K p := by
  cases b with
  | base m => exact (Power.row_matched _ _).localRank
  | site a r =>
    obtain ⟨k,w⟩ := a.path
    obtain rfl : k = K := w.good.tier.1.symm.trans r
    exact (of_reach w).localRank

theorem Axis.size (b : Axis K τ j p) : p.1.length = j+2+1 ∧ p.2.cols.length = j+1 := by
  cases b with
  | base m =>
    rw [Power.raw_row]
    have l := row_size (K+1) m
    rw [board,OmegaY.Normalization.Scale.code_n,OmegaY.Normalization.Scale.len] at l
    have t := Power.row_len K m
    rw [code,R4Validity.columns,List.length_map] at t
    exact ⟨l.trans (by omega),t⟩
  | site a _ => exact LastSize a

theorem Axis.high (b : Axis K τ j p) : 4 ≤ num p.1 (j+2) := by
  cases b with
  | site a _ => exact last_high a
  | base m =>
    have l : (Program.v K).length = 4 := rfl
    change 4 ≤ num (Program.w K m) (2+m+2)
    rw [num,Program.w,List.getElem?_append_right (by omega),List.getElem?_replicate,l,if_pos (by omega)]
    exact le_rfl

theorem Axis.len (b : Axis K τ j p) : (p.1.take (j+2)).length = j+2 := by
  rw [List.length_take,b.size.1];omega

theorem Axis.all (b : Axis K τ j p) : p.1.take (j+2) ++ [num p.1 (j+2)] = p.1 := by
  have w := b.size.1
  have h : j+2 < p.1.length := by omega
  rw [num,List.getElem?_eq_getElem h,Option.getD_some,← List.take_succ_eq_append_getElem h,← w,
    List.take_length]

end R5Series.Figure.Nest
