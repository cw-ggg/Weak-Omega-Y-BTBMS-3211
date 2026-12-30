import R5SeriesFigureArchBump

/-! 两个实际上端的全部同下标孩子均用长度递归直接给出，非紧邻时从第二个孩子起严格新增。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}

def ladder (s : Data) : ℕ → Data := Nat.rec (motive:=fun _ => Data) (four s) (fun _ => roof s)

def children (j r : ℕ) (p q : Data) (n : ℕ) :=
  let s := pack j r p q
  if Near j r p then iterate s q n else ladder s n

theorem ladder_eq (v : High K s) (w : Mark K j r p s) (n : ℕ) : next (peak s) n = ladder s n := by
  induction n with
  | zero => exact (v.children w 0).1
  | succ n ih => rw [(v.children w n).2.1,ih];rfl

theorem ladder_lt (v : High K s) (w : Mark K j r p s) (n : ℕ) : (ladder s n).2 < (peak s).2 := by
  rw [← ladder_eq v w]
  obtain ⟨_,_,_,_,_,_,rfl,k⟩ := v
  rw [k.eq,raw_next];exact (Nest.rank_lt _ _).mp (R5PointAnchor.smaller k.active.ne _)

theorem ladder_order (v : High K s) (w : Mark K j r p s) : StrictMono (fun n => (ladder s n).2) := by
  intro i j l
  change (ladder s i).2 < (ladder s j).2
  rw [← ladder_eq v w,← ladder_eq v w]
  obtain ⟨_,_,_,_,_,_,rfl,k⟩ := v
  rw [k.eq,raw_next,raw_next];exact (Nest.rank_lt _ _).mp (R5PointAnchor.increasing k.active l)

theorem children_eq (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) (n : ℕ) :
    next (limit j r p q) n = children j r p q n := by
  unfold limit;simp only [children];split
  · exact (immediate a0 g d0 l ‹_›).children _
  have k := marked a0 g d0 l;exact ladder_eq (high k ‹_›) k _

theorem Shape.ladder_at (a0 : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2)
    (h : ¬Near j r p) (n : ℕ) : Shape K δ (ladder (pack j r p q) n) := by
  induction n generalizing δ with
  | zero =>
    change Shape K δ (four (pack j r p q));rw [← Wave.row_one]
    exact .point (unit_seat a0 g d0.short l 0) d0 (unit_mem _ _) 1
  | succ n ih =>
    have m := marked a0 g d0.short l
    exact .single a0 g d0 l ih (by rw [boundAt,if_neg h];exact ladder_lt (Arch.high m h) m n)

theorem Shape.child (a0 : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2) (n : ℕ) :
    Shape K δ (children j r p q n) := by
  simp only [children];split
  · rename_i h;exact .iter a0 g d0 l d0 (by rw [boundAt,if_pos h];exact (to_bump d0.short d0.short).mpr le_rfl) _
  exact .ladder_at a0 g d0 l ‹_› _

theorem first_high (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) (h : ¬Near j r p) :
    (Cycle.crest (pack j r p q)).2 < (ladder (pack j r p q) 1).2 := by
  have m := marked a0 g d0 l
  have k : ¬Cycle.Tight j r (pack j r p q) := by
    rw [Cycle.tight_iff a0 g d0 l];exact fun v => h ⟨v.1,v.2.2⟩
  have f := (initial_zone a0 g d0 l).allows (short_unit _).bump (second a0 g d0 l k)
  rw [crest_eq a0 g d0 l k]
  have v := (high m h).place m m.short.2 (ladder_lt (high m h) m 0)
  apply (mono f.head v).mpr
  have x := (unit_le d0).trans_lt (start a0 g d0 l).1
  have y := (initial_zone a0 g d0 l).jump.step 0
  rw [row_zero,Wave.row_one] at y;exact (bump_le (short_unit _) m.short.1 x).trans_lt y

theorem added_child (a0 : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2)
    (h : ¬Near j r p) (n : ℕ) : Added (children j r p q (n+1)) := by
  have m := marked a0 g d0.short l
  have k := high m h
  have e := (Shape.child (δ:=false) a0 g d0 l (n+1)).pair
  simp only [children,if_neg h] at e ⊢
  exact ⟨e,refused m e.2.2 ((first_high a0 g d0.short l h).trans_le
    ((ladder_order k m).monotone (by omega : 1 ≤ n+1))) (ladder_lt k m _).le⟩

end R5Series.Figure.Gate.Arch
