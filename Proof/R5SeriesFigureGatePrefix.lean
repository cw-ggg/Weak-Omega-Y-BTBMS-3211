import R5SeriesFigureGateIndex

/-! 任意区间输入可直接读到最长同步可译前缀，两侧截点相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank lanes)
open Affine (num num_take)
open All (first erase Bare Gap)
open R5PointAnchor (bare)
open Grid (dbl)
open BTBMS (Forest)
variable {p q t : Data} {K i j N r n : ℕ} {s : List ℕ} {x : Forest}

namespace Window

theorem through (a : Window K i r p q) (e : EqualRank p.1 p.2) (l : 3 ≤ j) (h : j ≤ offset i r) :
    Paired (cut p j) := by
  rcases le_or_gt j i with v|v
  · rw [← cut_cut p v];exact pair (.inl ⟨_,(a.prefix_good e).pre l⟩)
  have g : 0 < r := by unfold offset at h;split at h <;> omega
  rw [offset,if_pos g] at h
  obtain rfl : j = i+1 := by omega
  exact ((a.paired e).2 g).1

theorem beyondY (a : Window K i r p q) (w : j+2 ≤ p.1.length) (h : offset i r < j) :
    lanes.toOrdinary (p.1.take (j+2)) = none := by
  have v := a.roof.wide
  have u : i < j := by unfold offset at h;split at h <;> omega
  have t : ¬ Gap (p.1.take (j+2)) (i+2) :=
    fun d => a.not_gap (All.gap_transfer (by rw [List.take_take,min_eq_left (by omega)]) d)
  by_contra f
  rcases (exact_Y _).mp (Option.ne_none_iff_exists'.mp f) with ⟨_,d⟩|⟨_,m,d⟩
  · exact t (d.gap _ (by omega) (by rw [List.length_take];omega))
  have z := d.len
  rw [List.length_take] at z
  rcases lt_or_ge i m with g|g
  · exact t (d.shape _ v g)
  obtain rfl : m = i := by omega
  obtain rfl : r = 0 := by unfold offset at h;split at h <;> omega
  have l := d.bound
  rw [num_take _ (by omega)] at l
  exact a.zero.not_ge l

theorem beyondB (a : Window K i r p q) (e : EqualRank p.1 p.2) (w : j ≤ width p) (h : offset i r < j) :
    lanes.toWeak (cut p j).2 = none := by
  have v := a.roof.wide
  have u : i < j := by unfold offset at h;split at h <;> omega
  have t : ¬ ∃ m n, (cols (cut p j))[i]? = some (dbl m n) := by
    rw [cols_cut,List.getElem?_take_of_lt u];exact a.bad e
  have k : width (cut p j) = j := by rw [width_cut,min_eq_left w]
  by_contra f
  rcases (exact_B _).mp (Option.ne_none_iff_exists'.mp f) with ⟨_,d⟩|⟨_,m,d⟩
  · exact t (d.shape i v (u.trans_eq k.symm))
  have z := d.len
  rw [← Nest.Floor.wide,k] at z
  rcases lt_or_ge i m with g|g
  · exact t (d.shape _ v g)
  have eq : m = i := by omega
  subst m
  obtain rfl : r = 0 := by unfold offset at h;split at h <;> omega
  obtain ⟨b,l,f⟩ := d.last
  change (cols (cut p j))[i]? = _ at f
  rw [cols_cut,List.getElem?_take_of_lt u] at f
  rcases a.column e with d|⟨_,d⟩ <;> rw [d] at f <;> cases f
  omega

end Window

structure Maximal (p : Data) (m : ℕ) : Prop where
  indices : indexY p.1 = indexB p.2
  left : stopY p.1 = m
  right : stopB p.2 = m
  wide : 3 ≤ m
  weak : m+2 ≤ p.1.length
  ordinary : m ≤ width p
  paired : ∀ j, 3 ≤ j → j ≤ m → Paired (cut p j)
  no_Y : ∀ j, m < j → j+2 ≤ p.1.length → lanes.toOrdinary (p.1.take (j+2)) = none
  no_B : ∀ j, m < j → j ≤ width p → lanes.toWeak (cut p j).2 = none

theorem maximal (a : Band K p) : Maximal p (stopY p.1) := by
  rcases divide a with g|⟨i,r,q,h⟩
  · obtain ⟨v,w⟩ := all_indices g
    obtain ⟨d,z⟩ := all_stops g
    rw [d]
    refine ⟨v.trans w.symm,d,z,g.wide,g.len.ge,le_rfl,fun j l _ => pair (.inl ⟨_,g.pre l⟩),?_,?_⟩
    · intro j u e;have := g.len;omega
    intro j u e;omega
  obtain ⟨v,w⟩ := h.indices a.rank
  obtain ⟨d,z⟩ := h.stops a.rank
  rw [d]
  have b := h.roof.wide
  have l := h.long
  have k := h.width_gt a.rank
  refine ⟨v.trans w.symm,d,z,?_,?_,?_,fun _ u e => h.through a.rank u e,
    fun _ u e => h.beyondY e u,fun _ u e => h.beyondB a.rank e u⟩ <;> unfold offset <;> split <;> omega

def readY (s : List ℕ) : Option Data :=
  let y := s.take (stopY s+2)
  (lanes.toOrdinary y).map (y,·)

def readB (x : Forest) : Option Data :=
  let z := Project.cutB x (stopB x)
  (lanes.toWeak z).map (·,z)

theorem read (a : Band K p) :
    let m := stopY p.1
    let q := cut p m
    m = stopB p.2 ∧ readY p.1 = some q ∧ readB p.2 = some q ∧ EqualRank q.1 q.2 := by
  have t := maximal a
  obtain ⟨u,v,r⟩ := t.paired _ t.wide le_rfl
  refine ⟨t.right.symm,?_,?_,r⟩
  · change (lanes.toOrdinary (cut p (stopY p.1)).1).map _ = _
    rw [u];rfl
  simp only [readB,t.right]
  change (lanes.toWeak (cut p (stopY p.1)).2).map _ = _
  rw [v];rfl

end R5Series.Figure.Gate
