import R5SeriesFigureGateOrd

/-! 同步定位第一个没有双头的列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num)
open All (first erase Bare prior)
open R5PointAnchor (bare)
open Grid (dbl)
open TBMS.Native
open R4Validity (col cell enc Col)
variable {p q t : Data} {K i j N r n : ℕ}

namespace Window

theorem width_gt (a : Window K i r p q) (e : EqualRank p.1 p.2) : i < width p := by
  by_contra! h
  have b : cut p i = p := Prod.ext
    (((a.prefix_good e).rank.identify e).mpr (All.full p h)) (All.full p h)
  have d := congrArg (fun z : Data => z.1.length) b
  change (p.1.take (i+2)).length = _ at d
  rw [List.length_take] at d;have := a.long;omega

theorem before (a : Window K i r p q) (e : EqualRank p.1 p.2) : (cols p).take i = (cols q).take i := by
  rw [← cols_cut,← cols_cut,a.cut_eq e]

theorem column (a : Window K i r p q) (e : EqualRank p.1 p.2) :
    (cols p)[i]? = some (bare (r+1)) ∨ r = 0 ∧ (cols p)[i]? = some .nil := by
  have w : i < p.2.cols.length := by rw [← Nest.Floor.wide];exact a.width_gt e
  let c := p.2.cols[i]
  have v : (cols p)[i]? = some (col c) := by
    rw [cols,R4Validity.columns,List.getElem?_map,List.getElem?_eq_getElem w];rfl
  have u := (All.prior_iff _ _).mpr (a.ord e).2
  have b := last (a.before e) v a.roof.mark a.roof.len u
  rcases under_dbl c b with f|f
  · exact .inl (by rw [v,f])
  rcases Nat.eq_zero_or_pos r with rfl|h
  · exact .inr ⟨rfl,by rw [v,under_first c f]⟩
  have n := (a.ord e).1
  rw [flat,if_pos h] at n
  exfalso
  apply n.not_gt
  apply (All.prior_iff _ _).mp
  exact All.before (by rw [← cols_cut,← cols_cut,a.cut_eq e,← a.roof.flat_cut,flat,if_pos h]) v
    (a.roof.bare h).col f

theorem single (a : Window K i r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    (cols p)[i]? = some (bare (r+1)) := (a.column e).resolve_right (fun b => h.ne' b.1)

theorem floor_eq (a : Window K i r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    cut p (i+1) = erase q i := by
  refine Prod.ext (a.positive h).1 ?_
  apply All.cols_inj (p:=cut p (i+1)) (q:=erase q i)
  rw [cols_cut,All.erase_cols,List.take_add_one,a.single e h,a.before e,a.roof.public.1];rfl

theorem detected (a : Window K i r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    Bare K i r (cut p (i+1)) := by rw [a.floor_eq e h];exact a.roof.bare h

theorem bad (a : Window K i r p q) (e : EqualRank p.1 p.2) :
    ¬ ∃ m n, (cols p)[i]? = some (dbl m n) := by
  rintro ⟨m,n,v⟩
  rcases a.column e with f|⟨_,f⟩ <;> rw [f] at v <;> cases v

theorem earlier (a : Window K i r p q) (e : EqualRank p.1 p.2) (l : 3 ≤ j) (v : j < i) :
    All.Gap p.1 (j+2) ∧ ∃ u m, (cols p)[j]? = some (dbl u m) := by
  have t := a.prefix_good e
  have w : j < width (cut p i) := by rw [width_cut];have := a.width_gt e;omega
  have h := All.gap t (by omega : 2 ≤ j) w
  have b := (All.double t).shape j l w
  rw [← show cols (cut p i) = (R4Validity.enc (cut p i).2).columns from rfl,cols_cut,
    List.getElem?_take_of_lt v] at b
  exact ⟨All.gap_transfer (by change (p.1.take (i+2)).take _ = _;rw [List.take_take,min_eq_left (by omega)]) h,b⟩

theorem unique (a : Window K i r p q) (e : EqualRank p.1 p.2) (b : Window K j n p t) :
    i = j ∧ r = n ∧ q = t := by
  have f : i = j := by
    rcases lt_trichotomy i j with l|l|l
    · exact (a.not_gap (b.earlier e a.roof.wide l).1).elim
    · exact l
    exact (b.not_gap (a.earlier e b.roof.wide l).1).elim
  subst j
  have m : r = n := by
    rcases a.column e with u|⟨rfl,u⟩ <;> rcases b.column e with v|⟨rfl,v⟩ <;>
      rw [u] at v <;> cases v
    rfl
  subst n
  refine ⟨rfl,rfl,a.roof.good.of_cols b.roof.good ?_⟩
  have u := All.same ((a.before e).symm.trans (b.before e)) (a.roof.mark.trans b.roof.mark.symm)
  rwa [List.take_of_length_le a.roof.len.le,List.take_of_length_le b.roof.len.le] at u

end Window

theorem decomposition (a : Band K p) : Good K p ∨
    ∃! z : ℕ × ℕ × Data, Window K z.1 z.2.1 p z.2.2 := by
  rcases divide a with h|⟨i,r,q,h⟩
  · exact .inl h
  refine .inr ⟨(i,r,q),h,?_⟩
  rintro ⟨j,n,t⟩ d
  obtain ⟨rfl,rfl,rfl⟩ := h.unique a.rank d
  rfl

end R5Series.Figure.Gate
