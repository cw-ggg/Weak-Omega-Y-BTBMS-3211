import R5SeriesFigureGateOld

/-! 末单头的跨度可以无界，经过任意同下标展开都由双头程序接收。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank lanes stems doubles)
open All (first erase Bare Gap)
open R5PointAnchor (bare)
open Grid (dbl)
open Nest.Floor (single many)
variable {p q t : Data} {K k i j N r n : ℕ}

theorem excluded (a : Bare K i r p) (v : r+1 < i) : ¬ Old p := by
  rintro ⟨k,u,g,rfl⟩
  have t := a.width
  rw [width,Nest.Floor.single_cols,List.length_append,List.length_singleton] at t
  have d : width u = i := Nat.add_right_cancel t
  have b : (cols u).length = i := d
  have f := a.col
  rw [Nest.Floor.single_cols,List.getElem?_append_right b.le,b,d,Nat.sub_self,List.getElem?_cons_zero] at f
  have y := (TBMS.Native.Column.snoc.inj (Option.some.inj f)).2.1;omega

theorem rejected (h : End K i p) (a : Bare K i r p) (v : r+1 < i) :
    stems.toOrdinary p.1 = none ∧ stems.toWeak p.2 = none := by
  have m := mt h.common.mp (excluded a v)
  constructor
  · by_contra f
    obtain ⟨x,e⟩ := Option.ne_none_iff_exists'.mp f
    have u : p.2 = x := (h.rank.identify (stems.sound e)).mp rfl
    subst x;exact m ((Nest.Floor.full_graph _ _).mp e)
  by_contra f
  obtain ⟨s,e⟩ := Option.ne_none_iff_exists'.mp f
  have d := (stems.inverse _ _).mpr e
  have u : p.1 = s := (h.rank.identify (stems.sound d)).mpr rfl
  subst s;exact m ((Nest.Floor.full_graph _ _).mp d)

def sample (K j n : ℕ) := erase (many (Nest.basePoint K j) (n+1)) (3+j+n+1)

theorem example_end (K j n : ℕ) : End K (3+j+n+1) (sample K j n) ∧
    Bare K (3+j+n+1) (2+j) (sample K j n) := by
  obtain ⟨b,g⟩ := Nest.base_last K j
  obtain ⟨w,_,e⟩ := All.many_last g.good b.len n
  have z : Roof K (3+j+n+1) (2+j) (many (Nest.basePoint K j) (n+1)) := by
    refine ⟨(Nest.Floor.repeats g _).2,by omega,by omega,?_⟩
    rw [e,b.mark,show 3+j-1 = 2+j by omega]
  exact ⟨⟨_,_,z,by omega,rfl⟩,z.bare (by omega)⟩

theorem new_pairs (K j n m : ℕ) :
    let p := sample K j n
    let q := next p m
    Paired p ∧ width p = 3+j+n+2 ∧ stems.toOrdinary p.1 = none ∧ stems.toWeak p.2 = none ∧
    width q = 3+j+n+1+m*(n+2) ∧ doubles.toOrdinary q.1 = some q.2 ∧ doubles.toWeak q.2 = some q.1 ∧
      EqualRank q.1 q.2 := by
  obtain ⟨b,g⟩ := example_end K j n
  have t := rejected b g (by omega)
  obtain ⟨d,w⟩ := g.child m
  rw [show 3+j+n+1-(2+j) = n+2 by omega] at w
  exact ⟨(b.children m).1,g.width,t.1,t.2,w,All.pair d⟩

end R5Series.Figure.Gate
