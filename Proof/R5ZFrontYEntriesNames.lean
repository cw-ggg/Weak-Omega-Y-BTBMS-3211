import R5ZFrontYEntriesLog
import R5ZStableEntryYDomain

/-! Inversion of literal weak tails. No bound on the number of zones and
    no global injectivity assumption on the dictionary keys. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontYEntries
open R5Z.Cantor R5Z.Cantor.Codec R5Z.Cantor.Named R5ZZoneYRun
open R5ZTipCompress
open R5ZTipStruct (Grade)
open R5ZHeadWF (yFace)
open Weak (Word)
variable {K : Type} {hs : List K} {x y f b : Word} {m n : ℕ}

/-- A tail cannot have consumed a new index. -/
theorem old_tail (p : Point x) (l : Y.score x < Small.limit)
    (e : demoteOne words (book words m hs) x = some (.tail y)) :
    y = x ∧ Bounded words m x := by
  obtain ⟨a,rfl⟩ := p
  rw [Y.read] at l
  obtain ⟨u,g,v,_,_,r⟩ := words_ok.layer l m
  obtain ⟨z,t,q⟩ := Option.map_eq_some_iff.mp g
  rw [demoteOne,Option.bind_eq_bind,t,Option.bind_some,old_len,q] at e
  change unassignStep words _ (z.budget+1) _ u = _ at e
  cases u with
  | tree =>
    simp only [unassignStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at e
    obtain ⟨_,_,_,_,_,_,e⟩ := e;cases e
  | low u =>
    have d : Bounded words m (Y.raw a) := by
      intro h i
      obtain ⟨j,w,k,_⟩ := (words_ok.layer_member v le_rfl (r _ le_rfl) h).mp i
      exact ⟨j,v.old _ (w.resolve_right (by simp [R5Z.Charge.trace])),k.symm⟩
    have c := R5ZRaiseImageY.tail_demote (n:=m) (v:=Y.raw a) ⟨a,rfl⟩ (by
      intro h i;obtain ⟨j,k,rfl⟩ := d h i;exact List.mem_map.mpr ⟨j,List.mem_range.mpr k,rfl⟩)
    change demoteOne words (book words m ([] : List Word)) _ = _ at c
    rw [demoteOne,Option.bind_eq_bind,t,Option.bind_some,old_len,q] at c
    rw [show unassign words (book words m ([] : List Word)) (z.budget+1) = unassignStep words (book words m []) (z.budget+1) (unassign words (book words m ([] : List Word)) z.budget) by rfl] at c
    obtain ⟨j,h,eq⟩ := Option.map_eq_some_iff.mp e
    obtain rfl := Named.tail.inj eq
    rw [unassignStep,show (book words m ([] : List Word)).old = (book words m hs).old by rfl,h,
      Option.map_some] at c
    exact ⟨Named.tail.inj (Option.some.inj c),d⟩

theorem literal {find : K → Option YTip} {t : Named K Word}
    (e : rebuildAt find n t = some (.mk [] x)) : t = .tail x := by
  cases n with
  | zero => contradiction
  | succ n =>
    change rebuildStep _ (rebuildAt _ n) t = _ at e
    cases t with
    | tail => cases e;rfl
    | node =>
      simp only [rebuildStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at e
      obtain ⟨_,_,_,_,⟨_,_⟩,_,e⟩ := e;cases e

def bare (x : Word) : Pack := .mk [] x

variable [LinearOrder K] {key : YTip → K} {ns : List YTip} {vs : List Word} {k : Grade}

abbrev dst (key : YTip → K) (n : ℕ) := codec words YSide.frame key n

theorem recover (a : yFace.Fin f)
    (e : (dst key n).expandTip m k f ns = some (b,vs.map bare)) :
    YSide.frame.install b vs = some f ∧ names f = vs ∧ ∀ x ∈ vs, Bounded words m x := by
  simp only [dst,codec,expandTip,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at e
  obtain ⟨ts,u,_,t,rfl,rfl⟩ := e
  obtain ⟨l,g⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp u)
  obtain ⟨r,h⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp t)
  change (names f).length = ts.length at l
  rw [List.length_map] at r
  have v (i : ℕ) (p : i < (names f).length) (q : i < vs.length) :
      vs[i] = (names f)[i] ∧ Bounded words m (names f)[i] := by
    have j := g i p (by omega)
    have y := h i (by omega) (by rw [List.length_map];exact q)
    simp only [List.get_eq_getElem,List.getElem_map] at y j
    rw [literal y] at j
    exact old_tail (native_names a.1.1 _ (List.getElem_mem p)) (R5ZStableEntryY.small a _ (List.getElem_mem p)) j
  have eq : names f = vs := List.ext_getElem (l.trans r) (fun i p q => (v i p q).1.symm)
  refine ⟨?_,eq,?_⟩
  · rw [←eq,YSide.install_body a.1.1 _ rfl]
    change some (dropBase (install (refill (atHead false f) (values (atHead false f))))) = _
    rw [refill_same,show install (atHead false f) = fullHead f from install_ordinary a.1.1];rfl
  intro x i
  rw [←eq] at i
  obtain ⟨j,p,rfl⟩ := List.mem_iff_getElem.mp i
  exact (v _ p (by omega)).2
end R5ZFrontYEntries
