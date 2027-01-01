import R5ZZoneYRunHead
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
variable {g : Zones} {j i : ℕ} {c : Cell}

def index (g : Zones) (j : ℕ) := (values (g.take j)).length

def offset (g : Zones) (j : ℕ) := (render (g.take j)).length

theorem keep_pos (e : g[j]? = some (.keep x)) (ys : Blocks) :
    (refill g ys)[j]? = some (.keep x) := by
  induction g generalizing j ys with
  | nil => simp at e
  | cons c g ih =>
    cases j with
    | zero => cases c <;> first | exact e | simp at e
    | succ => cases c <;> simp only [refill_keep,refill_hole,List.getElem?_cons_succ] <;> exact ih e _

theorem hole_pos (e : g[j]? = some (.hole m ds v)) (l : (values g).length = ys.length) :
    (values g)[index g j]? = some v ∧ ∃ y, ys[index g j]? = some y ∧
    (refill g ys)[j]? = some (.hole m ds y) := by
  induction g generalizing j ys with
  | nil => simp at e
  | cons c g ih =>
    cases c with
    | keep =>
      cases j with
      | zero => simp at e
      | succ => exact ih e l
    | hole a ks z =>
      rw [values_hole,List.length_cons] at l
      cases ys with
      | nil => contradiction
      | cons y ys =>
        cases j with
        | zero =>
          obtain ⟨rfl,rfl,rfl⟩ := Cell.hole.inj (Option.some.inj e)
          exact ⟨rfl,_,rfl,rfl⟩
        | succ => exact ih e (Nat.succ.inj l)

theorem render_append (g h : Zones) : render (g ++ h) = render g ++ render h := by
  exact List.flatMap_append

theorem width (e : g[j]? = some c) : offset g (j+1) = offset g j + (emit c).length := by
  rw [offset,List.take_add_one,e,Option.toList_some,render_append,List.length_append]
  simp [offset,render]

theorem cell_bytes (e : g[j]? = some c) :
    ((render g).drop (offset g j)).take (emit c).length = emit c := by
  obtain ⟨b,f⟩ := List.getElem?_eq_some_iff.mp e
  have k := List.take_append_drop j g
  rw [List.drop_eq_getElem_cons b,f] at k
  conv => lhs;arg 2;arg 2;rw [← k,render_append]
  unfold offset
  rw [List.drop_left];exact List.take_left

theorem Legal.width {pre : Word} (a : Legal p pre g) (e : g[j]? = some c) : emit c ≠ [] := by
  induction a generalizing j with
  | nil => simp at e
  | keep _ _ _ ih =>
    cases j with
    | zero => rw [← Option.some.inj e];exact List.cons_ne_nil _ _
    | succ => exact ih e
  | hole q _ _ _ ih =>
    cases j with
    | zero =>
      obtain ⟨t,k⟩ := q.data.2.1
      rw [← Option.some.inj e,k];exact List.cons_ne_nil _ _
    | succ => exact ih e

theorem actual_width (a : Legal p [1,2,4] g) (e : (front g)[j]? = some c) : emit c ≠ [] := by
  rcases j with _|_|_|j
  · rw [← Option.some.inj e];exact List.cons_ne_nil _ _
  · rw [← Option.some.inj e];exact List.cons_ne_nil _ _
  · rw [← Option.some.inj e];exact List.cons_ne_nil _ _
  exact a.width e

theorem increasing (a : Legal p [1,2,4] g) (l : i < j) (b : j ≤ (front g).length) :
    offset (front g) i < offset (front g) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := List.getElem?_eq_getElem (l:=front g) (i:=j) (by omega)
    rw [width e]
    have z := List.length_pos_iff.mpr (actual_width a e)
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|q
    · omega
    have := ih q (by omega);omega

theorem positions (a : R5ZYZone.Internal w) (f : Fits (atHead p w) ys)
    (e : (atHead p w)[j]? = some (.hole m ds v)) :
    let h := putHead p w ys
    let k := atHead p h
    ∃ y, ys[index (atHead p w) j]? = some y ∧ k[j]? = some (.hole m ds y) ∧
      offset k (j+1) = offset k j + (emit (.hole m ds y)).length ∧
      ((fullHead h).drop (offset k j)).take (emit (.hole m ds y)).length = emit (.hole m ds y) ∧
      ∀ r, j < r → r ≤ k.length → offset k j < offset k r := by
  obtain ⟨_,y,u,q⟩ := hole_pos e f.length
  have z := reextract a f
  dsimp only
  rw [z]
  refine ⟨y,u,q,width q,?_,?_⟩
  · have t : fullHead (putHead p w ys) = render (refill (atHead p w) ys) := by
      obtain ⟨g,h,_⟩ := actual a p
      rw [putHead,h];rfl
    rw [t];exact cell_bytes q
  obtain ⟨g,h,k,_⟩ := actual a p
  rw [h] at f ⊢
  have c := (k.transfer (ys:=ys) (u:=[1,2,4]) f (fun _ _ _ _ => rfl)).1
  exact fun _ b l => increasing c b l

end R5ZZoneYRun
