import R5ZCantorSiteMove
/-! Joint sorting and charging compare the outputs of independent recursive calls. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.Site
open Named (heads values Admissible books Books Respect Undo Equivalent Before)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Site α} {B : Site β} {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {ds : List α}
variable {f : α → Option β} {g : BlockMap α β} {n : ℕ}

structure Sent (A : Site α) (N : Names α) (B : Site β) (M : Names β)
    (g : BlockMap α β) (f : α → Option β) (n : ℕ) (ds : List α) (rs : List (Named β β)) : Prop where
  direct : (ds.map A.tree).mapM (A.direct B g f n) = some rs
  good : Admissible M n rs
  paired : (books A.c n (ds.map A.tree)).translate (A.q.applyBlock g f) f = some (books B.c n rs)
  common : Equivalent A.c N B.c M (books A.c n (ds.map A.tree)) (books B.c n rs) (ds.map A.tree) rs

variable (a : A.Source N S H) (b : B.Source M T J) (p : A.Support S)
variable (z : BlockLaw A.q N H B.q M J g)
include a b p z

theorem send (u : ∀ d ∈ ds, S d) (l : ∀ d ∈ ds, A.size d ≤ n)
    (h : On N M f (ds.flatMap A.q.support)) : ∃ rs, Sent A N B M g f n ds rs := by
  have v := a.data p u l
  have s := a.group u l
  have c := Named.covers a.ready s.toInput
  obtain ⟨w,k⟩ := v.total z h
  have j := (v.respect z h b.ready).replacement b.ready c.valid c.high_order k
  obtain ⟨rs,_,i,d,_,e,_⟩ := Named.switch_to a.ready b.ready a.raw b.raw s j
  exact ⟨rs,e.direct a.ready.toCorrect b.ready.toCorrect k s.depth,i,by rw [d];exact k,
    by rw [d];exact e⟩

variable {d e : α} {t u : Named β β}

theorem compare (x : S d) (y : S e) (k : d < e)
    (h : On N M f (A.q.support d ++ A.q.support e))
    (l : A.direct B g f (A.size d) (A.tree d) = some t)
    (r : A.direct B g f (A.size e) (A.tree e) = some u) : Before t u := by
  let n := max (A.size d) (A.size e)
  have v : ∀ s ∈ [d,e], S s := by simp [x,y]
  have w : ∀ s ∈ [d,e], A.size s ≤ n := by simp [n]
  obtain ⟨rs,o⟩ := send a b p z v w (f:=f) (by simpa using h)
  have i := o.direct
  have l' : A.direct B g f n (A.tree d) = some t :=
    (steady ((a.height_le x).trans (le_max_left _ _)) (a.height_le x)).trans l
  have r' : A.direct B g f n (A.tree e) = some u :=
    (steady ((a.height_le y).trans (le_max_right _ _)) (a.height_le y)).trans r
  simp only [List.map_cons,List.map_nil,List.mapM_cons,l',r',List.mapM_nil] at i
  have j : [t,u] = rs := Option.some.inj i
  subst rs
  have f' := o.common.order a.ready.toCorrect b.ready.toCorrect a.raw b.raw (a.group v w)
  exact (f'.2 0 1 (by simp) (by simp) (by simp) (by simp)).1.mp ((a.order _ _ x y).mp k)

theorem one_sent (x : S d) (h : On N M f (A.q.support d)) :
    ∃ t, A.direct B g f (A.size d) (A.tree d) = some t ∧
      Sent A N B M g f (A.size d) [d] [t] := by
  obtain ⟨rs,o⟩ := send a b p z (ds:=[d]) (n:=A.size d) (f:=f)
    (by simp [x]) (by simp) (by simpa using h)
  have i := o.direct
  cases k : A.direct B g f (A.size d) (A.tree d) with
  | none => simp [k] at i
  | some t =>
    simp [k] at i
    subst rs
    exact ⟨_,rfl,o⟩
end R5Z.Cantor.Queries.Site
