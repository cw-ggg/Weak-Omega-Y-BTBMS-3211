import R5ZCantorLiftRules
/-! At a stable head the upper word is exactly one compressed head.
    Naturality on this suborder gives the same transfer equation as elsewhere. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads mapAt mapStep)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S : α → Prop} {T : β → Prop}
variable {b : Books α α} {w : List α} {x : α} {y : β} {n : ℕ}
variable {f : α → Option β} {g : β → Option α}

theorem Rules.finite (a : Rules A F N S) (d : Rules D G M T) (empty : A.site.Empty D.site)
    (u : F.real x) (v : G.real y) (e : f x = some y) : A.finite D f x = some y := by
  obtain ⟨p,r⟩ := a.single _ u
  obtain ⟨q,t⟩ := d.single _ v
  have i := a.src.height_le p
  rw [r] at i
  change 2 ≤ A.site.size x at i
  have l : Named.height (D.site.tree y) ≤ A.site.size x := by rw [t];exact i
  have m : mapAt f (A.site.c.changeSmall D.site.c) (A.site.size x) (A.site.tree x) =
      some (D.site.tree y) := by
    rw [r,t,fixed_map (s:=.node x (.tail A.site.empty) (.tail A.site.empty)) (m:=2) i (by exact le_rfl)]
    have c : A.site.c.changeSmall D.site.c A.site.empty = some D.site.empty := empty _
    change (f x).bind (fun z => ((A.site.c.changeSmall D.site.c A.site.empty).map Named.tail).bind
      fun s => ((A.site.c.changeSmall D.site.c A.site.empty).map Named.tail).bind
        fun u => some (Named.node z s u)) = _
    rw [e,c];rfl
  rw [LiftRun.finite,m,Option.map_some,d.src.recover _ q _ l]

def Square (A : LiftRun α) (D : LiftRun β) (P : α → Prop) (f : α → Option β) :=
  ∀ x, P x → ∀ y, f x = some y → ∀ b w, A.raise x = some (b,w) →
    ∃ c v, A.transfer D f b w = some (c,v) ∧ D.raise y = some (c,v)

theorem stable_square (a : Rules A F N S) (d : Rules D G M T)
    (z : Align A D F G N M S T (A.Level F 0) (D.Level G 0) f) :
    Square A D (A.Level F 0) f := by
  intro x p y e b w u
  obtain ⟨q,t⟩ := z.seg.result p e
  obtain ⟨h,j,l,r⟩ := a.point_info p
  obtain ⟨k,i,o,s⟩ := d.point_info q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u.symm.trans l))
  have m := z.nat.dense _ p _ e
  rw [j,i,Option.bind_some] at m
  refine ⟨_,_,transfer_iff.mpr ⟨?_,rfl,?_⟩,o⟩
  · rw [a.codec,d.codec];exact t
  simp only [List.mapM_cons,List.mapM_nil,a.finite d z.empty r.fin.1 s.fin.1 m];rfl
end R5Z.Cantor.Queries.LiftRun
