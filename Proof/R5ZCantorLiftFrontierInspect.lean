import R5ZCantorLiftFrontierProbe
/-! A failed extension has a diagnostic at a finite stage. Even in the refusal
case, every requested child has successfully returned at that stage. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit inner)
open R5ZTipStruct (resolveTrees)
open R5ZTipTails (Represents)
variable {X Z : Type} [LinearOrder X] [LinearOrder Z] {A : LiftRun X} {D : LiftRun Z}
  {F : Face X} {G : Face Z} {P : Machine X Z} {Q : Machine Z X}
  {V : Z → Prop} {x : X} {y : Z} {n : ℕ} {l : Trees X} {r : Trees Z}

structure Measured (A : LiftRun X) (D : LiftRun Z) (P : Machine X Z) (n : ℕ)
    (x : X) (y : Z) (l : Trees X) (r : Trees Z) : Prop where
  read : P.read x = some l
  move : ∃ log, resolveTrees P.src P.dst
    ⟨A.site.c.changeSmall D.site.c,R5ZTipDepth.run A D P n⟩ x (P.fuel x l) l = some (log,r)
  write : P.write r = some y
  stable : D.stable y = true

omit [LinearOrder X] [LinearOrder Z] in
theorem measured (e : ready A D P n x = true) :
    Measured A D P n x y l r ↔ Trace A D P x y l r := by
  have h := agree e
  have eq (a : P.read x = some l) :
      resolveTrees P.src P.dst ⟨A.site.c.changeSmall D.site.c,R5ZTipDepth.run A D P n⟩
        x (P.fuel x l) l = resolveTrees P.src P.dst (callback A D P) x (P.fuel x l) l := by
    rw [inner,a] at h
    exact (R5ZTipDepth.trace P.src P.dst _ _ _ _ _ l).same h
  constructor
  · rintro ⟨a,⟨log,m⟩,w,t⟩
    exact ⟨a,⟨log,(eq a).symm.trans m⟩,w,t⟩
  rintro ⟨a,⟨log,m⟩,w,t⟩
  exact ⟨a,⟨log,(eq a).trans m⟩,w,t⟩

def Proceeds (A : LiftRun X) (D : LiftRun Z) (F : Face X) (G : Face Z) (P : Machine X Z)
    (x : X) (out : Z → Trees Z → Prop) := ∃ y l r, Direct A D F G P x y l r ∧ out y r

def Fault (A : LiftRun X) (D : LiftRun Z) (F : Face X) (G : Face Z) (P : Machine X Z)
    (x : X) (out : Z → Trees Z → Prop) (n : ℕ) :=
  probe A D P n x = some none ∨ ∃ y l r, probe A D P n x = some (some y) ∧
    Measured A D P n x y l r ∧
      (¬ Represents F P.src x l ∨ ¬ Represents G P.dst y r ∨ ¬ out y r)

theorem inspect (s : A.stable x = true) (e : ready A D P n x = true) (out : Z → Trees Z → Prop) :
    Fault A D F G P x out n ↔ ¬ Proceeds A D F G P x out := by
  constructor
  · rintro (a|⟨z,t,u,k,f,h⟩) ⟨y,l,r,w,b⟩
    · have p := ((verdict s).mp a).2.symm.trans ((traces s).mpr ⟨l,r,w.trace⟩)
      cases p
    · obtain ⟨rfl,rfl,rfl⟩ := Trace.unique ((measured e).mp f) w.trace
      exact h.elim (fun i => i w.src) (fun j => j.elim (fun i => i w.dst) (fun i => i b))
  intro no
  cases t : limit A D P x with
  | none => exact .inl ((verdict s).mpr ⟨e,t⟩)
  | some y =>
    obtain ⟨l,r,f⟩ := (traces s).mp t
    refine .inr ⟨y,l,r,(verdict s).mpr ⟨e,t⟩,(measured e).mpr f,?_⟩
    by_cases a : Represents F P.src x l
    · by_cases b : Represents G P.dst y r
      · exact .inr (.inr (fun k => no ⟨y,l,r,⟨f,a,b⟩,k⟩))
      exact .inr (.inl b)
    exact .inl a
end R5Z.Cantor.Queries.LiftRun.Frontier
