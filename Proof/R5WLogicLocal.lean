import R5WLogicTruth
import R5WLogicOld

/-! Actual local absence of new subsets at the first successor of the
head. The defining formula can have nonstandard depth and arity. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef PacketTower HullClosure Levels.History Truth R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Packet
variable {U : Type} {V : ℕ → U → U → Prop} {i : ℕ}
  {N : Num V} {ex : Bool} {a b c d e f t s v n x p j : U}

theorem defined_trace (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (big : RowTest V M.carrier d t)
    (legal : Levels.Legal V (tests V) M.carrier d f p)
    (defn : Levels.Defines V (tests V) M.carrier d t f p x)
    (b : Old V) : ∃ y : Old V, (∀ u, Mem V u b.val → Mem V u x → Mem V u y.val) ∧
      Below V y.val x := by
  let H := M.toHeadData
  have tr : Head.Trans V H.carrier := by rw [← D.head]; exact D.trans _ (top D)
  have mp := valuation H tr ((H.old _).mp H.shared) (head_room D) big.1 legal.1
  let param : Old V := ⟨p,(H.old _).mpr mp⟩
  obtain ⟨z,m⟩ := Image.double H.model param b
  obtain ⟨δ,e,s,mz,r,k,_⟩ := reflection M names D big z
  have l := low D δ
  have smallP := k.tr _ mz _ (show Mem V p z.val from (m param).mpr (.inl rfl))
  have smallB := k.tr _ mz _ (show Mem V b.val z.val from (m b).mpr (.inr rfl))
  obtain ⟨w,mw,q⟩ := PacketTower.succ H H.height_ord (i := label δ) δ.property.2
  obtain ⟨y,my,h⟩ := k.restrict_def r (D.defn ((top D).trans D.run.1 mw) q r) legal defn smallP
  have oldY : V 9 y y := by
    apply (H.old _).mpr
    rw [← D.head]
    rcases mw with n|rfl
    · exact D.nested _ _ n (top D) _ my
    exact my
  exact ⟨⟨_,oldY⟩,fun u m n => (h u).mpr ⟨k.tr _ smallB _ m,n⟩,fun u m => ((h u).mp m).2⟩

theorem defined_subset (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (big : RowTest V M.carrier d t)
    (legal : Levels.Legal V (tests V) M.carrier d f p)
    (defn : Levels.Defines V (tests V) M.carrier d t f p x)
    (b : Old V) (sub : Below V x b.val) : V 9 x x := by
  obtain ⟨y,u,v⟩ := defined_trace M names D big legal defn b
  have e := Check.ext M.toHeadData x y.val fun z => ⟨fun m => u _ (sub z m) m,v z⟩
  rw [e]
  exact y.property

theorem first_trace (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    (b : Old V) : ∃ y : Old V, (∀ u, Mem V u b.val → Mem V u x → Mem V u y.val) ∧
      Below V y.val x := by
  obtain ⟨d,t,_,row⟩ := D.truth (top D)
  have next := D.defn mj sj row
  rw [D.head] at row next
  obtain ⟨f,p,l,h⟩ := next.1 x mx
  exact defined_trace M names D row l h b

/-- All subsets of every old set occurring at the first successor are old. -/
theorem first_subsets (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    (b : Old V) (sub : Below V x b.val) : V 9 x x := by
  obtain ⟨d,t,_,row⟩ := D.truth (top D)
  have next := D.defn mj sj row
  rw [D.head] at row next
  obtain ⟨f,p,l,h⟩ := next.1 x mx
  exact defined_subset M names D row l h b sub

theorem first_reals (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j)) (h : RealObj V x) : V 9 x x :=
  first_subsets M names D mj sj mx (NatPlus.wObj M.toHeadData)
    (fun u m => (M.numbers _).mp (h u m))

/-- The decoded numerical path is a single old graph. -/
theorem first_path (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j)) (h : RealObj V x)
    (T : Declared.Order)
    (desc : Descent.Path (Tests V) (Descent.restrict (Tests V) T.dom T.rel) (Reduct.read V x))
    (lin : IsStrictTotalOrder {x // Descent.inside (Tests V) T.dom x}
      (fun x y => Tests V T.rel x.val y.val)) :
    letI := numOrder M.toHeadData
    ∃ f : Num V → Num V, Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f) ∧
      (∀ r : Num V → Old V, Admissible M.toHeadData r → Admissible M.toHeadData (r ∘ f)) ∧
      (∀ n y, Descent.At (Tests V) (Reduct.read V x) n y ↔ f n = y) ∧
      (∀ n, Descent.inside (Tests V) T.dom (f n)) ∧
      ∀ n m, n < m → Tests V T.rel (f m) (f n) :=
  path_old names T ⟨x,first_reals M names D mj sj mx h⟩ h desc lin

#print axioms defined_subset
#print axioms first_subsets
#print axioms first_reals
#print axioms first_path
end R5WLogic
