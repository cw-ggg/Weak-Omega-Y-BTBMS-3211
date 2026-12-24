import R5WLogicLocal
import OneYTruth.Gap.TestExtension

/-! The statement about old subsets is in the original language. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef PacketTower Levels.History Truth TestExtension
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Packet
variable {U : Type} {V : ℕ → U → U → Prop} {i : ℕ}
  {N : Num V} {ex : Bool} {d f t x p j : U}

theorem bare_defined (M : Model ex i V) (big : RowTest V M.carrier d t)
    (legal : Levels.Legal V (tests V) M.carrier d f p)
    (defn : Levels.Defines V (tests V) M.carrier d t f p x)
    (b : Old V) (sub : Below V x b.val) : V 9 x x := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨K⟩ := model_iff.mp (preserved M)
  have e : M.carrier = K.carrier := (K.nameA _).mp ((M.nameA _).mpr rfl)
  obtain ⟨z,m,_⟩ := PacketTower.zero K.toHeadData
  let Z : Num (extend M.toHeadData) := ⟨z,(K.numbers _).mpr m⟩
  obtain ⟨D,_⟩ := PacketTower.all K Z
  rw [e] at big legal defn
  exact defined_subset (V:=extend M.toHeadData) (f:=f) (p:=p) (d:=d) (t:=t) K
    (extension_named _ _) D big legal defn b sub

theorem bare_subsets (M : Model ex i V) (D : Data M.toHeadData (i+1) N)
    (mj : Levels.Through V D.c j) (sj : Levels.Before V M.height j)
    (mx : Mem V x (D.L j)) (b : Old V) (sub : Below V x b.val) : V 9 x x := by
  obtain ⟨d,t,_,row⟩ := D.truth (top D)
  have next := D.defn mj sj row
  rw [D.head] at row next
  obtain ⟨f,p,l,h⟩ := next.1 x mx
  exact bare_defined M row l h b sub

theorem bare_reals (M : Model ex i V) (D : Data M.toHeadData (i+1) N)
    (mj : Levels.Through V D.c j) (sj : Levels.Before V M.height j)
    (mx : Mem V x (D.L j)) (h : RealObj V x) : V 9 x x :=
  bare_subsets M D mj sj mx (NatPlus.wObj M.toHeadData) (fun u m => (M.numbers _).mp (h u m))

theorem bare_trace (M : Model ex i V) (D : Data M.toHeadData (i+1) N)
    (mj : Levels.Through V D.c j) (sj : Levels.Before V M.height j)
    (mx : Mem V x (D.L j)) (b : Old V) :
    ∃ y : Old V, (∀ u, Mem V u b.val → Mem V u x → Mem V u y.val) ∧ Below V y.val x := by
  obtain ⟨d,t,_,row⟩ := D.truth (top D)
  have next := D.defn mj sj row
  rw [D.head] at row next
  obtain ⟨f,p,l,h⟩ := next.1 x mx
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨K⟩ := model_iff.mp (preserved M)
  have e : M.carrier = K.carrier := (K.nameA _).mp ((M.nameA _).mpr rfl)
  obtain ⟨z,m,_⟩ := PacketTower.zero K.toHeadData
  let Z : Num (extend M.toHeadData) := ⟨z,(K.numbers _).mpr m⟩
  obtain ⟨P,_⟩ := PacketTower.all K Z
  rw [e] at row l h
  exact defined_trace (V:=extend M.toHeadData) (f:=f) (p:=p) (d:=d) (t:=t) K
    (extension_named _ _) P row l h b

/-- Every actual packet goes past the first successor. -/
theorem successor_level (M : Model ex i V) (D : Data M.toHeadData (i+1) N) :
    ∃ j, Levels.Through V D.c j ∧ Levels.Before V M.height j := by
  obtain ⟨w,p⟩ := word_exists M.toHeadData (i+1)
  obtain ⟨_,_,m,_⟩ := D.rank N.val (.inr rfl) p
  obtain ⟨x,y⟩ := D.stage _ m
  exact PacketTower.succ M.toHeadData D.run.1 (D.run.1.1 _ y _ x)

/-- Uniform over the original Thin models, without arithmetic names,
exhaustion, or a supplied packet. -/
theorem first_layer (M : Model ex i V) :
    ∃ (N : Num V) (D : Data M.toHeadData (i+1) N) (j : U),
      Levels.Through V D.c j ∧ Levels.Before V M.height j ∧
      (∀ x, Mem V x (D.L j) → ∀ b : Old V, Below V x b.val → V 9 x x) ∧
      ∀ x, Mem V x (D.L j) → RealObj V x → V 9 x x := by
  obtain ⟨z,m,_⟩ := PacketTower.zero M.toHeadData
  let Z : Num V := ⟨z,(M.numbers _).mpr m⟩
  obtain ⟨D,_⟩ := PacketTower.all M Z
  obtain ⟨j,l,h⟩ := successor_level M D
  exact ⟨Z,D,j,l,h,fun _ => bare_subsets M D l h,fun _ => bare_reals M D l h⟩

#print axioms bare_defined
#print axioms bare_subsets
#print axioms bare_reals
#print axioms bare_trace
#print axioms successor_level
#print axioms first_layer
end R5WLogic
