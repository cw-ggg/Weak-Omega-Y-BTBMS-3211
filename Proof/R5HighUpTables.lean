import R5HighUpTerminal
import R5HighAuxSolution

/-! 旧部表与实际降列共用参数。数据行从零编号，签名中的行号另加一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5HighUp
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open Thin Reduct RankTransfer HeadClock.OldDef SetTree.Build.Relative
open R5HighAux.Old (Tables Code signature program Solves result solution)
noncomputable section
variable {K n : ℕ}

/-- 第一表、纯空、R₁、h=0,...,n+1 的价格表、R₂。每行可查询的行号由类型限制。 -/
structure Bodies (K n : ℕ) where
  start : Code K 1
  empty : Code K 2
  middle : Code K 3
  positive : ∀ h : Fin (n+2), Code K (h.val+3+1)
  finish : Code K (n+6)

def priceIndex (h : Fin (n+2)) : Fin (n+6) := ⟨h.val+3,by omega⟩

theorem price_lt_last (h : Fin (n+2)) : (priceIndex h).succ < Fin.last (n+6) := by
  simp only [Fin.lt_def,Fin.val_succ,priceIndex,Fin.val_last]
  omega

theorem price_order : StrictMono (priceIndex (n:=n)) := by
  intro a b e
  exact Nat.add_lt_add_right e 3

def Bodies.tables (b : Bodies K n) : Tables K (n+6) := fun i =>
  if h₀ : i.val = 0 then h₀.symm ▸ b.start
  else if h₁ : i.val = 1 then h₁.symm ▸ b.empty
  else if h₂ : i.val = 2 then h₂.symm ▸ b.middle
  else if h : i.val < n+5 then
    let a : Fin (n+2) := ⟨i.val-3,by omega⟩
    cast (congrArg (Code K) (show a.val+3+1 = i.val+1 by dsimp [a]; omega)) (b.positive a)
  else cast (congrArg (Code K) (show n+6 = i.val+1 by omega)) b.finish

theorem Bodies.atPrice (b : Bodies K n) (h : Fin (n+2)) :
    b.tables (priceIndex h) = b.positive h := by
  simp [tables,priceIndex,h.isLt]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  have e : (⟨h.val+3-3,by omega⟩ : Fin (n+2)) = h := Fin.ext (by simp)
  have a (i j : Fin (n+2)) (f : i = j) : HEq (b.positive i) (b.positive j) := by cases f; rfl
  exact a _ _ e

theorem Bodies.atEnd (b : Bodies K n) : b.tables (Fin.last (n+5)) = b.finish := by
  simp [tables]

variable {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
    {C : Frame K (n+7) 2 N R O} {P : Tables K (n+6)}

def baseOf (g : Good C (signature P)) (D : SetTree.Arithmetic C.test C.sets) : Base :=
  ⟨_,_,(oldClass g D).head g⟩

def oldGraph (B : Base) (k n : ℕ) (z : Obj B) : Prop :=
  (∀ x, Mem (part B.V) x z → Mem (part B.V) x (NatPlus.wObj B.H)) ∧
  Descent.Path (Eliminate.relation B.H) (falls k n (Eliminate.relation B.H))
    (fun i => Mem (part B.V) (OldInduction.old B.H i) z)

/-- 固定公式在模型选择之前给定，真实旧降列图原样作为各行参数。 -/
theorem execution (P : Tables K (n+6))
    (fail : ¬ R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60))) :
    ∃ (N R O : Type) (_ : Nonempty N) (_ : Nonempty R) (_ : Nonempty O) (_ : LinearOrder O)
      (C : Frame K (n+7) 2 N R O) (g : Good C (signature P))
      (D : SetTree.Arithmetic C.test C.sets), Tall D ∧
      ∃ z : Obj (baseOf g D), oldGraph (baseOf g D) (K+1) n z ∧
        ∀ d : O, Solves (B:=baseOf g D) P z (result g ((oldClass g D).inside g) d z) := by
  obtain ⟨N,R,O,u,v,w,l,C,g,D,h,a,⟨z,sub,reads⟩,path⟩ := obstruction (program P) fail
  letI := u
  letI := v
  letI := w
  letI := l
  refine ⟨N,R,O,u,v,w,l,C,g,D,h,z,⟨sub,?_⟩,fun d => ?_⟩
  · rw [← funext (fun i => propext (reads i))] at path
    exact path
  · exact solution (P:=P) (B:=baseOf g D) g ((oldClass g D).inside g) d (oldRange g h) z

end
end R5HighUp
