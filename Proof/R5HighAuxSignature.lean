import R5HighAuxCompile

/-! 行号由语法限制。全部行只用两对对象位置和同一虚序数。 -/
set_option autoImplicit false
namespace R5HighAux
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
variable {K r : ℕ}

abbrev Program (K r : ℕ) := ∀ i : Fin r, Form K (i.val+1)

def index (i : Fin r) (j : Fin (i.val+1)) : Fin r := ⟨j.val,by omega⟩

def swap (K : ℕ) : Names :=
  {Form.args 0 1 with ord := (Script.swapSlots K).ord}

noncomputable def body (P : Program K r) (i : Fin r) : F K (r+1) 2 :=
  ((P i).run (index i)).rename (swap K)

abbrev Before (i : Fin r) (p : F K (r+1) 2) := Continuations.earlierSymbols i.succ p.shape

theorem earlierEqual (i : Fin r) : Before (K:=K) i equal := by
  simp [Before,equal,matchPair,edge,Ranking.edge,F.both,F.neg,F.bot,F.ex,F.shape,
    Continuations.earlierSymbols]

theorem earlierSet (i : Fin r) (x : ℕ) (p : F K (r+1) 2) (h : Before i p) :
    Before i (setAt x p) := by
  have a : Before (K:=K) i closed := by
    simp [Before,closed,edge,Ranking.edge,F.both,F.neg,F.bot,F.ex,F.shape,
      Continuations.earlierSymbols]
  exact ⟨⟨⟨⟨⟨⟨F.rename_earlier _ _ _ a,h,trivial⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩

theorem earlier (i : Fin r) (f : Form K (i.val+1)) : Before i (f.run (index i)) := by
  induction f with
  | bot => trivial
  | eq x y => exact F.rename_earlier _ _ _ (earlierEqual i)
  | mem x y =>
    apply F.rename_earlier
    have e : Before (K:=K) i (edge 1 2 1) := by
      simp [Before,edge,Ranking.edge,F.both,F.neg,F.bot,F.ex,F.shape,Continuations.earlierSymbols]
    exact ⟨⟨⟨⟨e,F.rename_earlier _ _ _ (earlierEqual i),trivial⟩,trivial⟩,trivial⟩,trivial⟩
  | atRank x o =>
    apply F.rename_earlier
    simp [rank,Ranking.pred,F.both,F.neg,F.bot,F.shape,Continuations.earlierSymbols]
  | old j u x y =>
    apply F.rename_earlier
    apply earlierSet
    apply earlierSet
    have a : (index i j).succ ≤ i.succ := Fin.succ_le_succ_iff.mpr (Nat.le_of_lt_succ j.isLt)
    exact ⟨⟨F.rename_earlier _ _ _ (earlierEqual i),
      ⟨⟨F.rename_earlier _ _ _ (earlierEqual i),a,trivial⟩,trivial⟩,trivial⟩,trivial⟩
  | imp _ _ a b => exact ⟨a,b⟩
  | someSet x p a => exact earlierSet _ _ _ a
  | someOrd x p a => exact ⟨⟨a,trivial⟩,trivial⟩

noncomputable def laws (P : Program K r) : Signature K (r+1) 2 where
  body := Fin.cases (Ranking.body K r 1) (body P)
  earlier i := by
    cases i using Fin.cases with
    | zero => exact Ranking.earlier K r 1
    | succ j => exact F.rename_earlier _ _ _ (earlier j (P j))
  clean i := by
    cases i using Fin.cases with
    | zero => exact Ranking.clean K r 1
    | succ j => exact F.rename_clean _ _
  closed i s x hx := by
    cases i using Fin.cases with
    | zero => exact Ranking.closed K r 1 s x hx
    | succ j =>
      obtain ⟨l,_,rfl⟩ := F.rename_free ((P j).run (index j)) (swap K) s x hx
      cases s <;> simp [swap,Form.args,Val.value,Script.swapSlots,Script.addr,keys]
        <;> split_ifs <;> omega

theorem first (P : Program K r) : (laws P).body 0 = Ranking.body K r 1 := rfl

#print axioms laws
#print axioms first
end R5HighAux
