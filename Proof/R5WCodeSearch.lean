import R5WCodeOrder

/-! A partial recursive implementation of the standard embedding. The
function takes the expression as input and never receives its membership proof. -/
set_option autoImplicit false
namespace R5WCode
open TBMS.Native R4Reverse
variable {n k : Nat} {C : Test} {x : Expr} {i : Nat}

def tryIndex (n : Nat) (C : Test) (x : Expr) : PFun Nat Bool :=
  fun i => Part.some (decide (read n C i = some x))

def seek (n : Nat) (C : Test) (x : Expr) := Nat.rfind (tryIndex n C x)

theorem partrec_seek (n : Nat) (h : Primrec₂ C) : Partrec (seek n C) := by
  have p : PrimrecPred (fun z : Expr × Nat => read n C z.2 = some z.1) :=
    Primrec.eq.comp ((pr_read _ h).comp Primrec.snd) (Primrec.option_some.comp Primrec.fst)
  exact Partrec.rfind (p.decide.to_comp.partrec)

theorem seek_eq : seek n C x = Part.some i ↔
    read n C i = some x ∧ ∀ j < i, read n C j ≠ some x := by
  rw [seek,Part.eq_some_iff,Nat.mem_rfind]
  simp only [tryIndex,Part.mem_some_iff,eq_comm (a := true),
    eq_comm (a := false),decide_eq_true_eq,decide_eq_false_iff_not,ne_eq]

theorem seek_dom : (seek n C x).Dom ↔ ∃ i, read n C i = some x := by
  rw [seek,Nat.rfind_dom]
  simp only [tryIndex,Part.mem_some_iff,eq_comm (a := true),decide_eq_true_eq]
  simp

theorem Programs.compute_put (P : Programs n C) (v : AllModels k P.dom P.rel) (ok : Total n C)
    (a : AtMost n) : seek n C a.val.val = Part.some (P.put v ok a).val := by
  rw [seek_eq]
  exact ⟨P.read_code v ok a,fun j lt e => (not_lt.mpr (P.code_le v ok a e)) lt⟩

open WeakE

theorem of_read (e : read n C i = some x) : ∃ a : AtMost n, a.val.val = x := by
  rcases source e with ⟨_,rfl⟩|p
  · exact ⟨⟨layer n,.inr rfl⟩,rfl⟩
  have l := path_lt p (generatedFn n)
  have t := _root_.trans l (_root_.trans (Fn_lt_F n) (_root_.trans F_lt_En0 (En_lt_E 0)))
  exact ⟨⟨⟨x,generated e,.inl t⟩,.inl l⟩,rfl⟩

theorem Programs.seek_closed (P : Programs n C) (v : AllModels k P.dom P.rel) (ok : Total n C) :
    (seek n C x).Dom ↔ ∃ a : AtMost n, a.val.val = x := by
  rw [seek_dom]
  constructor
  · rintro ⟨_,e⟩; exact of_read e
  · rintro ⟨a,rfl⟩; exact P.covered v ok a

end R5WCode
