import OneYTruth.ACA.Enumeration
import OneYTruth.PairPTO.PrimitiveIndex

/-! The seven constructors for primitive recursion are tracked in the program syntax. -/
set_option autoImplicit false
namespace R5KProgram
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open Nat.Partrec (Code)
open scoped Classical

/-- A derivation relating each operation in a numeric expression to its program. -/
inductive Built : (Nat → Nat) → Code → Prop where
  | zero : Built (fun _ => 0) .zero
  | succ : Built Nat.succ .succ
  | left : Built (fun n => n.unpair.1) .left
  | right : Built (fun n => n.unpair.2) .right
  | pair {f g a b} : Built f a → Built g b → Built (fun n => Nat.pair (f n) (g n)) (.pair a b)
  | comp {f g a b} : Built f a → Built g b → Built (fun n => f (g n)) (.comp a b)
  | prec {f g a b} : Built f a → Built g b → Built
      (Nat.unpaired fun z n => n.rec (f z) fun y t => g (Nat.pair z (Nat.pair y t))) (.prec a b)

theorem build {f : Nat → Nat} (h : Nat.Primrec f) : ∃ c, Built f c := by
  induction h with
  | zero => exact ⟨_,.zero⟩
  | succ => exact ⟨_,.succ⟩
  | left => exact ⟨_,.left⟩
  | right => exact ⟨_,.right⟩
  | pair _ _ x y => exact x.elim fun _ a => y.elim fun _ b => ⟨_,.pair a b⟩
  | comp _ _ x y => exact x.elim fun _ a => y.elim fun _ b => ⟨_,.comp a b⟩
  | prec _ _ x y => exact x.elim fun _ a => y.elim fun _ b => ⟨_,.prec a b⟩

theorem Built.bounded {f : Nat → Nat} {c : Code} (h : Built f c) : NoSearch c := by
  induction h with
  | zero | succ | left | right => trivial
  | pair _ _ i j | comp _ _ i j | prec _ _ i j => exact ⟨i,j⟩

/-- Evaluation equations follow by the same reductions as upstream `compile_primrec`. -/
theorem Built.eval {f : Nat → Nat} {c : Code} (h : Built f c) : ∀ n, c.eval n = Part.some (f n) := by
  induction h with
  | zero | succ | left | right => exact fun _ => rfl
  | @pair f g a b _ _ ea eb =>
    intro x
    simp only [Code.eval,ea,eb,Seq.seq]
    change (Part.map Nat.pair (Part.some (f x))).bind
      (fun y => Part.map y (Part.some (g x))) = _
    rw [Part.map_some,Part.bind_some,Part.map_some]
  | @comp f g a b _ _ ea eb =>
    intro x
    simp only [Code.eval,eb]
    change (Part.some (g x)).bind (fun y => a.eval y) = _
    rw [Part.bind_some,ea]
  | @prec f g a b _ _ ea eb =>
    intro x
    obtain ⟨z,n,rfl⟩ : ∃ z n, Nat.pair z n = x := ⟨_,_,Nat.pair_unpair x⟩
    rw [Nat.unpaired,Nat.unpair_pair]
    induction n with
    | zero => rw [Code.eval_prec_zero]; exact ea _
    | succ n ih => rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,eb]

structure BitTest (R : Nat → Nat → Prop) where
  program : Code
  built : Built (fun n : Nat => if R n.unpair.1 n.unpair.2 then 1 else 0) program

theorem BitTest.bounded {R : Nat → Nat → Prop} (T : BitTest R) : NoSearch T.program := T.built.bounded

theorem BitTest.computes {R : Nat → Nat → Prop} (T : BitTest R) (i j : Nat) :
    T.program.eval (Nat.pair i j) = Part.some (if R i j then 1 else 0) := by
  simpa using T.built.eval (Nat.pair i j)

theorem bitTest {R : Nat → Nat → Prop} (h : PrimrecRel R) : Nonempty (BitTest R) := by
  have hp : PrimrecPred (fun n : Nat => R n.unpair.1 n.unpair.2) :=
    h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  obtain ⟨p,hp⟩ := build (Primrec.nat_iff.mp (Primrec.ite hp (Primrec.const 1) (Primrec.const 0)))
  exact ⟨⟨p,hp⟩⟩

theorem BitTest.std {R : Nat → Nat → Prop} (T : BitTest R) (i j : Nat) :
    standard (indexOf T.program) i j ↔ R i j := by
  rw [standard_index]
  change (∃ k, 1 ∈ Code.evaln k T.program (Nat.pair i j)) ↔ _
  rw [← Code.evaln_complete, T.computes, Part.mem_some_iff]
  by_cases h : R i j <;> simp [h]

end R5KProgram
