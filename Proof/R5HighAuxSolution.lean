import R5HighAuxTimed
import OneYTruth.Gap.AuxCopy

/-! 旧序数的任意固定正维字典积，并行编译与整表方程。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open Thin Reduct HeadClock.OldDef
variable {K r : ℕ} {B : Base} {N R O : Type}
  {C : Frame K (r+1) 2 N R O} {A : SetTree.Arithmetic C.test C.sets}

abbrev Tables (K r : ℕ) := ∀ i : Fin r, Code K (i.val+1)

noncomputable def program (P : Tables K r) : Program K r := fun i => (timed (P i)).choose

noncomputable def signature (P : Tables K r) := laws (program P)

theorem firstRow (P : Tables K r) : (signature P).body 0 = Ranking.body K r 1 := rfl

def earlier (T : Fin r → Time K B → Obj B → Prop) (i : Fin r) (t : Time K B) :
    Oracle K (i.val+1) B := fun a u x =>
  (index i a = i → u < t) ∧ T (index i a) u x

def Solves (P : Tables K r) (z : Obj B) (T : Fin r → Time K B → Obj B → Prop) :=
  ∀ i t x, T i t x ↔ (P i).eval (earlier T i t) (inputs (digits B t) x z)

variable [LinearOrder O] {P : Tables K r} (h : Good C (signature P))
  (G : Aux.Copy B.H C A) (d : O)

noncomputable def key (t : Time K B) : Lex (Keys K O) :=
  clock G.j (Ranking.rank h (firstRow P) d) t

theorem grows : StrictMono (Ranking.rank h (firstRow P) d ∘ G.j ∘ ordObj B) :=
  fun _ _ l => Ranking.descend h (firstRow P) d ((G.faithful _ _).mpr l)

theorem valid (t : Time K B) : Monotone (ofLex (key h G d t)) :=
  (grows h G d).monotone.comp ((HeadClock.accum B.H).legal _)

theorem strict : StrictMono (key h G d) := by
  intro u t l
  obtain ⟨i,a,b⟩ := (HeadClock.accum B.H).inc (v:=ofLex u) (w:=ofLex t) l
  exact ⟨i,fun j e => congrArg (Ranking.rank h (firstRow P) d ∘ G.j ∘ ordObj B)
    (a j e),grows h G d b⟩

def result (z : Obj B) (i : Fin r) (t : Time K B) (x : Obj B) :=
  row C i d (key h G d t) (G.j x) (G.j z)

theorem solution (rangeL : ∀ x, SetTree.Build.L x ↔ ∃ y, G.j y = x) (z : Obj B) :
    Solves P z (result h G d z) := by
  let ρ := Ranking.rank (A:=A) h (firstRow P) d
  have copy : Copy K B G.j SetTree.mem ρ := actual G.injective G.faithful rangeL
  intro i t x
  let J := history C (A:=A) i d (key h G d t)
  have l := (timed (P i)).choose_spec (J:=J) copy (key h G d t) x z
  have e : pull G.j ρ J z = earlier (result h G d z) i t := by
    funext a u w
    exact propext (and_congr (imp_congr Iff.rfl (strict h G d).lt_iff_lt) Iff.rfl)
  rw [← e]
  refine (equation (P:=program P) h i d (key h G d t) (G.j x) (G.j z)).trans
    ((and_iff_right (valid h G d t)).trans (l.trans ?_))
  constructor
  · rintro ⟨s,a,b⟩
    have u : s = t := (strict h G d).injective a
    exact u ▸ b
  exact fun b => ⟨t,rfl,b⟩

#print axioms firstRow
#print axioms valid
#print axioms strict
#print axioms solution
end R5HighAux.Old
