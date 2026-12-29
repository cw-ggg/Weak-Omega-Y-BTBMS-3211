import R5HighAuxPack
import OneYTruth.Gap.ScriptTime

/-! 固定的构造层检验与旧部量词。这里用 ScriptGuard 的跨模型公式，
将其单一历史符号解释为空，不增加递归行。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open Thin Reduct HeadClock.OldDef
variable {K n k : ℕ} {Z O : Type} {M : Z → Z → Prop} {ρ : Z → O}
  {J : Fin n → Lex (Keys K O) → Z → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}

noncomputable def embed : Script.Form K → Form K n :=
  Script.Form.rec (motive:=fun _ => Form K n) .bot .eq .mem .atRank (fun _ _ => .bot)
    (fun _ _ p q => .imp p q) (fun i _ p => .someSet i p) (fun i _ p => .someOrd i p)

theorem embed_eval (p : Script.Form K) :
    (embed p).eval M ρ J σ τ ↔ p.eval M ρ (fun _ _ => False) σ τ := by
  induction p generalizing σ τ with
  | imp _ _ l r => exact imp_congr l r
  | someSet _ _ h | someOrd _ _ h => exact exists_congr fun _ => h
  | _ => rfl

theorem some_eval (x : ℕ) (p : Form K n) :
    (Form.someSet x p).eval M ρ J σ τ ↔ ∃ z, p.eval M ρ J (update σ x z) τ := Iff.rfl

def both (f g : Form K n) := (f.imp (g.imp .bot)).imp .bot

theorem both_eval {p q : Form K n} :
    (both p q).eval M ρ J σ τ ↔ p.eval M ρ J σ τ ∧ q.eval M ρ J σ τ := by
  simp only [both,Form.eval]
  tauto

noncomputable def guard (K : ℕ) := (Script.groundGuard K).choose

structure Copy (K : ℕ) (B : Base) (j : Obj B → Z) (M : Z → Z → Prop) (ρ : Z → O) : Prop where
  inj : Injective j
  mem : ∀ x y, M (j x) (j y) ↔ Mem (part B.V) x y
  scope : Script.Restricts (guard K) M ρ (fun _ _ => False) j

variable {B : Base} {j : Obj B → Z}

theorem actual {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    {A : SetTree.Arithmetic W D} {j : Obj B → SetTree.Obj A} {ρ : SetTree.Obj A → O}
    (a : Injective j) (m : ∀ x y, SetTree.mem (j x) (j y) ↔ Mem (part B.V) x y)
    (l : ∀ x, SetTree.Build.L x ↔ ∃ y, j y = x) : Copy K B j SetTree.mem ρ :=
  ⟨a,m,fun i d b σ τ => ((Script.groundGuard K).choose_spec (ρ:=ρ)
    (J:=fun _ _ => False) i d b σ τ).trans (l _)⟩

noncomputable def vec (d : ℕ) (p : Form K n) : ℕ → Form K n
  | 0 => p
  | a+1 => .someSet (d+a) (both (embed (guard K (d+a) (d+a+1))) (vec d p a))

def write (d : ℕ) (σ : ℕ → Z) (v : Fin k → Z) (i : ℕ) :=
  if h : d ≤ i ∧ i < d+k then v ⟨i-d,by omega⟩ else σ i

theorem keep {d i : ℕ} (l : i < d) (v : Fin k → Z) : write d σ v i = σ i := dif_neg (by omega)

theorem get (d : ℕ) (v : Fin k → Z) (i : Fin k) : write d σ v (d+i.val) = v i := by
  simp [write,i.isLt]

theorem vec_eval (c : Copy K B j M ρ) (d : ℕ) (p : Form K n) (k : ℕ) :
    (vec d p k).eval M ρ J σ τ ↔
      ∃ v : Fin k → Obj B, p.eval M ρ J (write d σ (j ∘ v)) τ := by
  induction k generalizing σ with
  | zero =>
    have e (v : Fin 0 → Obj B) : write d σ (j ∘ v) = σ := by funext i; simp [write]
    simp only [vec,e,exists_const_iff,Nonempty.intro (Fin.elim0 : Fin 0 → Obj B),true_and]
  | succ k ih =>
    have e (v : Fin (k+1) → Obj B) :
        write d (update σ (d+k) (j (v (Fin.last k)))) (j ∘ Fin.init v) = write d σ (j ∘ v) := by
      funext i
      by_cases a : i = d+k
      · subst i
        simp [write,Fin.last]
      simp only [write,update_of_ne a]
      split_ifs <;> first | rfl | omega
    rw [vec,some_eval]
    simp only [both_eval,embed_eval,c.scope _ _ (Nat.lt_succ_self _),update_self,ih]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,u,h⟩
      refine ⟨Fin.snoc u x,?_⟩
      rw [← e,Fin.snoc_last,Fin.init_snoc]
      exact h
    rintro ⟨v,h⟩
    exact ⟨_,⟨v (Fin.last k),rfl⟩,Fin.init v,by rw [e]; exact h⟩

#print axioms actual
#print axioms vec_eval
end R5HighAux.Old
