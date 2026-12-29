import R5HighAuxConsult

/-! 旧部纯成员矩阵，加上有限行的递归原子。查询自动传回共同参数。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct HeadClock.OldDef Formula EdgeCode
variable {K n : ℕ} {B : Base}

abbrev Oracle (K n : ℕ) (B : Base) := Fin n → Time K B → Obj B → Prop

inductive Code (K n : ℕ) where
  | basic (p : Formula) (m : Matrix false p) (e : ℕ → ℕ)
  | read (a : Fin n) (u : Keys K ℕ) (x : ℕ)
  | neg (p : Code K n)
  | both (p q : Code K n)
  | ex (p : Code K n)

noncomputable def Code.eval (J : Oracle K n B) (σ : ℕ → Obj B) (p : Code K n) : Prop :=
  Code.rec (motive:=fun _ => (ℕ → Obj B) → Prop)
    (fun f _ e s => Sat (part B.V) f (s ∘ e))
    (fun a u x s => ∃ t, digits B t = s ∘ u ∧ J a t (s x))
    (fun _ f s => ¬f s) (fun _ _ f g s => f s ∧ g s)
    (fun _ f s => ∃ y, f (Hist.cons y s)) p σ

def pull {Z O : Type} (j : Obj B → Z) (ρ : Z → O)
    (J : Fin n → Lex (Keys K O) → Z → Z → Prop) (z : Obj B) : Oracle K n B :=
  fun a t x => J a (clock j ρ t) (j x) (j z)

theorem compile (p : Code K n) (e : ℕ → ℕ) (y d : ℕ) (b : ∀ i, e i < d) (w : y < d) :
    ∃ f : Form K n, ∀ {Z O : Type} {B : Base} {M : Z → Z → Prop} {ρ : Z → O}
        {J : Fin n → Lex (Keys K O) → Z → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}
        {j : Obj B → Z} {s : ℕ → Obj B} {z : Obj B}, Copy K B j M ρ →
        Script.Links j e σ s → σ y = j z →
        (f.eval M ρ J σ τ ↔ p.eval (pull j ρ J z) s) := by
  induction p generalizing e d with
  | basic p m a =>
    obtain ⟨f,h⟩ := Script.pure_script m (guard K) (e ∘ a) d (fun i => b _)
    refine ⟨embed f,?_⟩
    intro Z O B M ρ J σ τ j s z c l _
    exact embed_eval f |>.trans (h (s:=s ∘ a) c.inj c.mem c.scope (fun i => l (a i)))
  | read a u x =>
    obtain ⟨f,h⟩ := probe a (e ∘ u) (e x) y d (fun _ => b _) (b x) w
    refine ⟨f,?_⟩
    intro Z O B M ρ J σ τ j s z c l hy
    rw [h (z:=s ∘ u) c (fun i => l (u i)),l x,hy]
    rfl
  | neg _ ih =>
    obtain ⟨f,h⟩ := ih e d b w
    refine ⟨f.imp .bot,?_⟩
    intro Z O B M ρ J σ τ j s z c l hy
    exact not_congr (h c l hy)
  | both _ _ ih jh =>
    obtain ⟨f,h⟩ := ih e d b w
    obtain ⟨q,v⟩ := jh e d b w
    refine ⟨both f q,?_⟩
    intro Z O B M ρ J σ τ j s z c l hy
    exact both_eval.trans (and_congr (h c l hy) (v c l hy))
  | ex _ ih =>
    obtain ⟨f,h⟩ := ih (Hist.cons d e) (d+1) (by
      rintro (_|i)
      · exact Nat.lt_succ_self _
      exact (b i).trans (Nat.lt_succ_self _)) (by omega)
    refine ⟨.someSet d (both (embed (guard K d (d+1))) f),?_⟩
    intro Z O B M ρ J σ τ j s z c l hy
    have v (x : Obj B) : Script.Links j (Hist.cons d e) (update σ d (j x)) (Hist.cons x s) := by
      rintro (_|i)
      · exact update_self _ _ _
      exact (update_of_ne (b i).ne _ _).trans (l i)
    have r (x : Obj B) : update σ d (j x) y = j z := (update_of_ne w.ne _ _).trans hy
    simp only [some_eval,both_eval,embed_eval,c.scope d _ (Nat.lt_succ_self _),update_self]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,u⟩
      exact ⟨x,(h c (v x) (r x)).mp u⟩
    rintro ⟨x,u⟩
    exact ⟨_,⟨x,rfl⟩,(h c (v x) (r x)).mpr u⟩

#print axioms compile
end R5HighAux.Old
