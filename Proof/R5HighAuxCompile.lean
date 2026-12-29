import R5HighAuxQuery

/-! 从 AuxCompile.correct 推广到有限行。查询行号只由外部语法选取。 -/
set_option autoImplicit false
namespace R5HighAux
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open SetTree (Obj Point elem)
variable {K r : ℕ} {N R O : Type} {B : Frame K (r+1) 2 N R O}
  {A : SetTree.Arithmetic B.test B.sets} {v : Val N R O}

variable {n : ℕ}

inductive Form (K n : ℕ) where
  | bot
  | eq (x y : ℕ)
  | mem (x y : ℕ)
  | atRank (x o : ℕ)
  | old (j : Fin n) (u : Keys K ℕ) (x y : ℕ)
  | imp (p q : Form K n)
  | someSet (x : ℕ) (p : Form K n)
  | someOrd (x : ℕ) (p : Form K n)

namespace Form

noncomputable def eval {Z : Type} (mem : Z → Z → Prop) (ρ : Z → O)
    (J : Fin n → Lex (Keys K O) → Z → Z → Prop) (σ : ℕ → Z) (τ : ℕ → O) (p : Form K n) : Prop :=
  Form.rec (motive:=fun _ => (ℕ → Z) → (ℕ → O) → Prop)
    (fun _ _ => False)
    (fun x y s _ => s x = s y)
    (fun x y s _ => mem (s x) (s y))
    (fun x o s t => ρ (s x) = t o)
    (fun j u x y s t => J j (toLex (t ∘ u)) (s x) (s y))
    (fun _ _ f g s t => f s t → g s t)
    (fun x _ f s t => ∃ z, f (update s x z) t)
    (fun x _ f s t => ∃ o, f s (update t x o)) p σ τ

def args (x y : ℕ) : Names :=
  let f := fun i => if i = 0 then x else y
  ⟨f,f,id⟩

def key (u : Keys K ℕ) (i : ℕ) :=
  if h : i < K+1 then u ⟨i,h⟩ + 1 else 0

noncomputable def run (g : Fin n → Fin r) : Form K n → F K (r+1) 2 :=
  Form.rec (motive:=fun _ => F K (r+1) 2) F.bot
    (fun x y => equal.rename (args x y))
    (fun x y => belong.rename (args x y))
    (fun x o => rank.rename ⟨fun _ => x,fun _ => x,fun i => if i = 0 then o+1 else 0⟩)
    (fun j u x y => (query (g j)).rename {args x y with ord := key u})
    (fun _ _ a b => a.imp b) (fun x _ f => setAt x f) (fun x _ f => F.ex .ord (x+1) f)

end Form

def corr (B : Frame K (r+1) 2 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (v : Val N R O) (σ : ℕ → Obj A) :=
  ∀ j, ∃ q : Point A, represents B v j q ∧ elem q = σ j

theorem corr.more {σ : ℕ → Obj A} (l : corr B v σ) (x : ℕ) (q : Point A) (r : R)
    (g : Ranking.names B q.graph.rel r) :
    corr B (bind v x q.root r) (update σ x (elem q)) := by
  intro j
  by_cases e : j = x
  · subst j
    exact ⟨q,by simp [represents,bind,g]⟩
  obtain ⟨z,b,f⟩ := l j
  exact ⟨z,by simpa [represents,bind,e] using And.intro b f⟩

def tail (v : Val N R O) := fun i => v.ord (i+1)

theorem corr.atoms {σ : ℕ → Obj A} (l : corr B v σ) (g : Fin n → Fin r) (x y : ℕ) :
    (B.holds v (Form.run g (.eq x y)) ↔ σ x = σ y) ∧
    (B.holds v (Form.run g (.mem x y)) ↔ SetTree.mem (σ x) (σ y)) := by
  obtain ⟨q,u,e⟩ := l x
  obtain ⟨z,w,f⟩ := l y
  have a : represents B (v.subst (Form.args x y)) 0 q := by
    simpa [represents,Val.subst,Form.args] using u
  have b : represents B (v.subst (Form.args x y)) 1 z := by
    simpa [represents,Val.subst,Form.args] using w
  simp only [Form.run,F.rename_spec,← e,← f]
  exact ⟨equal_iff a b,belong_iff a b⟩

theorem corr.lookup {σ : ℕ → Obj A} (l : corr B v σ) (g : Fin n → Fin r) (j : Fin n)
    (u : Keys K ℕ) (x y : ℕ) :
    B.holds v (Form.run g (.old j u x y)) ↔
    row B (g j) (v.ord 0) (toLex (tail v ∘ u)) (σ x) (σ y) := by
  obtain ⟨q,p,e⟩ := l x
  obtain ⟨z,r',f⟩ := l y
  let w := v.subst {Form.args x y with ord := Form.key u}
  have a : represents B w 0 q := p
  have a' : represents B w 1 z := r'
  have b : w.ord ∘ keys K = tail v ∘ u := by
    funext i
    simp only [w,Val.subst,comp_apply,keys,Form.key,dif_pos i.isLt,tail]
  have c : w.ord (K+1) = v.ord 0 := by simp [w,Val.subst,Form.key]
  rw [Form.run,F.rename_spec,query_iff _ a a',b,c,e,f]

variable [LinearOrder O] {S : Signature K (r+1) 2} (h : Good B S)
  (first : S.body 0 = Ranking.body K r 1)
include h first
theorem correct (i : Fin r) (t : Keys K O) (g : Fin n → Fin r) (f : Form K n)
    {σ : ℕ → Obj A} (l : corr B v σ) :
    (B.mask i.succ t).holds v (f.run g) ↔
      f.eval SetTree.mem (Ranking.rank h first (v.ord 0))
        (fun j => row (B.mask i.succ t) (g j) (v.ord 0)) σ (tail v) := by
  have b : corr (B.mask i.succ t) v σ := l
  induction f generalizing σ v with
  | bot => rfl
  | eq x y => exact (b.atoms g _ _).1
  | mem x y => exact (b.atoms g _ _).2
  | atRank x o =>
    obtain ⟨q,a,e⟩ := l x
    erw [Form.run,F.rename_spec]
    change _ ↔ Ranking.rank h first (v.ord 0) (σ x) = tail v o
    erw [← e]
    exact rank_iff h first i t (q:=q) a
  | old j u x y => exact b.lookup g j u x y
  | imp _ _ i j => exact imp_congr (i l b) (j l b)
  | someSet x f ih =>
    erw [Form.run,setAt_iff (B:=B.mask i.succ t) A,Form.eval]
    constructor
    · rintro ⟨q,r,a,s⟩
      exact ⟨elem q,(ih (l.more x q r a) (b.more x q r a)).mp s⟩
    rintro ⟨z,u⟩
    obtain ⟨q,rfl⟩ := SetTree.points z
    obtain ⟨r,a⟩ := Ranking.exists_name (B:=B) q.graph.rel
    exact ⟨q,r,a,(ih (l.more x q r a) (b.more x q r a)).mpr u⟩
  | someOrd x f ih =>
    erw [Form.run,F.ex_ord,Form.eval]
    apply exists_congr
    intro o
    let w := {v with ord := update v.ord (x+1) o}
    have g : tail w = update (tail v) x o := by
      funext i
      by_cases e : i = x <;> simp [w,tail,e]
    have a : w.ord 0 = v.ord 0 := by simp [w]
    exact (ih (v:=w) (σ:=σ) l b).trans (by erw [a,g]; exact Iff.rfl)

#print axioms correct
end R5HighAux
