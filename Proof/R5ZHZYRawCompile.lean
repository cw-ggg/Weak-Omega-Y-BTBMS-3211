import R5ZHZYRawParam
/-! 先用 Inside.matrix 将局部公式相对化，再按纯矩阵归纳。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second EdgeCode Bare.Endpoint
open R5HighFuse (Tables Vec)
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n r : ℕ}
  {s : X → Vec V n} {T : X → Tables V 1 r} {a b : X → Old V}

abbrev Value (H : HeadData V) (s : X → Vec V n) (T : X → Tables V 1 r) (a : X → Old V) :=
  Free H (push s) (T ∘ Prod.fst) (fun t => a t.1 = t.2)

theorem constant (z : Old V) : Value H s T (fun _ => z) := by
  refine ⟨z,?_⟩
  intro Y m π w l v
  obtain ⟨i,e⟩ := l 0
  obtain ⟨f,h⟩ := v
  have t : Var w (fun y => (π y).2) := ⟨i,e⟩
  exact (Rep.plug (T:=T ∘ Prod.fst ∘ π) (v:=fun y => Fin.cons (π y).2 (w y)) f (by
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact t
    | succ j => simp only [Fin.cons_succ]; exact ⟨j,fun _ => rfl⟩)).congr fun y => h (y,(π y).2)

theorem atom {B : Old V → Old V → Prop} (x : Value H s T a) (y : Value H s T b)
    (p : Rep (push (push s)) (T ∘ Prod.fst ∘ Prod.fst) (fun t => B t.1.2 t.2)) :
    Free H s T (fun t => B (a t) (b t)) := by
  have q : Free H s T (fun t => ∃ i, a t = i ∧ ∃ j, b t = j ∧ B i j) :=
    Free.ex (x.and (Free.ex ((y.sub ((((Copy.refl s).up id).up id).old (.here _))).and (.ofRep p))))
  exact q.congr fun _ => by simp

theorem updateValue (σ : X → ℕ → Old V) (d : ∀ i, Value H s T (fun x => σ x i)) (i j : ℕ) :
    Value H (push s) (T ∘ Prod.fst) (fun x => update (σ x.1) i x.2 j) := by
  by_cases h : j = i
  · simp only [h,update_self];exact .ofRep (varRead (.here _))
  simp only [update_of_ne h]
  exact (d j).sub ((((Copy.refl s).up id).up id).old (.here _))

theorem matrix {p : Formula} (m : Matrix false p) (σ : X → ℕ → Old V)
    (d : ∀ i, Value H s T (fun x => σ x i)) : Free H s T (fun x => Sat (part V) p (σ x)) := by
  induction m generalizing X n with
  | eq i j => exact atom (B:=Eq) (d i) (d j) (Rep.eq (Var.here s).up (.here _))
  | mem i j => exact atom (B:=Mem (part V)) (d i) (d j) (Rep.mem (Var.here s).up (.here _))
  | neg _ ih => exact (ih σ d).neg
  | both _ _ ih jh => exact (ih σ d).and (jh σ d)
  | exists' i _ _ ih => exact Free.ex (ih _ (updateValue σ d i))
  | bd i j ne _ ih =>
    simp only [Sat,Thin.bounded,Formula.Real,bel,update_self,update_of_ne ne.symm]
    refine Free.ex (Free.and ?_ (ih _ (updateValue σ d i)))
    have q := updateValue σ d i j
    simp only [update_of_ne ne.symm] at q
    exact atom (B:=Mem (part V)) (a:=Prod.snd) (.ofRep (varRead (.here _))) q
      (Rep.mem (Var.here _).up (.here _))

/-- 量词域为全部旧对象。常量按矩阵实际使用的有限次出现收集。 -/
theorem compile {Γ : Set (Y → U)} {P : Y → Prop} (p : Local.Def H Γ P) (π : X → Y)
    (l : ∀ f ∈ Γ, ∃ a : X → Old V, Value H s T a ∧ ∀ x, f (π x) = (a x).val) :
    Free H s T (P ∘ π) := by
  obtain ⟨φ,m,e,k,b⟩ := p
  let Δ := {a : X → Old V | Value H s T a}
  have q : Inside.Def (part V) Δ (P ∘ π) := by
    refine (Inside.matrix (H:=H) (Γ:=Δ) m (σ:=fun x i => e i (π x)) ?_).congr fun x => b _
    intro i
    rcases k i with h|⟨u,t,r⟩
    · obtain ⟨a,d,v⟩ := l _ h
      exact .inl ⟨a,.inl d,funext v⟩
    simp only [r]
    exact Inside.Known.const _ t
  obtain ⟨ψ,n,w,u,v⟩ := q
  refine (matrix n (fun x i => w i x) ?_).congr v
  intro i
  rcases u i with h|⟨c,t⟩
  · exact h
  simp only [t]
  exact constant _
end
end R5ZHZYRaw
