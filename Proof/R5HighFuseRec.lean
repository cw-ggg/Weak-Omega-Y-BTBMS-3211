import R5HighFuseOrder

/-! 不用幂集的单行取迹。点 t 的证书只验证严格早于 t 的格，
返回值由当前格方程计算。对所有已证早格的证书存在式一并作旧部分离。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HeadClock HullTriangle
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {k : ℕ} {a : Old V}

abbrev Row (V : ℕ → U → U → Prop) (k : ℕ) := Vec V k → Old V → Prop

def Agrees (a : Old V) (S T : Row V k) (s : Vec V k) :=
  ∀ x, Dom a x → (S s x ↔ T s x)

abbrev OnStages (a : Old V) (S T : Row V k) := ∀ s, Legal a s → Agrees a S T s

theorem pure_outer {P : Row V k} (H : HeadData V) (p : PureRow P) : Base.Test V P := by
  intro Y Δ s x u v
  let G := insert x (Set.range fun i => fun y => s y i)
  apply PureDef.outer (H := H) (p (s := s) (Δ := G) (fun i => .inl (.inr ⟨i,rfl⟩)) (.inl (.inl rfl)))
  rintro _ (rfl|⟨i,rfl⟩)
  · exact v
  exact u i

theorem disagreement {T S : Row V k} (H : HeadData V)
    (t : Base.Test V T) (p : PureRow S) (a : Old V) {u : Vec V k → Prop}
    (q : ∀ {Y : Type} {Δ : Set (Y → Old V)} {s : Y → Vec V k}, Args Δ s →
      PureDef (part V) Δ (fun y => u (s y))) :
    Pred V (fun s => Legal a s ∧ u s ∧ ¬ Agrees a S T s) := by
  intro Y Δ s v
  let G := Set.range fun i => fun y => s y i
  have m : Args G s := fun i => .inl ⟨i,rfl⟩
  have l : ∀ f ∈ G, Term Δ (fun y => (f y).val) := by
    rintro _ ⟨i,rfl⟩
    exact v i
  refine ((legal_def a m).outer (H:=H) l).and (((q m).outer (H:=H) l).and (Def.neg ?_))
  refine allOld H ?_
  intro Z Θ π w x b
  have h : Terms Θ (s ∘ π) := fun i => w.term (v i)
  have c : Base.Test V S := pure_outer H p
  exact (mem_old_def (y := fun _ => a) b (Term.const _)).imp
    ((c (x := x) h b).iff (t (x := x) h b))

namespace Box
variable (B : Box a (k+1)) (F : Row V k → Row V k)

def Step :=
  ∀ {Y : Type} {Δ : Set (Y → Old V)} {s : Y → Vec V k} {x g : Y → Old V},
    Term Δ g → Args Δ s → Term Δ x →
    PureDef (part V) Δ (fun y => F (B.read (g y)) (s y) (x y))

def Cert (g : Old V) (s : Vec V k) :=
  ∀ t, Legal a t → Prev t s → Agrees a (B.read g) (F (B.read g)) t

def answer (s : Vec V k) (x : Old V) := ∃ g, B.Cert F g s ∧ F (B.read g) s x

theorem answer_def (p : B.Step F) : PureRow (B.answer F) := by
  intro Y Δ s x u v
  refine PureDef.ex a ?_
  intro Z Θ π w g b
  have l : Args Θ (s ∘ π) := fun i => w.term (u i)
  refine PureDef.and (every a ?_) (p b l (w.term v))
  intro W Ω ρ m t d
  refine (legal_def a d).imp ((prev_def a d (t := s ∘ π ∘ ρ) (fun i => m.term (l i))).imp ?_)
  refine PureDef.all a ?_
  intro J Λ μ j y e
  have r : Args Λ (t ∘ μ) := fun i => j.term (d i)
  have h := (m.trans j).term b
  exact (PureDef.mem e (Term.const a)).imp ((B.read_def h r e).iff (p h r e))

variable {B F} {T : Row V k}

def Local (a : Old V) (F : Row V k → Row V k) (T : Row V k) :=
  ∀ s, Legal a s → ∀ R, (∀ t, Legal a t → Prev t s → Agrees a R T t) → Agrees a (F R) T s

include H in
theorem sound (t : Base.Test V T) (h : Local a F T) {g s}
    (e : B.Cert F g s) (l : Legal a s) : Agrees a (F (B.read g)) T s := by
  refine h s l _ ?_
  by_contra bad
  have ne : ∃ u, Legal a u ∧ Prev u s ∧ ¬ Agrees a (B.read g) T u := by
    by_contra b
    exact bad fun u m n => Classical.byContradiction fun c => b ⟨u,m,n,c⟩
  have p : PureRow (B.read g) := fun {_ _ _ _} d b => B.read_def (Term.const g) d b
  have d : Pred V (fun u => Legal a u ∧ Prev u s ∧ ¬ Agrees a (B.read g) T u) := disagreement (u := fun u => Prev u s) H t p a (fun {_ _ _} v =>
    prev_def a (t := fun _ => s) v (fun _ => Term.const _))
  obtain ⟨u,⟨m,n,b⟩,min⟩ := minVec (H := H) d (fun _ v => v.1.2) ne
  apply b
  have eq := h u m _ (fun w q r => Classical.byContradiction fun v =>
    min w r ⟨q,r.trans n l,v⟩)
  exact fun x a => (e u m n x a).trans (eq x a)

theorem recursion (H : HeadData V) (t : Base.Test V T) (h : Local a F T) (p : B.Step F) :
    ∃ g, OnStages a (B.read g) T := by
  have pure : PureRow (B.answer F) := B.answer_def F p
  obtain ⟨g,c⟩ := B.store H pure
  have d : Pred V (fun s => Legal a s ∧ True ∧ ¬ Agrees a (B.read g) T s) :=
    disagreement (u := fun _ => True) H t (fun {_ _ _ _} u v => B.read_def (Term.const g) u v) a
      (fun {_ _ _} _ => constPure a True)
  refine ⟨g,?_⟩
  by_contra b
  have ne : ∃ s, Legal a s ∧ True ∧ ¬ Agrees a (B.read g) T s := by
    by_contra n
    exact b fun s m => Classical.byContradiction fun v => n ⟨s,m,trivial,v⟩
  obtain ⟨s,⟨l,_,bad⟩,min⟩ := minVec (H:=H) d (fun _ v => v.1.2) ne
  have early : ∀ u, Legal a u → Prev u s → Agrees a (B.read g) T u :=
    fun u m n => Classical.byContradiction fun v => min u n ⟨m,trivial,v⟩
  have cert : B.Cert F g s := by
    intro u m n x v
    have e := h u m _ (fun w q r => early w q (r.trans n l))
    exact (early u m n x v).trans (e x v).symm
  apply bad
  intro x v
  refine (c s x l.1 v).trans ⟨?_,fun q => ⟨g,cert,(h s l _ early x v).mpr q⟩⟩
  rintro ⟨f,e,r⟩
  exact (sound (H := H) t h e l x v).mp r
end Box
end R5HighFuse
