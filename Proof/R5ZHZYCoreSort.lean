import R5ZHZYCoreCompile
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA Second
noncomputable section
variable {U X I : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n r : ℕ}
  {s : X → Vec V n} {T : X → Tables V 1 r} {a b : X → Old V}

abbrev extend (s : X → Vec V n) (c : I → Old V) : X × I → Vec V (n+1) := fun u => Fin.cons (c u.2) (s u.1)
theorem Var.last (s : X → Vec V n) (c : I → Old V) : Var (extend s c) (c ∘ Prod.snd) :=
  ⟨0,fun _ => Fin.cons_zero ..⟩
theorem Var.lift (h : Var s a) (c : I → Old V) : Var (extend s c) (a ∘ Prod.fst) := by
  obtain ⟨i,w⟩ := h
  exact ⟨i.succ,fun u => (Fin.cons_succ ..).trans (w u.1)⟩

namespace Rep
variable {c : I → Old V} {D : X → I → Prop}

theorem over (w : Rep (push s) (T ∘ Prod.fst) (fun u => ∃ i, c i = u.2))
    (p : Rep (extend s c) (T ∘ Prod.fst) (fun u => D u.1 u.2)) :
    Rep s T (fun u => ∃ i, D u i) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := w
  refine ⟨.ex (g.and f),fun u => ?_⟩
  constructor
  · rintro ⟨x,_,l,q⟩
    obtain ⟨i,rfl⟩ := (k (u,x)).mp l
    exact ⟨_,(h (u,i)).mp q⟩
  rintro ⟨i,v⟩
  exact ⟨_,trivial,(k (u,c i)).mpr ⟨_,rfl⟩,(h (u,i)).mpr v⟩

theorem every (w : Rep (push s) (T ∘ Prod.fst) (fun u => ∃ i, c i = u.2))
    (p : Rep (extend s c) (T ∘ Prod.fst) (fun u => D u.1 u.2)) :
    Rep s T (fun u => ∀ i, D u i) :=
  (over (D:=fun u i => ¬D u i) w p.neg).neg.congr fun _ => by simp

theorem transitive (x : Var s a) : Rep s T (fun u => Head.Trans (part V) (a u)) := by
  refine all ((mem (.here _) x.up).imp (all ?_))
  exact (mem (.here _) (Var.here s).up).imp (mem (.here _) x.up.up)

theorem ords (H : HeadData V) : Rep (push s) (T ∘ Prod.fst) (fun u => ∃ i, obj H i = u.2) := by
  have x := Var.here s
  have p : Rep (push s) (T ∘ Prod.fst) (fun u => Head.Ord (part V) u.2) :=
    (transitive x).and (all ((mem (.here _) x.up).imp (transitive (.here _))))
  apply p.congr
  exact fun u => ⟨fun h => ⟨asOrd H _ h,rfl⟩,fun ⟨i,e⟩ => e ▸ ord H i⟩

theorem emptySet (x : Var s a) : Rep s T (fun u => Index.Zero (part V) (a u)) :=
  all (mem (.here _) x.up).neg

theorem successor (x : Var s a) (y : Var s b) : Rep s T (fun u => Check.Succ (part V) (a u) (b u)) :=
  all ((mem (.here _) y.up).iff ((mem (.here _) x.up).or (eq (.here _) x.up)))

theorem inductiveSet (x : Var s a) : Rep s T (fun u => Head.Inductive (part V) (a u)) := by
  have i := Var.here s
  exact (ex ((mem i x.up).and (emptySet i))).and
    (all ((mem i x.up).imp (ex ((mem (.here _) x.up.up).and (successor i.up (.here _))))))

theorem numbers (H : HeadData V) : Rep (push s) (T ∘ Prod.fst) (fun u => ∃ i, OldInduction.old H i = u.2) := by
  have p : Rep (push s) (T ∘ Prod.fst) (fun u => ∀ t, Head.Inductive (part V) t → Mem (part V) u.2 t) :=
    all ((inductiveSet (.here _)).imp (mem (Var.here s).up (.here _)))
  apply p.congr
  intro u
  refine ⟨fun h => NatPlus.numbers H u.2 (h _ H.omega_head.1),?_⟩
  rintro ⟨i,h⟩ t l
  exact H.omega_head.2 _ l _ (h ▸ NatPlus.mem H i)
end Rep
end
end R5ZHZYCore
