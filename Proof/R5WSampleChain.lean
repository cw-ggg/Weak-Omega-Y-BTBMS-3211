import R5WSampleLoss

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}
open R5WChart
variable {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

def Sub (x y : Old V) := ∀ u, Mem (part V) u x → Mem (part V) u y

/-- An internally well-ordered chain, even if it contains unused sets. -/
def Chain (w : Old V) := ∀ s, Sub s w → (∃ x, Mem (part V) x s) →
  ∃ x, Mem (part V) x s ∧ ∀ y, Mem (part V) y s → Sub x y

theorem chain_min (H : HeadData V) (w : Old V) (chain : Chain w) :
    MinimalOnSets (Prune w) := by
  intro b ne
  by_contra fail
  push Not at fail
  let lost := fun x => ∃ s u, Mem (part V) s b ∧ Mem (part V) u b ∧
    Prune w u s ∧ Mem (part V) x s ∧ ¬ Mem (part V) x u
  have d : Bare.Endpoint.Local.Def H {old} lost := by
    have a : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
    refine R5WFreeze.Safe.exOld H ?_
    intro X Γ π m s p
    refine R5WFreeze.Safe.exOld H ?_
    intro Y Δ ρ l u r
    have v := (m.trans l).term a
    refine (Bare.Endpoint.Local.Def.mem (l.term p) (.const _ (.old b.property))).and
      ((Bare.Endpoint.Local.Def.mem r (.const _ (.old b.property))).and (Bare.Endpoint.Local.Def.and ?_
        ((Bare.Endpoint.Local.Def.mem v (l.term p)).and (Bare.Endpoint.Local.Def.mem v r).neg)))
    apply (prune_test H w).comp (fun z => (u z,s (ρ z)))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact l.term p
    obtain rfl : j = old := hj
    exact r
  obtain ⟨u,t⟩ := R5WFreeze.Safe.slice d w
  obtain ⟨a,v⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => w) 6 u) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at v
  have eq (x) : Mem (part V) x a ↔ Mem (part V) x w ∧ lost x := (v x).trans (and_congr_right (t x))
  have some (s) (h : Mem (part V) s b) : ∃ x, Mem (part V) x a ∧ Mem (part V) x s := by
    obtain ⟨u,mu,r⟩ := fail s h
    obtain ⟨y,⟨x,mx,my⟩,e⟩ := r.2
    exact ⟨x,(eq x).mpr ⟨r.1 _ mx,s,u,h,mu,r,mx,fun m => ((e x).mp m).2 my⟩,mx⟩
  obtain ⟨s,l⟩ := ne
  obtain ⟨x,mx,_⟩ := some s l
  obtain ⟨y,my,minimal⟩ := chain a (fun _ h => ((eq _).mp h).1) ⟨x,mx⟩
  obtain ⟨_,s,z,_,mz,⟨_,i,_,f⟩,ys,yz⟩ := (eq _).mp my
  obtain ⟨j,mj,jz⟩ := some z mz
  exact yz ((f _).mpr ⟨ys,fun iy => ((f _).mp jz).2 (minimal _ mj _ iy)⟩)

theorem chain_range (H : HeadData V) (w : Old V) (read : Eval V {nat} old d)
    (mono : letI := numOrder H; ∀ i j, i ≤ j → Sub (d i) (d j))
    (range : ∀ x, Mem (part V) x w → ∃ i, d i = x) : Chain w := by
  letI := numOrder H
  rintro s l ⟨x,m⟩
  obtain ⟨i,rfl⟩ := range _ (l _ m)
  have q : Def V {nat} (fun i => Mem (part V) (d i) s) :=
    read.bind (olds H) (S := fun z => Mem (part V) z.2 s) (Def.mem (Term.snd _ _) (.const _))
  obtain ⟨j,mj,a⟩ := leastNum H q ⟨i,m⟩
  refine ⟨_,mj,fun y my => ?_⟩
  obtain ⟨k,rfl⟩ := range _ (l _ my)
  exact mono _ _ (le_of_not_gt fun lt => a _ lt my)

/-- A mixed criterion. The choice can vary from limit to limit. -/
def LocalSource (P : Setup (events F D) M.toHeadData n K S) (g : U) (p : Num V → Set.Iio t) :=
  Steps M.toHeadData P.A (Bit P g p) ∨ CoversLoss (Bit P g p)

theorem via (run : P.run g) (ne : Nonempty (Set.Iio t))
    {p : Num V → Set.Iio t} (read : ReadableAt D p) (cof : Cofinal M.toHeadData p)
    (s : LocalSource P g p) : ∀ b, Window b (P.actual (view V g) t).member :=
  s.elim (members run ne read cof) (loss_members run ne read cof)

theorem windows (run : P.run g) (s : LocalSource P g (rightCut F))
    (later : ∀ t, (∃ x, t = paid F x false) ∨ t = last F →
      Nonempty (Set.Iio t) → (∀ i, i < t → ∃ l, i < l ∧ l < t) →
      ¬ Wide M.toHeadData (events F D) t →
      ∃ p : Num V → Set.Iio t, ReadableAt D p ∧ Cofinal M.toHeadData p ∧ LocalSource P g p) :
    Windows P g := by
  rintro t (rfl|l) ne many small
  · exact via run ne (right_read D) (right_cofinal F) s
  obtain ⟨p,r,c,f⟩ := later t l ne many small
  exact via run ne r c f
end R5WSample
