import R4ReverseRecursion
import OneYTruth.Gap.RowParams

/-! A bit is a physical grid ordinal paired with an old object. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef PacketTower HullTriangle
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {d i j s t u g h : U}

abbrev Bits (V : ℕ → U → U → Prop) := U → Old V → Prop
abbrev Rule (V : ℕ → U → U → Prop) := Bits V → Bits V

def view (V : ℕ → U → U → Prop) (g : U) : Bits V :=
  fun i x => Graph.Entry V g i x.val

def prior (V : ℕ → U → U → Prop) (W : Bits V) (s : U) : Bits V :=
  fun i x => Mem V i s ∧ W i x

/-- Stability under bounded substitution for the history predicate. -/
def Known (V : ℕ → U → U → Prop) (Γ : Set (X → U)) (W : X → Bits V) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
    ∀ (i : Y → U) (x : Y → Old V), Term Δ i → Term Δ (fun z => (x z).val) →
      Def V Δ (fun z => W (π z) (i z) (x z))

def Low (V : ℕ → U → U → Prop) (φ : Rule V) :=
  ∀ {X : Type} {Γ : Set (X → U)} (W : X → Bits V), Known V Γ W →
    ∀ (i : X → U) (x : X → Old V), Term Γ i → Term Γ (fun z => (x z).val) →
      Def V Γ (fun z => φ (W z) (i z) (x z))

/-- The history argument is cut off even for negative occurrences. -/
def Valid (V : ℕ → U → U → Prop) (φ : Rule V) (d s g : U) :=
  ∀ i, Mem V i d → Levels.Through V s i → ∀ x,
    view V g i x ↔ φ (prior V (view V g) i) i x

def scan (V : ℕ → U → U → Prop) (φ : Rule V) (d u : U) : Bits V :=
  fun i x => ∃ g, Mem V g u ∧ Valid V φ d i g ∧ view V g i x

def write (V : ℕ → U → U → Prop) (φ : Rule V) (d u z : U) :=
  ∃ i, Mem V i d ∧ ∃ x : Old V,
    Graph.Pair V z i x.val ∧ φ (prior V (scan V φ d u) i) i x

variable {φ : Rule V}

theorem known_view {g : X → U} (a : Term Γ g) : Known V Γ (fun z => view V (g z)) :=
  fun _ m _ _ b c => Def.entry (m.term a) b c

theorem Known.prior {W : X → Bits V} {s : X → U} (e : Known V Γ W) (a : Term Γ s) :
    Known V Γ (fun z => R5WLogic.prior V (W z) (s z)) :=
  fun π m i x b c => (Def.mem b (m.term a)).and (e π m i x b c)

theorem valid_def (H : HeadData V) (p : Low V φ) (d : U) {s g : X → U}
    (a : Term Γ s) (b : Term Γ g) : Def V Γ (fun z => Valid V φ d (s z) (g z)) := by
  let l := Term.snd Γ (id : U → U)
  refine forall_mem (Term.const d) (((Def.mem l (a.fst id)).or (Def.eq l (a.fst id))).imp
    (allOld H (P := fun w x => view V (g w.1) w.2 x ↔ φ (prior V (view V (g w.1)) w.2) w.2 x) ?_))
  intro Y Δ π m x c
  exact (Def.entry (m.term (b.fst id)) (m.term l) c).iff
    (p (fun z => prior V (view V (g (π z).1)) (π z).2) (by
      intro Z Θ ρ n j y tj ty
      exact (Def.mem tj (n.term (m.term l))).and (Def.entry (n.term (m.term (b.fst id))) tj ty)) _ x (m.term l) c)

theorem known_scan (H : HeadData V) (p : Low V φ) (d : U) {u : X → U} (a : Term Γ u) :
    Known V Γ (fun z => scan V φ d (u z)) := by
  intro Y Δ π m i x b c
  exact exists_mem (m.term a) ((valid_def H p d (b.fst id) (Term.snd _ _)).and
    (Def.entry (Term.snd _ _) (b.fst id) (c.fst id)))

theorem write_def (H : HeadData V) (p : Low V φ) (d : U) {u z : X → U}
    (a : Term Γ u) (b : Term Γ z) : Def V Γ (fun w => write V φ d (u w) (z w)) := by
  refine exists_mem (Term.const d) (exOld H (P := fun w x => Graph.Pair V (z w.1) w.2 x.val ∧
    φ (prior V (scan V φ d (u w.1)) w.2) w.2 x) ?_)
  intro Y Δ π m x c
  let l := m.term (Term.snd Γ (id : U → U))
  exact (PacketTower.pair (m.term (b.fst id)) l c).and
    (p (fun z => prior V (scan V φ d (u (π z).1)) (π z).2) (by
      intro Z Θ ρ n j y tj ty
      exact (Def.mem tj (n.term l)).and (known_scan H p d (m.term (a.fst id)) ρ n j y tj ty)) _ x l c)

/-- Agreement on all tested bits follows by bounded ordinal induction. -/
theorem coherent (H : HeadData V) (o : Head.Ord V d)
    (hs : Levels.Through V d s) (ht : Levels.Through V d t)
    (a : Valid V φ d s g) (b : Valid V φ d t h)
    (mi : Mem V i d) (l : Levels.Through V s i) (r : Levels.Through V t i) :
    ∀ x, view V g i x ↔ view V h i x := by
  let P := fun j => Mem V j d → Levels.Through V s j → Levels.Through V t j →
    ∀ x, view V g j x ↔ view V h j x
  have le (z : U) : Def V {id} (fun j => Levels.Through V z j) :=
    (Def.mem ident (Term.const z)).or (Def.eq ident (Term.const z))
  have defn : Def V {id} P := by
    refine (Def.mem ident (Term.const d)).imp ((le s).imp ((le t).imp (allOld H ?_)))
    intro Y Δ π m x c
    exact (Def.entry (Term.const g) (m.term ident) c).iff (Def.entry (Term.const h) (m.term ident) c)
  refine PacketTower.induction H o defn ?_ i (.inl mi) mi l r
  intro j _ ih mj sj tj x
  have eq : prior V (view V g) j = prior V (view V h) j := by
    funext k y
    apply propext
    exact and_congr_right fun w => ih k w (o.1 _ mj _ w)
      (.inl (sj.down (hs.ord o) w)) (.inl (tj.down (ht.ord o) w)) y
  rw [a _ mj sj, b _ mj tj, eq]

theorem scan_eq (H : HeadData V) (o : Head.Ord V d) (mi : Mem V i d)
    (m : Mem V g u) (e : Valid V φ d i g) :
    prior V (scan V φ d u) i = prior V (view V g) i := by
  funext j y
  apply propext
  refine and_congr_right fun l => ?_
  have mj := o.1 _ mi _ l
  constructor
  · rintro ⟨q,_,w,b⟩
    exact (coherent H o (.inl mj) (.inl mi) w e mj (.inr rfl) (.inl l) y).mp b
  exact fun b => ⟨g,m,fun k mk kl => e k mk (.inl (by
    rcases kl with f|rfl
    · exact o.2 _ mi _ l _ f
    exact l)),b⟩

theorem validate (H : HeadData V) (o : Head.Ord V d) (ms : Mem V s d)
    (past : ∀ i, Mem V i s → ∃ h, Mem V h u ∧ Valid V φ d i h)
    (calcStep : ∀ i, Mem V i d → ∀ x, view V g i x ↔ φ (prior V (scan V φ d u) i) i x) :
    Valid V φ d s g := by
  intro i mi l x
  have eq : prior V (view V g) i = prior V (scan V φ d u) i := by
    funext j y
    apply propext
    refine and_congr_right fun w => ?_
    have mj := l.down (PairLex.member_ord o ms) w
    have md := o.1 _ ms _ mj
    obtain ⟨h,m,v⟩ := past j mj
    rw [calcStep _ md, scan_eq H o md m v, ← v j md (.inr rfl)]
    exact ⟨fun z => ⟨h,m,v,z⟩,fun ⟨_,_,a,b⟩ =>
      (coherent H o (.inl md) (.inl md) a v md (.inr rfl) (.inr rfl) y).mp b⟩
  rw [calcStep _ mi, eq]

#print axioms valid_def
#print axioms write_def
#print axioms coherent
#print axioms scan_eq
#print axioms validate
end R5WLogic
