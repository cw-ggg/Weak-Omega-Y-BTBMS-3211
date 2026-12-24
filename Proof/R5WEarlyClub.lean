import R5WArrivals

/-! 反射任意有限组外层有界的见证请求。包括对真实运行的查询。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WEarly
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WArrivals R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}

structure Level (H : HeadData V) (b : Old V) : Prop where
  tr : Head.Trans V b.val
  omega : Mem V H.omega b.val
  room : Levels.History.Room V b.val

def Closed (H : HeadData V) (R : U → U → Prop) (b : Old V) :=
  ∀ z, Mem V z b.val → (∃ w, Mem V w H.carrier ∧ R z w) → ∃ w, Mem V w b.val ∧ R z w

def Often (H : HeadData V) (P : Old V → Prop) :=
  ∃ R, Small V R ∧ ∀ b, Level H b → Closed H R b → P b

namespace Often
variable {P Q : Old V → Prop}

theorem get (names : BareRun.Named M.toHeadData) (h : Often M.toHeadData P) (a : Old V) :
    ∃ b, Level M.toHeadData b ∧ Mem (part V) a b ∧ P b := by
  let H := M.toHeadData
  let D := R5WChart.grid M
  obtain ⟨R,d,t⟩ := h
  obtain ⟨z,m⟩ := Image.double H.model a (NatPlus.wObj H)
  obtain ⟨δ,lim,mz,r⟩ := Packet.reflect M names D R d z
  have l := Packet.low D δ
  have tr := D.trans _ l
  let b : Old V := ⟨_,Packet.level_old D δ⟩
  have g : Level H b := ⟨tr,tr _ mz _ (show Mem V H.omega z.val from (m _).mpr (.inr rfl)),
    Packet.room D l lim ⟨_,δ.property.1⟩⟩
  exact ⟨b,g,tr _ mz _ ((m _).mpr (.inl rfl)),t b g r⟩

theorem mono (p : Often H P) (f : ∀ b, Level H b → P b → Q b) : Often H Q := by
  obtain ⟨R,d,h⟩ := p
  exact ⟨R,d,fun b l c => f b l (h b l c)⟩

theorem always (f : ∀ b, P b) : Often H P :=
  ⟨Mem V,fun a b => Def.mem a b,fun b _ _ => f b⟩

theorem and (p : Often H P) (q : Often H Q) : Often H (fun b => P b ∧ Q b) := by
  obtain ⟨R,d,h⟩ := p
  obtain ⟨S,e,k⟩ := q
  let F := fun z w => (∃ x, Mem V x H.carrier ∧ R z x) → ∃ x, Mem V x w ∧ R z x
  let G := fun z w => (∃ x, Mem V x H.carrier ∧ S z x) → ∃ x, Mem V x w ∧ S z x
  have obs (T : U → U → Prop) (l : Small V T) : Small V (fun z w =>
      (∃ x, Mem V x H.carrier ∧ T z x) → ∃ x, Mem V x w ∧ T z x) := by
    intro X Γ z w u v
    have t := l (u.fst id) (Term.snd _ (id : U → U))
    exact (PacketTower.exists_mem (.const _) t).imp (PacketTower.exists_mem v t)
  refine ⟨fun z w => F z w ∧ G z w,fun a b => (obs R d a b).and (obs S e a b),?_⟩
  intro b l c
  have both (z) (m : Mem V z b.val) : ∃ w, Mem V w b.val ∧ F z w ∧ G z w := by
    apply c z m
    have one (T : U → U → Prop) : ∃ x : Old V, (∃ y, Mem V y H.carrier ∧ T z y) → T z x.val := by
      by_cases r : ∃ y, Mem V y H.carrier ∧ T z y
      · obtain ⟨y,j,v⟩ := r
        exact ⟨⟨_,(H.old _).mpr j⟩,fun _ => v⟩
      exact ⟨b,fun t => (r t).elim⟩
    obtain ⟨x,f⟩ := one R
    obtain ⟨y,g⟩ := one S
    obtain ⟨w,r⟩ := Image.double H.model x y
    exact ⟨_,(H.old _).mp w.property,fun a => ⟨_,(r _).mpr (.inl rfl),f a⟩,
      fun a => ⟨_,(r _).mpr (.inr rfl),g a⟩⟩
  constructor
  · apply h b l
    intro z m a
    obtain ⟨_,j,f,_⟩ := both z m
    obtain ⟨x,u,v⟩ := f a
    exact ⟨_,l.tr _ j _ u,v⟩
  apply k b l
  intro z m a
  obtain ⟨_,j,_,g⟩ := both z m
  obtain ⟨x,u,v⟩ := g a
  exact ⟨_,l.tr _ j _ u,v⟩
end Often

/-- 将有限个自由变量配成一个旧对象，供反射请求使用。 -/
structure Frame (H : HeadData V) (Γ : Set (X → U)) where
  code : X → Old V
  inj : Injective code
  mem : ∀ b, Level H b → ∀ x, Box Γ b x → Mem (part V) (code x) b
  graph : ∀ {Y : Type} {Δ : Set (Y → U)} (x : Y → X), Map Δ Γ x → ∀ z : Y → U, Term Δ z →
    Def V Δ (fun y => (code (x y)).val = z y)
  bind : ∀ {Y : Type} {Δ : Set (Y → U)} {P : Y → X → Prop},
    (∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → Y), Map Θ Δ π → ∀ x : Z → X, Map Θ Γ x →
      Def V Θ (fun z => P (π z) (x z))) → Def V Δ (fun y => ∃ x, P y x)

namespace Frame
variable {c : Y → U}

def single (r : SortCode H c) : Frame H {c} where
  code y := ⟨_,r.head y⟩
  inj := fun _ _ e => r.inj (congrArg Subtype.val e)
  mem _ _ _ m := m c rfl
  graph _ m _ l := Def.eq (m.term (.inl rfl)) l
  bind h := (h Prod.fst (Map.fst _ c) Prod.snd (by rintro _ rfl;exact Term.snd _ _)).ex r.range.choose_spec.2

noncomputable def extend (a : Frame H Γ) (r : SortCode H c) : Frame H (up Γ c) where
  code z := NameCode.pair H (a.code z.1) ⟨_,r.head z.2⟩
  inj := by
    intro x y e
    obtain ⟨f,g⟩ := NameCode.pair_inj e
    exact Prod.ext (a.inj f) (r.inj (congrArg Subtype.val g))
  mem := by
    intro b l x h
    have m := a.mem b l x.1 (fun f u => h _ (.inr ⟨⟨f,u⟩,rfl⟩))
    obtain ⟨z,j,k⟩ := (l.room.closed H).pair _ _ m (h _ (.inl rfl))
    let w : Old V := ⟨_,H.closed b.property j⟩
    have e : NameCode.pair H (a.code x.1) ⟨_,r.head x.2⟩ = w :=
      (NameCode.pair_eq (H := H)).mpr ((Image.pair_part H _ _ _).mpr k)
    exact e.symm ▸ (show Mem (part V) w b from j)
  graph := by
    intro Z Θ x m z t
    have s : Map Θ Γ (Prod.fst ∘ x) := (Map.fst Γ c).trans m
    have v := m.term (Term.snd Γ c)
    have q : Def V Θ (fun y => ∃ w : Old V, (a.code (x y).1).val = w.val ∧
        Graph.Pair V (z y) w.val (c (x y).2)) := by
      refine exOld H ?_
      intro W Λ π n w f
      exact (a.graph (Prod.fst ∘ x ∘ π) (s.trans n) (old ∘ w) f).and (PacketTower.pair (n.term t) f (n.term v))
    apply q.congr
    intro y
    let u : Old V := ⟨_,r.head (x y).2⟩
    have p := (Image.pair_part H _ (a.code (x y).1) u).mp ((NameCode.pair_eq (H := H)).mp rfl)
    constructor
    · rintro ⟨w,e,k⟩
      obtain rfl : a.code (x y).1 = w := Subtype.ext e
      exact Val.Bounded.pair_unique H p k
    exact fun e => ⟨_,rfl,e ▸ p⟩
  bind := by
    intro Z Θ P h
    have q : Def V Θ (fun z => ∃ x, ∃ y, P z (x,y)) := by
      refine a.bind ?_
      intro W Λ π m x s
      exact (h (π ∘ Prod.fst) (m.trans (Map.fst Λ c)) (fun w : W × Y => (x w.1,w.2)) (by
        rintro _ (rfl|⟨j,rfl⟩)
        · exact Term.snd _ _
        exact (s.term (.inl j.property)).fst c)).ex r.range.choose_spec.2
    exact q.congr fun _ => by simp

theorem reflect (a : Frame H Γ) (r : SortCode H c) {P : X × Y → Prop}
    (p : Def V (up Γ c) P) : Often H (fun b => ∀ x, Box Γ b x → (∃ y, P (x,y)) →
      ∃ y, Mem V (c y) b.val ∧ P (x,y)) := by
  let R := fun u v => ∃ x, (a.code x).val = u ∧ ∃ y, c y = v ∧ P (x,y)
  have d : Small V R := by
    intro Z Θ u v f g
    refine a.bind ?_
    intro W Λ π m x s
    refine (a.graph x s _ (m.term f)).and (Def.ex (S := fun w : W × Y => c w.2 = v (π w.1) ∧ P (x w.1,w.2)) ?_ r.range.choose_spec.2)
    refine (Def.eq (Term.snd _ _) ((m.term g).fst c)).and ?_
    apply p.comp (fun w : W × Y => (x w.1,w.2))
    rintro _ (rfl|⟨j,rfl⟩)
    · exact Term.snd _ _
    exact (s.term (.inl j.property)).fst c
  refine ⟨R,d,?_⟩
  rintro b l h x m ⟨y,t⟩
  obtain ⟨_,j,x',e,y',rfl,z⟩ := h _ (a.mem b l x m) ⟨_,(H.old _).mp (r.head y),x,rfl,y,rfl,t⟩
  obtain rfl := a.inj (Subtype.ext e)
  exact ⟨_,j,z⟩
end Frame
end R5WEarly
