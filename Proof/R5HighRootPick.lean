import R5HighBackDecode

/-! 在旧集上的选择。比较图本身已含整个池，故坏尾可在旧部直接分离。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WCode R5WChoose R5WSeed
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder L] {C : Table (Old V) Unit L J} {A : Raw (Tests V)}

/-- 仅分离整张旧比较图上能接某条严格旧降列的边。 -/
theorem tails (w : ClosedGraph V C) (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
      ∃ g : Old V, ∀ x y, Graph.Entry (part V) g x y ↔
        C.member x ∧ C.member y ∧ BelowBad D (lifted H C) ⊥ x y := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  obtain ⟨g,read⟩ := old_paths H w.relation ⊥
  refine ⟨g,fun x y => ?_⟩
  rw [read,OldPath,w.edge]
  constructor
  · rintro ⟨⟨mx,my,l⟩,f,onD,root,desc⟩
    choose d atD uniq using fun i => onD.2 _ (NatPlus.mem H i)
    have rep : Represents H f d := ⟨onD,fun n z =>
      ⟨fun a => (uniq n z a).symm,fun e => e ▸ atD n⟩⟩
    have eq := (rep.2 _ _).mp root
    have step (i j : Num V) (r : i < j) := (w.edge _ _).mp
      (desc (OldInduction.old H i) (OldInduction.old H j) _ _ r (atD i) (atD j))
    have ok : C.candidate D () d := by
      refine ⟨by rw [adm]; exact ⟨f,rep⟩,fun i => ⟨?_,rfl⟩,fun {_ _} a => (step _ _ a).2.2⟩
      exact (step i _ (h.step i)).1
    exact ⟨mx,my,⟨d,(lift_candidate H C D d).mpr ok,eq⟩,(lifted_lt H C _ _).mpr (.inr ⟨mx,my,l⟩)⟩
  rintro ⟨mx,my,⟨d,cand,rfl⟩,l⟩
  have ok := (lift_candidate H C D _).mp cand
  have ad := ok.1
  rw [adm] at ad
  obtain ⟨f,onD,r⟩ := ad
  have cmp := (lifted_lt H C _ _).mp l
  refine ⟨⟨mx,my,(cmp.resolve_left (fun a => a.2 my)).2.2⟩,f,onD,(r _ _).mpr rfl,?_⟩
  intro j m y z a v t
  obtain ⟨o,rfl⟩ := NatPlus.numbers H j (onD.domain v)
  obtain ⟨n,rfl⟩ := NatPlus.numbers H m (onD.domain t)
  rw [← (r _ _).mp v,← (r _ _).mp t]
  exact (w.edge _ _).mpr ⟨(ok.2.1 o).1,(ok.2.1 n).1,ok.2.2 (show o < n from a)⟩

/-- 对旧池的实际最小坏列。选择与判坏都不使用额外层。 -/
theorem pick (w : ClosedGraph V C) (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A) (p : Ranking H)
    (rank : Old V) (priority : ∀ x y, C.member x → C.member y →
      (Graph.Entry (part V) rank x y ↔ p.rank x ≤ p.rank y)) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ T : Tails (Num V) (Old V), T.admissible = Admissible H →
      (∃ v, C.candidate T () v) → ∃ u, Best C T p.rank () u := by
  letI := numOrder H
  letI := numBot (H := H) h
  rintro T adm ⟨v,cand⟩
  have t : Term {nat} (nat (V := V)) := .inl rfl
  let e : Events V (Num V) := ⟨nat,H.omega,numbers H,
    (Def.mem (Term.snd _ _) (t.fst nat)).neg.congr fun z => (show ¬z.2 < z.1 ↔ z.1 ≤ z.2 from not_lt)⟩
  have sheet := w.sheet H e
  obtain ⟨d,read,_,bad,_,step,done⟩ := sheet.column names h p ⊥ T adm
    ⟨v,(lift_candidate H C T v).mpr cand⟩
  have mem (i) : C.member (d i) := by
    obtain ⟨z,q,a⟩ := bad i
    rw [← a]; exact (q.2.1 _).1
  obtain ⟨g,r⟩ := tails w h T adm
  obtain ⟨f,m⟩ := filter_min H g rank
  have ad : Admissible H d := by
    apply of_edges names h read f
    intro i y
    have edge := (r _ _).mpr ⟨mem i,mem _,(step i).1⟩
    rw [m]
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨_,my,s⟩ := (r _ _).mp a
      exact p.injective (le_antisymm ((step i).2 y s)
        ((priority y _ my (mem _)).mp (b _ edge)))
    rintro rfl
    refine ⟨edge,fun z a => ?_⟩
    obtain ⟨_,mz,s⟩ := (r _ _).mp a
    exact (priority _ z (mem _) mz).mpr ((step i).2 z s)
  have b := done ad
  have ok := (lift_candidate H C T _).mp b.valid
  refine ⟨_,ok,?_⟩
  rintro i x ⟨y,a,rfl⟩ below
  refine b.min i _ ⟨y,(lift_candidate H C T y).mpr a,rfl⟩ ?_
  intro j l
  exact (lifted_lt H C _ _).mpr (.inr ⟨(ok.2.1 j).1,(a.2.1 ⊥).1,below j l⟩)

omit [LinearOrder L] in
theorem catalogue (vl : Constructible Truth.checks (part V))
    {size : Old V → O H} (sm : Eval V {old} mark size) :
    ∃ p : Ranking H, p.size = size := by
  have catalog (r : Old V) : Def V {mark} (fun a => HullCatalog.Value H a r) :=
    HullCatalog.value_def (i := id) (z := fun _ => r) (.inl rfl) (Term.const r.val)
  choose c good low using fun r => least_ord (catalog r) (HullCatalog.all_covered H vl r)
  have inj : Injective c := by
    intro x y e
    exact HullCatalog.value_unique (good x) (e.symm ▸ good y)
  let Γ := up {old (V := V)} (mark (H := H))
  have t : Term {old} (old (V := V)) := .inl rfl
  have u : Def V Γ (fun z => HullCatalog.Value H z.2 z.1) :=
    HullCatalog.value_def (Term.snd _ _) (t.fst _)
  have q : Def V Γ (fun z => ∀ a, a < z.2 → ¬ HullCatalog.Value H a z.1) := by
    refine allOrd ?_
    intro Y Δ π m a w
    exact (lt_mark (x := a) (y := fun y => (π y).2) w (m.term (Term.snd _ _))).imp
      (HullCatalog.value_def (i := a) (z := fun y => (π y).1) w (m.term (t.fst _))).neg
  refine ⟨⟨size,c,sm,(u.and q).congr ?_,inj⟩,rfl⟩
  rintro ⟨r,a⟩
  dsimp only
  exact ⟨fun ⟨v,l⟩ => le_antisymm (le_of_not_gt fun lt => low r a lt v)
    (le_of_not_gt fun lt => l _ lt (good r)),by rintro rfl; exact ⟨good r,low r⟩⟩

end
end R5HighRoot
