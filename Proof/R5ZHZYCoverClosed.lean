import R5ZHZYCoverModel
/-! 闭池在单个旧图内直接筛选。改写 R5WSeed.ClosedGraph.pick。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYCover.Closed
open R5WSeed
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WCode R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U K L J S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder J]
  {C : Table (Old V) Unit L J} {F : Fibre H K S} {u : Num V → Old V}
  {n : ℕ} {M : Bare.Ground V}

omit [LinearOrder J] in
/-- A constant family suffices for the existing selection theorem. Only
one output at zero is used, with no dependence on later events. -/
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
  obtain ⟨g,r⟩ := old_paths H w.relation ⊥
  have eligible (x y : Old V) (mx : C.member x) : Graph.Entry (part V) g x y ↔
      BelowBad T (lifted H C) ⊥ x y := by
    rw [r]
    constructor
    · rintro ⟨l,g,onD,root,desc⟩
      choose z atZ uniq using fun n => onD.2 _ (NatPlus.mem H n)
      have rep : Represents H g z := ⟨onD,fun n a =>
        ⟨fun u => (uniq n a u).symm,fun e => e ▸ atZ n⟩⟩
      have eq := (rep.2 _ _).mp root
      have pair (j m : Num V) (a : j < m) := (w.edge _ _).mp
        (desc (OldInduction.old H j) (OldInduction.old H m) _ _ a (atZ j) (atZ m))
      have first := (w.edge _ _).mp l
      refine ⟨⟨z,(lift_candidate H C T z).mpr ⟨by rw [adm];exact ⟨g,rep⟩,?_,
        fun {_ _} a => (pair _ _ a).2.2⟩,eq⟩,(lifted_lt H C _ _).mpr (.inr first)⟩
      intro n
      refine ⟨?_,rfl⟩
      rcases (bot_le : ⊥ ≤ n).eq_or_lt with rfl|a
      · rw [eq];exact first.2.1
      exact (pair _ _ a).2.1
    rintro ⟨⟨z,ok,rfl⟩,l⟩
    have a := (lift_candidate H C T z).mp ok
    have ad := a.1
    rw [adm] at ad
    obtain ⟨g,onD,r⟩ := ad
    have my := (a.2.1 ⊥).1
    have small := ((lifted_lt H C _ _).mp l).resolve_left fun t => t.2 my
    refine ⟨(w.edge _ _).mpr ⟨mx,my,small.2.2⟩,g,onD,(r _ _).mpr rfl,?_⟩
    intro j m y z b v t
    obtain ⟨o,rfl⟩ := NatPlus.numbers H j (onD.domain v)
    obtain ⟨n,rfl⟩ := NatPlus.numbers H m (onD.domain t)
    rw [← (r _ _).mp v,← (r _ _).mp t]
    exact (w.edge _ _).mpr ⟨(a.2.1 _).1,(a.2.1 _).1,a.2.2 (show o < n from b)⟩
  obtain ⟨f,m⟩ := filter_min H g rank
  have ad : Admissible H d := by
    apply of_edges names h read f
    intro i y
    have edge := (eligible _ _ (mem i)).mpr (step i).1
    rw [m]
    constructor
    · rintro ⟨a,b⟩
      have s := (eligible _ _ (mem i)).mp a
      obtain ⟨_,cb,rfl⟩ := s.1
      have my := (cb.2.1 ⊥).1
      exact p.injective (le_antisymm ((step i).2 _ s)
        ((priority _ _ my (mem _)).mp (b _ edge)))
    rintro rfl
    refine ⟨edge,fun z a => ?_⟩
    have s := (eligible _ _ (mem i)).mp a
    obtain ⟨_,cb,rfl⟩ := s.1
    have mz := (cb.2.1 ⊥).1
    exact (priority _ _ (mem _) mz).mpr ((step i).2 _ s)
  have b := done ad
  have ok := (lift_candidate H C T _).mp b.valid
  refine ⟨_,ok,?_⟩
  rintro i x ⟨y,a,rfl⟩ below
  refine b.min i _ ⟨y,(lift_candidate H C T y).mpr a,rfl⟩ ?_
  intro j l
  exact (lifted_lt H C _ _).mpr (.inr ⟨(ok.2.1 j).1,(a.2.1 ⊥).1,below j l⟩)

variable {D : Decoder n} {d : Num V → Num V} {p : Ranking H}

/-- First obtain an actual old optimal closed column. For that fixed column,
any physical zero-issuance table with the local laws has a bad zero fibre.
No later event, choice rule or limit hypothesis occurs in the construction. -/
theorem first_bad (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (mix : NatPlus.Mixed H A)
    (ad : Admissible H (OldInduction.old H ∘ d))
    (desc : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (d j) (d i))
    (w : Input H D d C p) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∃ (T : Tails (Num V) (Old V)) (u : Num V → Old V), T.admissible = Admissible H ∧
      T.shift = (PA.numbers A).plus ∧ Best C T p.rank () u ∧
      ∀ {K S : Type} [LinearOrder K] (F : Fibre H K S),
        Children H C F u → ∃ v, Admissible H v ∧
          (∀ i, F.member (v i) ∧ F.name (v i) = ↑(zero H)) ∧ StrictAnti (F.key ∘ v) := by
  letI := numOrder H
  letI := numBot (H := H) h
  obtain ⟨T,adm,shift⟩ := R5WLogic.old_tails names h mix
  obtain ⟨z,cand,_⟩ := initial_closed names h ad desc w.forest w.cover T adm
  obtain ⟨⟨G⟩,r,q⟩ := w.allRoots.compile (C := C) ad w.less p w.order
  obtain ⟨u,best⟩ := pick G names h p r q T adm ⟨z,cand⟩
  refine ⟨T,u,adm,shift,best,?_⟩
  intro K S _ F B
  obtain ⟨v,ok,_⟩ := zero_pool names h B T adm best.valid (best.selected w.size)
  exact ⟨v,by rw [← adm]; exact ok.1,ok.2⟩

end R5ZHZYCover.Closed
