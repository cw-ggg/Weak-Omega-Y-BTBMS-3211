import R5WModelReviewCut

/-! The quantified history is the unique clean computation on the given grid. -/
set_option autoImplicit false
namespace R5WModelReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C H n K S} {g h : U}

theorem run_unique (a : P.run g) (ag : Clean V P.grid.d g)
    (b : P.run h) (bh : Clean V P.grid.d h) : g = h := by
  have sub {u v : U} (s : P.run u) (t : P.run v) (c : Clean V P.grid.d u)
      (z : U) (mem : Mem V z u) : Mem V z v := by
    obtain ⟨i,mi,x,q⟩ := c z mem
    have eq := coherent H P.grid.grid.2.2.1 (.inr rfl) (.inr rfl) s t mi (.inl mi) (.inl mi) x
    obtain ⟨w,mw,r⟩ := eq.mp ⟨z,mem,q⟩
    exact ((HeadBackground.base H).pair_eq r |>.trans ((HeadBackground.base H).pair_eq q).symm) ▸ mw
  exact Check.ext H _ _ fun z => ⟨sub a b ag z,sub b a bh z⟩

/-- For total limits the local alternatives lose no cases. Any old limit
graph is itself a relation at the first successor of the head. -/
theorem limits_iff {k : ℕ} {N : Thin.Model true k V} (names : BareRun.Named N.toHeadData)
    (d : E → Num V → Old V) : Limits N d ↔ ClosedAtLimits N.toHeadData d := by
  refine ⟨fun r => r.closed names,?_⟩
  intro close e ne many rows all
  choose v read using all
  obtain ⟨f,rep⟩ := close e ne many rows v read
  obtain ⟨_,D,j,mj,sj,_⟩ := first_layer N
  have old : Mem V f.val (D.L N.height) := D.head.symm ▸ (N.old _).mp f.property
  refine .inr (.inr ⟨_,D,j,f.val,mj,sj,D.nested _ _ sj.1 mj _ old,fun i y => ?_⟩)
  exact (Image.entry_part N.toHeadData f (OldInduction.old N.toHeadData i) y).symm.trans
    ((rep.2 i y).trans ⟨fun h => h ▸ read i,fun h => Fusion.graph_unique (read i) h⟩)

variable [LinearOrder S] [LinearOrder L] [LinearOrder J]

/-- Program, arithmetic and tails have been fixed before this point. The
clock's preparation stamps are obtained by recoding its chart. -/
structure Stage (M : Thin.Model true (n+1) V) (E K S : Type) [LinearOrder E] [LinearOrder K] where
  events : Events V E
  chart : Chart events M.toHeadData n
  first : E
  last : E
  bottom : ∀ e, first ≤ e
  top : ∀ e, e ≤ last
  slots : Slots M.toHeadData
  raw : E → Fibre M.toHeadData K S
  data : TableData events raw
  rank : Ranking M.toHeadData

variable {A : Raw (Tests V)}

def Stage.Laws (B : Stage M E K S) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (Z : Table (Old V) Unit L J) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible M.toHeadData → Prop := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  let grid : Five M.toHeadData (n+2) := (PacketTower.all M (num M.toHeadData 4)).choose
  let code := B.chart.recode grid B.data
  let facts := code.choose_spec.2.2
  exact fun D adm =>
    let P : Setup code.choose M.toHeadData n K S :=
      ⟨grid,facts.2.choose,B.first,B.bottom,B.slots,B.raw,facts.1,B.rank,names,A,h,D,adm⟩
    Nonempty (Fields (M := M) P (execute M P).choose B.last Z)

theorem Stage.stop (B : Stage M E K S) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (Z : Table (Old V) Unit L J) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)) (adm : D.admissible = Admissible M.toHeadData),
      B.Laws names h Z D adm → ¬ ∃ d, (B.raw B.first).candidate D ↑(zero M.toHeadData) d := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm laws
  let grid : Five M.toHeadData (n+2) := (PacketTower.all M (num M.toHeadData 4)).choose
  let code := B.chart.recode grid B.data
  let facts := code.choose_spec.2.2
  let P : Setup code.choose M.toHeadData n K S :=
    ⟨grid,facts.2.choose,B.first,B.bottom,B.slots,B.raw,facts.1,B.rank,names,A,h,D,adm⟩
  obtain ⟨f⟩ := laws
  exact R5WModelReview.stop (M := M) (execute M P).choose_spec.1 code.choose_spec.1 B.top f
end R5WModelReview
