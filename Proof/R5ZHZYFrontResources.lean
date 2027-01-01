import R5ZHZYFrontPrice
import R5ZHZYScanTrace
/-! 同一优先次序、同一闭母列的初切资源。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYFront
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WLogic R5WFreeze R5WPool R5WBranches R5ZHZYScan R5ZHZYCover
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {ℓ : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  (X : Base M R ℓ)
local notation "H₀" => M.toHeadData

/-- 闭记录与初切的扩充池不相交，零名保留为普通名字。 -/
theorem disjoint : Disjoint (R5WBlocks.pool R X.d H₀ X.key X.r).member X.pre.raw.member := by
  intro v left right x t
  obtain ⟨i,z,e,w,rfl⟩ := left x t
  obtain ⟨a,r,_,c⟩ := right _ t
  have tag := X.pre.closed_tag X.src (w := z) ⟨i,e,w⟩
  exact WithBot.bot_ne_coe (tag.symm.trans (X.pre.signed a r _ c))

theorem posts : Posts R X.u X.pre.raw := by
  intro x t
  obtain ⟨i,c⟩ := R5WCrossStep.ticket R X.src X.pool t
  exact ⟨⟨_,_,.inl ⟨rfl,i,rfl⟩,c⟩,X.pre.signed _ _ _ c⟩

theorem pair (x y) (tx : Ticket R H₀ X.u (numeral H₀ x)) (ty : Ticket R H₀ X.u (numeral H₀ y)) :
    X.pre.raw.key (numeral H₀ x) < X.pre.raw.key (numeral H₀ y) ↔
      R5WMixed.Before R decoder (loc R x) (loc R y) := by
  obtain ⟨a,g,i,l,q⟩ := R5WKeys.ticket_origin X.src X.pool tx
  obtain ⟨b,h,j,m,v⟩ := R5WKeys.ticket_origin X.src X.pool ty
  change X.k.value _ (Start.cursor R X.names _) < X.k.value _ (Start.cursor R X.names _) ↔ _
  unfold Start.cursor
  rw [R5WFreeze.init R X.names l q,R5WFreeze.init R X.names m v]
  exact R5WKeys.mixed_iff X.b a b X.top X.read

theorem candidate (seed : R5WFreeze.Seed R H₀ decoder X.u) :
    let F := X.pre.raw
    let h := X.pre.h
    let J := X.pre.D
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∃ y, F.candidate J ↑(zero H₀) y := by
  obtain ⟨y,ok,t,lt⟩ := seed
  have hit := fun i => posts X _ (t i)
  have step (i j) (l : smallLt H₀ i j) : X.pre.raw.key (y j) < X.pre.raw.key (y i) := by
    obtain ⟨a,b,ea,eb,e⟩ := lt i j l
    rw [ea,eb]
    exact (pair X a b (ea ▸ t j) (eb ▸ t i)).mpr e
  have adm := X.pre.adm
  exact ⟨y,by rw [adm];exact ok,hit,fun {i j} l => step i j l⟩

theorem priority (s : Bare.Endpoint.Local.Eval H₀ {old} mark X.p.code) :
    Square V (fun x y => X.pre.p.rank x ≤ X.pre.p.rank y) := by
  rw [X.costEq]
  let p := R5WCrossSize.rank R X.names X.p
  have d := Safe.compare (R5WCrossSize.cost R X.names)
  have a := Safe.converse (P := fun x y => p.size x < p.size y) d
  have b := Safe.converse (P := fun x y => X.p.code x < X.p.code y) (Safe.compare s)
  have test : Bare.Endpoint.Local.Def H₀ (up {old} old) (fun z => p.rank z.1 ≤ p.rank z.2) := by
    refine (d.or ((d.neg.and a.neg).and b.neg)).congr ?_
    intro z
    rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
    change _ ↔ _ ∨ _ ∧ X.p.code z.1 ≤ X.p.code z.2
    simp only [not_lt]
    exact or_congr Iff.rfl (and_congr ⟨fun v => le_antisymm v.2 v.1,fun v => ⟨v.ge,v.le⟩⟩ Iff.rfl)
  intro c
  obtain ⟨g,q⟩ := R5ZHZYL.squareLocal (P := fun x y => p.rank x ≤ p.rank y) test c
  exact ⟨g,fun x y l r => (q _ _).trans (by simp only [l,r,true_and]; rfl)⟩

theorem edge (a : Label H₀) : Square V (R5ZHZYScan.Edge X.pre.raw a) := by
  have k := Start.localFirst R X.names
  have v := (R5WCrossStep.Safe.stock R X.names X.ad).and (Safe.name R X.names k a)
  have t : Bare.Endpoint.Local.Def H₀ (up {old} old) (fun z => R5ZHZYScan.Edge X.pre.raw a z.1 z.2) :=
    (v.comp Prod.snd (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)).and
      (Safe.key (R5WKeys.localKey X.names X.read) k)
  intro b
  obtain ⟨g,q⟩ := R5ZHZYL.squareLocal (P := R5ZHZYScan.Edge X.pre.raw a) t b
  exact ⟨g,fun x y l r => (q x y).trans (by simp only [l,r,true_and])⟩

theorem trace (s : Bare.Endpoint.Local.Eval H₀ {old} mark X.p.code) :
    Choice.Trace X.pre.plan.raw X.pre.p R.toRaw X.pre.h :=
  R5ZHZYScan.trace M X.gl (by omega) X.names X.pre.h X.pre.data X.pre.p (priority X s)
    (fun _ a _ => edge X a)

def Selected :=
  let F := X.pre.raw
  let h := X.pre.h
  let J := X.pre.D
  let p := X.pre.p
  let take := X.pre.pick
  letI := numOrder H₀
  letI := numBot (H := H₀) h
  ∃ y, Best F J p.rank ↑(zero H₀) y ∧ ∀ i, take (y i)

theorem selected (s : Bare.Endpoint.Local.Eval H₀ {old} mark X.p.code)
    (seed : R5WFreeze.Seed R H₀ decoder X.u) : Selected X := by
  have choose := Choice.choose X.names X.pre.h (Sheet.fixed (X.pre.data.pool ↑(zero H₀)))
    (trace X s) X.pre.D X.pre.adm
  obtain ⟨d,_,q⟩ := choose
  obtain ⟨b,read⟩ := q () (candidate X seed)
  refine ⟨_,b,fun i => (Plan.take X.pre.run () _).mpr (.inl ⟨↑(zero H₀),?_,?_⟩)⟩
  · exact if_pos (rfl : () = X.pre.plan.first) |>.symm ▸ rfl
  rw [X.pre.base]
  exact ⟨i,(read _ _).mpr rfl⟩
end
end R5ZHZYFront
