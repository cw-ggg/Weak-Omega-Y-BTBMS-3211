import R5ZHZYCoverChoice
/-! 实切表接口。直接在实际池上要求交与签发规则，不使用原长时钟。
下降反证按 R5WModelReviewCut.stop，末切仅查尚在的签发。 -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5ZHZYCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] [LinearOrder S] [LinearOrder L] [LinearOrder J]
  {A : Raw (Tests V)} {Z : Table (Old V) Unit L J}

structure Scan (H : HeadData V) (A : Raw (Tests V))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (D : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V))
    (Z : Table (Old V) Unit L J) (E K S : Type) [LinearOrder E] [LinearOrder K] [LinearOrder S] where
  events : Events V E
  stamp : Stamped events
  first : E
  last : E
  bottom : ∀ e, first ≤ e
  top : ∀ e, e ≤ last
  T : E → Fibre H K S
  table : TableData events T
  p : Ranking H
  slots : Slots H
  kept : O H → E → Prop
  small : ∀ a, Def V {events.code} (kept a)
  traces : Choice.Trace T p A h
  cuts : Cursors H T
  frozen : ∀ e x, (T e).member x → (T e).name x = ⊥ ∨
    ∃ j t, slots.atSlot x j t ∧ (T e).name x = ↑t
  size : ∀ e x y, (T e).member x → (T e).member y → (T e).name x = (T e).name y →
    p.rank x ≤ p.rank y → (T e).size x ≤ (T e).size y
  inter : letI := numOrder H; letI := numBot (H := H) h
    ∀ e, Nonempty (Set.Iio e) → ∀ x, (T e).member x ↔ ∀ g, g < e → Pick D p A T kept g x
  request : letI := numOrder H; letI := numBot (H := H) h
    ∀ e a, zero H < a → (∀ g, g < e → kept a g) → ∀ r d, Issued H a r → Represents H r d →
    (∀ i, Pick D p A T kept e (d i) ∧ (T e).name (d i) < ↑a ∧
      ∀ j b, slots.atSlot (d i) j b → b < a) → kept a e
  spent : letI := numOrder H; letI := numBot (H := H) h
    ∀ x, Pick D p A T kept last x → (T last).name x = ⊥
  main : letI := numOrder H; letI := numBot (H := H) h
    ∀ b d, (∀ e, (∃ a v, (T e).candidate D a v) → (T e).leastBad D (b e)) →
      Readable events d → Output D p A T b d → ClosedAtLimits H d
  move : letI := numOrder H; letI := numBot (H := H) h
    ∀ u e, Adjacent u e → ∀ b, (T u).leastBad D b → Change (T u) (T e) b
  change : ∀ a, kept a last → ∀ u e, Adjacent u e → Change (T u) (T e) ↑a
  send : letI := numOrder H; letI := numBot (H := H) h
    ∀ a, kept a last → ∀ u e, Adjacent u e → ∀ x, Pick D p A T kept u x →
      (T u).name x = ↑a → (∃ b, (T e).leastBad D b ∧ b ≤ (T e).name x) → (T e).name x < ↑a →
      ∃ z, Pick D p A T kept e z ∧ (T e).name z = (T e).name x ∧
        (T e).key x < (T e).key z ∧ (T e).size x < (T e).size z
  special : letI := numOrder H; letI := numBot (H := H) h
    ∀ a, kept a last → ∀ d, Readable events d →
      Output D p A T (fun _ => ↑a) d → ClosedAtLimits H d
  body : letI := numOrder H; letI := numBot (H := H) h
    ∀ a r, kept a last → Issued H a r →
      Nonempty (R5WRead.Body D (T first) (T last) Z slots a (Mother H r))

namespace Scan
variable {M : Bare.Ground V} {h : letI := numOrder M.toHeadData; KeyDecode.Numbers A}
    {D : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h; Tails (Num V) (Old V)}

theorem stop (P : Scan M.toHeadData A h D Z E K S) (names : BareRun.Named M.toHeadData) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    D.admissible = Admissible M.toHeadData →
    ¬ ∃ v, (P.T P.first).candidate D ↑(zero M.toHeadData) v := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  let T := P.T
  let w := P.table
  let last := P.last
  intro adm
  rintro ⟨y,ad,mem,fall⟩
  have start (t : E) (first : ∀ u, ¬u < t) : ∃ a d, (T t).candidate D a d := by
    obtain rfl : t = P.first := le_antisymm (le_of_not_gt (first _)) (P.bottom t)
    exact ⟨_,y,ad,mem,fall⟩
  obtain ⟨b,⟨bn⟩,sheet,bit,low⟩ := w.first h D adm
  obtain ⟨d,read,out,opt⟩ := Choice.normalize names h sheet P.traces D adm
  have pe := pick_eq h P.p P.kept b D low
  obtain ⟨c,eq'⟩ := R5WChoose.merge h P.p T b P.kept D (by rw [← pe];exact P.inter)
  have eq : c.chosen = Pick D P.p A T P.kept := eq'.trans pe.symm
  have floor : ∀ e x, c.chosen e x → b e ≤ (T e).name x := by
    rw [eq'];exact R5WChoose.floor h P.p _ _ _ D low
  let R : Register P.events c P.slots b := by
    refine ⟨P.kept,P.small,fun e x hx => P.frozen _ _ (c.subset e x hx),floor,?_⟩
    intro a y v issued pos rep high e prev _ picked
    exact P.request _ _ pos prev y v issued rep (fun i => ⟨eq ▸ (picked i).1,(picked i).2,high i⟩)
  have step (u e : E) (lt : u < e) (prev : ∀ t, t < e → t ≤ u) : Shift (T u) (T e) (b u) := by
    apply Change.shift _ w
    by_cases ok : ∃ a v, (T u).candidate D a v
    · exact P.move u e ⟨lt,prev⟩ _ (low u ok)
    have empty (x) (m : (T e).member x) : False := by
      have pick := (P.inter e ⟨⟨u,lt⟩⟩ x).mp m u lt
      have bad (a) (hit : Occurs D P.p A (T u) a x) : False := by
        obtain ⟨v,q,_⟩ := hit_bad h P.p _ _ _ D hit
        exact ok ⟨_,v,q⟩
      exact pick.elim (fun ⟨a,_,r⟩ => bad a r) fun ⟨_,_,r⟩ => bad _ r
    exact ⟨fun x m => (empty x m).elim,fun x _ m => (empty x m).elim,fun x _ m => (empty x m).elim⟩
  have ini : Initial P.events c b D P.p d := by
    refine ⟨read,bit,fun e ok => ?_⟩
    have least := low e ok
    obtain ⟨_,z,cand,_⟩ := least.1
    obtain ⟨best,hit⟩ := opt e ⟨z,cand⟩
    exact ⟨least,best,fun i => by rw [eq]; exact .inl ⟨_,least,hit i⟩⟩
  have init := Ground.initial M names (P.main b d low read out) h c P.cuts P.stamp bn
    P.p D adm ini start step
  obtain ⟨_,best,sel,_⟩ := init last
  have old := best.valid.1
  rw [adm] at old
  obtain ⟨a,r,ticket,rep,_,high,allKept,_⟩ := Ground.retained M names P.stamp R last P.top old sel
  change ∀ e, P.kept a e at allKept
  have active := allKept last
  obtain ⟨body⟩ := P.body a r active ticket
  have mothers (i) : Mother H r (d last i) := ⟨i,(rep.2 _ _).mpr rfl⟩
  obtain ⟨u,cand,_⟩ := R5WRead.readback names h ticket rep mothers high D adm body
    best.valid.2.2
  obtain ⟨q,readQ,outQ,select⟩ := Choice.normalize names h (Sheet.fixed (w.pool ↑a)) P.traces D adm
  have closeQ := (P.special a active q readQ outQ)
  have hit (e) (ok : Best (T e) D P.p.rank ↑a (q e)) (i) : c.chosen e (q e i) := by
    rw [eq]
    exact .inr ⟨a,allKept e,(select e ⟨_,ok.valid⟩).2 i⟩
  let s : Schedule E (Num V) (Old V) (Label H) K S (Lex (O H × O H)) :=
    ⟨T,D,P.p.rank,priority P.p h D (by rw [adm]; exact fun _ x => x),↑a,q,
     fun e ok => (select e ok).1⟩
  have good : s.Good last := by
    refine Ground.propagate M names P.p h P.stamp s rfl adm readQ closeQ ((w.pool ↑a).bit H h D adm)
      (fun t first => ?_) ?_ ?_ last
    · obtain rfl : t = P.first := le_antisymm (le_of_not_gt (first _)) (P.bottom t)
      exact ⟨u,cand⟩
    · intro t e l prev ok
      have inside (i) : (T e).member (q t i) := by
        apply c.full _ ⟨⟨t,l⟩⟩
        intro j je
        rcases (prev j je).eq_or_lt with rfl|lt
        · exact hit _ ok i
        exact c.earlier _ _ (ok.valid.2.1 i).1 _ lt
      have shift := (P.change a active t e ⟨l,prev⟩).shift w
      have moved := shift.moved h adm ok.valid inside
      apply moved.special (init e).1
      intro i lo hi
      have selI := hit _ ok i
      rw [eq] at selI
      obtain ⟨z,pick,pay⟩ := P.send a active t e ⟨l,prev⟩ _ selI (ok.valid.2.1 i).2
        ⟨_,(init e).1,lo⟩ hi
      exact ⟨z,Choice.picked names h w P.traces P.size D adm _ _ _ pick,pay⟩
    intro e ne many ih
    exact P.cuts.limit h c e ne many q (fun u l => hit _ (ih u l))
  have finalPick := hit last good.1 ⊥
  rw [eq] at finalPick
  exact WithBot.coe_ne_bot ((good.1.valid.2.1 ⊥).2.symm.trans (P.spent _ finalPick))
end Scan
end R5ZHZYCover
