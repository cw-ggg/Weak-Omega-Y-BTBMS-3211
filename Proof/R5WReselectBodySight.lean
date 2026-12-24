import R5WReselectBodyRow
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WReselectBody
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present)
open R5WCrossStep (Below Valid loaded)
open R5WTerminal (Has First Chain Inherit lenAt kid Output markHigh receive)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WTerminal (Transfer Place OriginSlot flag_at place_num place spelling Tapes Scripts Scale Under common_scale)
open R5WRebase (scope limit SelfTable Common)
open R5WCrossOpen (zero_slot)
include m first run src pool

theorem point (a : O H) (mother : F.mother (view V g) F.first a x) (posA : zero H < a)
    (valid : j < lenAt R H x) :
    let y := kid R H a x j
    let w := R5WBranches.index R (R5WFreeze.address R H x) j
    let T := F.actual (view V g) F.first
    R5WRebase.Point R a T.name (markHigh R H) (loc R w) y ∧
    loc R w = R5WRebase.atKid R (R5WFreeze.address R H) x j ∧
    (∀ t, Place H y t ↔ t = numeral H w) ∧ (T.name y = ⊥ → y = numeral H w) := by
  obtain ⟨z,f,l⟩ := loaded m first (present run mother.1)
  unfold lenAt at valid
  rw [address_eq R l] at valid ⊢
  intro y w T
  have pick := mother.1
  have dj := direct R valid
  have move : loc R w = site R (word R z) (R5WBranches.base R z) (pos R z j) :=
    (move m first run src pool pick l dj).2
  have shut : R5WMixed.Shut R (loc R w) ↔ R5WBlocks.Closed R (word R z) (pos R z j) := by
    rw [R5WMixed.Shut,move,layer,site,R.left_pair,R.left_pair,R.right_pair]
  have h : head R w = get R (word R z) (pos R z j) := by rw [head,word,col,move,layer,site,R.left_pair,R.left_pair,R.right_pair]
  have cases := (classify m first run src pool a pick l valid).2
  have pl : ∀ t, Place H y t ↔ t = numeral H w := by
    rcases cases with ⟨_,e,_⟩|⟨_,⟨st,e⟩|⟨_,v⟩⟩
    · rw [show y = _ from e];exact place_num _ _
    · rw [show y = _ from e];exact fun _ => place (R5WCrossStep.push_load R l st)
    obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := v;exact fun _ => place p
  have bare := (flag_at (R := R) pl).symm
  have loc' : loc R w = R5WRebase.atKid R (R5WFreeze.address R H) x j := by
    unfold R5WRebase.atKid;rw [address_eq R l];exact move
  rcases cases with ⟨closed,e,no⟩|⟨opened,cases⟩
  · have tag : T.name y = ⊥ := by
      change (F.raw F.first).name (kid R H a x j) = ⊥
      rw [e,m.table];apply last_label R
      intro q g load
      rcases load.2 with ⟨eq',p,rep,_⟩|⟨_,_,bad⟩
      · obtain rfl := OldInduction.old_inj H eq';exact (no _ rep).elim
      exact (pack_ne bad).elim
    have f' : markHigh R H y = false := by
      apply bare.mp
      change R.right (get R (head R w) R.zero) = R.zero;rw [h]
      have bnd := layerBound m first run src pool pick l
      have phy := R5WCrossSize.picked_physical m first run src pool pick l
      exact (R5WBranches.bare R phy.1 bnd dj.2.1 dj.2.2.1).mp
        ((closed.2.resolve_left dj.2.2.1.ne').2)
    exact ⟨⟨iff_of_true (shut.mpr closed) tag,bare,fun _ => f',tag.le.trans bot_le,by simp [f']⟩,
      loc',pl,fun _ => e⟩
  have read : ∃ b : O H, T.name y = ↑b ∧ b ≤ a ∧ (markHigh R H y = true → b = a) := by
    rcases cases with ⟨st,e⟩|⟨b',reuse⟩
    · exact ⟨a,R5WCrossStep.signed m first _ x y ⟨_,_,st,.inr ⟨posA,_,l,e.symm⟩⟩,le_rfl,fun _ => rfl⟩
    obtain ⟨b,t,q,h,p,_,_,_,_,_,slot,_,_,_,_,eq⟩ := reuse
    have high := mother.2.2
    rw [m.slots] at high
    exact ⟨b,eq,(high _ _ slot).le,by rw [bare.mp b'];simp⟩
  obtain ⟨b,tag,lo,hi⟩ := read
  have non : T.name y ≠ ⊥ := by rw [tag];exact WithBot.coe_ne_bot
  exact ⟨⟨iff_of_false (mt shut.mp opened) non,bare,fun p => (non p).elim,by rw [tag];exact WithBot.coe_le_coe.mpr lo,
    fun t => by rw [tag,hi t]⟩,loc',pl,fun p => (non p).elim⟩

theorem transfer (mother : F.mother (view V g) F.first a x) (pos : zero H < a)
    (v : j < lenAt R H x) (open' : (First F g).name (kid R H a x j) ≠ ⊥) :
    Transfer R H x a (kid R H a x j) (scope R H x j) := by
  have pick := mother.1
  have obs := point m first run src pool a mother pos v
  obtain ⟨z,f,l⟩ := loaded m first (present run pick)
  unfold scope R5WRebase.atKid
  unfold lenAt at v;rw [address_eq R l] at v obs ⊢
  have zero := zero_slot m first run pick
  have site := obs.2.1;unfold R5WRebase.atKid at site;rw [address_eq R l] at site
  have real : col R (R5WBranches.index R z j) < len R (word R (R5WBranches.index R z j)) := by
    simp only [col,word,site,R5WRebase.childSite,R5WMixedRows.entry,R5WPool.site,layer,R.left_pair,R.right_pair]
    exact (direct R v).2.1
  rcases (classify m first run src pool a pick l v).2 with ⟨c,_⟩|⟨_,⟨st,eq⟩|⟨_,reuse⟩⟩
  · apply False.elim;apply open';apply obs.1.shut.mp
    rw [site];simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,R5WPool.site,layer,R.left_pair,R.right_pair];exact c
  · rw [eq]
    obtain ⟨i,h⟩ := zero
    refine ⟨by rw [address_eq R (R5WCrossStep.push_load R l st)];exact site,
      by rw [address_eq R (R5WCrossStep.push_load R l st)];exact real,⟨_,(R5WCrossStep.inherit_slots R l st).mpr (.inl h)⟩,?_⟩
    unfold OriginSlot R5WRebase.limit;rw [address_eq R l]; exact fun _ _ => (R5WCrossStep.inherit_slots R l st).mp
  obtain ⟨_,t,q,h,p,path,taken,ll,out,_⟩ := reuse
  obtain ⟨i,h⟩ := zero_slot m first run taken
  exact ⟨by rw [address_eq R out];exact site,by rw [address_eq R out];exact real,
    ⟨_,(Load.slot R out).mpr ((Load.slot R ll).mp h)⟩,fun _ _ k =>
      .inl (R5WCrossStep.prefix_slot m first run pick path ((Load.slot R ll).mpr ((Load.slot R out).mp k)))⟩

/-- 新出口以原签发图中的下标登记，重用出口从原发送者取得实记录。 -/
theorem scripts (tapes : Tapes R d) {q : Old V} {e : R5WChart.Event P} (keep : F.kept (view V g) a e)
    (issue : Issued H a q) : Scripts R B F g a q := by
  intro x h i lt y tag f b _
  have mom := receive run keep issue h
  have k := R5WChanges.retained run keep (F.bottom e)
  obtain ⟨z,r,l⟩ := loaded m first (present run mom.1)
  have obs := point m first run src pool a mom ((F.request run _ _).mp k).1 lt
  unfold lenAt at lt
  rw [address_eq R l] at lt obs
  obtain ⟨u,p⟩ := h
  have live : Live F g y := by
    rcases (classify m first run src pool a mom.1 l lt).2 with ⟨c,_⟩|⟨_,⟨st,t⟩|⟨_,reuse⟩⟩
    · apply False.elim;apply tag;apply obs.1.shut.mp
      rw [obs.2.1,R5WRebase.atKid,address_eq R l]
      simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,layer,site,R.left_pair,R.right_pair];exact c
    · have dom := ((F.request run _ _).mp k).2.2
      obtain ⟨d,q',e,w,_⟩ := dom
      obtain rfl := issued_unique e issue
      unfold y;rw [t];exact (R5WCrossStep.enroll m first run k e w.1 p l st).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_⟩ := reuse
    exact v
  obtain ⟨val,j,_,eq,_⟩ := R5WCrossStep.layer_of m first run src pool mom.1 l
  have sub := (move m first run src pool mom.1 l (direct R lt)).1
  obtain ⟨ww,_,ld⟩ := loaded m first live
  have place' := (obs.2.2.1 (numeral H ww)).mp ((place ld).mpr rfl)
  obtain rfl := OldInduction.old_inj H place'
  exact R5WCrossOpen.script m first run src pool tapes live ld sub.2.1 (sub.2.2.1.symm.trans eq) f b
end
end R5WReselectBody
