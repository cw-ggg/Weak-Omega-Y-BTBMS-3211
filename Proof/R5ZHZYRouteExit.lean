import R5ZHZYRouteOpen
/-! 由同一份末切签发取得出口的唯一性、读表和支付。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent Listed reply Attached Reaches)
open R5WChanges (Copy used query OnRoute)
open R5WCrossStep (Below depth)
open R5WReselectSend (Record Bill)
open R5WRender (entire originAt)
variable (X : Input H R d u m b) {W : X.E → Row H} (run : X.Done W)
  {x y f h : Old V} {z w s t v i j k r₀ : Num V}
open R5WCrossStep (Child Step Valid below_pr zero_load push_load inherit_slots)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
variable {a a₀ : O H} {q t₀ : Old V}
variable (ev : Evidence R H d) (cmp : Compares H R decoder d key) (price : R5WCrossSize.Priced R H r)
  (keep : (W X.terminal).keep a) (issue : Issued H a q)
open R5WRebase (scope limit Common Open SelfTable)
open R5WTerminal (Under Scale OriginSlot common_scale spelling)
theorem named (x y : Old V) (l : (X.T W X.startCut).name x ≠ ⊥)
    (r : (X.T W X.startCut).name y ≠ ⊥) :
    let Z := X.T W X.startCut
    (Z.name x < Z.name y → Z.key x < Z.key y) ∧ (Z.key x < Z.key y → Z.name x ≤ Z.name y) := by
  intro Z
  have nm (x) : Z.name x = label R H x (X.cursor X.startCut x) := by
    rfl
  obtain ⟨a,hx⟩ := WithBot.ne_bot_iff_exists.mp l
  obtain ⟨b,hy⟩ := WithBot.ne_bot_iff_exists.mp r
  change ↑a = Z.name x at hx
  change ↑b = Z.name y at hy
  rw [← hx,← hy,WithBot.coe_lt_coe,WithBot.coe_le_coe]
  have q := R5WRebase.named_key R X.read ((label_iff R).mp ((nm _).symm.trans hx.symm))
    ((label_iff R).mp ((nm _).symm.trans hy.symm))
  exact q

include run ev keep issue
theorem actual_pair (hx : Mother H q x) (hy : Mother H q y) :
    ∃ f h b, Common R x y a f h b ∧
      (X.k.value x (R5WKeys.lengthAt R H x) < X.k.value y (R5WKeys.lengthAt R H y) ↔
        R5WRebase.BodyLT R decoder (address R H x) f (address R H y) h b) := by
  have under' (z) (h : Mother H q z) : R5WRebase.Under R z a := by
    exact R5WRebase.under R ((Plan.request run.run _ _).mp keep).1 (X.receive run keep issue h).2.2
  obtain ⟨f,h,b,w⟩ := R5WRebase.common R X.names (X.append ev) (under' x hx) (under' y hy)
  have l := X.covered run (X.receive run keep issue hx).1
  have r := X.covered run (X.receive run keep issue hy).1
  exact ⟨f,h,b,w,(w.columns R ev.colors l r X.ord).terminal R X.complete X.read le_rfl le_rfl⟩

include cmp price

theorem closedAt (x) (h : Mother H q x) (j) (l : j < lenAt R H x)
    (eq : (X.T W X.startCut).name (kid R H a x j) = ⊥) :
    ∃ z, loc R z = scope R H x j ∧ kid R H a x j = numeral H z ∧ InPool R d z := by
  have sight := X.point run a (X.receive run keep issue h) ((Plan.request run.run _ _).mp keep).1 l
  rcases X.paid run ev cmp price keep issue h l with ⟨_,k,t,_⟩|⟨_,_,_,_,s,_⟩|⟨s,_⟩
  · exact ⟨_,sight.2.1,k,t⟩
  · exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim
  exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim

theorem actual_price (hx : Mother H q x) (hy : Mother H q y) {i j f h b : Num V}
    (hi : i < count R (address R H x)) (hj : j < count R (address R H y))
    (v : Open R decoder (X.T W X.startCut) (markHigh R H) (scope R H x i) f (scope R H y j) h b (kid R H a x i) (kid R H a y j)) :
    R5WRebase.Price R decoder (X.T W X.startCut) (R5WBlocks.pool R d H key r) (X.T W X.startCut).name (markHigh R H)
      (scope R H x i) f (scope R H y j) h b (kid R H a x i) (kid R H a y j) := by
  refine ⟨?_,v,fun l r _ => X.named (W := W) _ _ l r⟩
  intro l r
  obtain ⟨s,p,u,k⟩ := X.closedAt run ev cmp price keep issue _ hx _ hi l
  obtain ⟨t,q,w,m⟩ := X.closedAt run ev cmp price keep issue _ hy _ hj r
  rw [← p,← q,u,w]; exact (cmp s t k m).symm

theorem exitAt : X.Exit key r W a q := by
  refine ⟨fun _ h _ l => X.outputUnique run keep issue h l,?_,?_⟩
  · have child := X.openRows run ev keep issue
    refine R5WRebase.Prices.reads R (a := a) ⟨?_,?_,?_⟩ ev.decode
      (fun _ h => X.covered run (X.receive run keep issue h).1)
    · intro x h i l
      have p := X.point run a (X.receive run keep issue h) ((Plan.request run.run _ _).mp keep).1 l
      rw [← p.2.1];exact p.1
    · intro x hx i j hi hj
      obtain ⟨f,l,t,w⟩ := R5WRebase.identity R X.names (X.append ev) (address R H x)
      exact ⟨f,_,l,t,X.actual_price run ev cmp price keep issue hx hx hi hj (child.self x hx i j hi hj f w)⟩
    intro x y hx hy
    obtain ⟨f,h,b,w,l⟩ := X.actual_pair run ev keep issue hx hy
    exact ⟨f,h,b,w.left,w.right,l.mp,fun i hi hj =>
      ⟨X.actual_price run ev cmp price keep issue hx hy hi hj (child.pair _ _ hx hy i hi hj _ _ _ w),
       X.actual_price run ev cmp price keep issue hy hx hj hi (child.pair _ _ hy hx i hj hi _ _ _ w.symm)⟩⟩
  intro x h i l
  rcases X.paid run ev cmp price keep issue h l with ⟨tag,k,t,hit⟩|other
  · exact .inl ⟨tag,_,k,t,hit⟩
  exact .inr other
end Input
end
end R5ZHZYScan
