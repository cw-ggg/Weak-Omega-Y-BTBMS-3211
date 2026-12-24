import R5WReselectBodySight
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WReselectBody
open R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WCode R5WInternal R5WPool R5WBranches R5WFreeze R5WRead
open R5WKeys (Complete TextOrder Parts lengthAt)
noncomputable section
variable {U X K A T L : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder A] [LinearOrder T] [LinearOrder L]
  {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y q : Old V} {a : O H} {m : Nat} {E : Decoder m} {d : Num V → Num V}
  {ord : TextOrder R H A} {p : Parts H A T} {e : R5WChart.Event P}

variable (matchF : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R E d) (pool : ∀ j, R5WBlocks.member H R d (u j))
  (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (keep : F.kept (view V g) a e) (issue : Issued H a q)
  (parts : Complete R ord p) (reads : R5WKeys.Reads R p keys) (app : Append R) (colours : Colours R E d)
  (done' : ∀ x, Mother H q x → lengthAt R H x ≤ B.cut e x)

include matchF in
theorem actual_key (g : U) (e : R5WChart.Event P) (x : Old V) :
    (F.actual (view V g) e).key x = keys.value x (B.cut e x) := by
  change (F.raw e).key x = _
  rw [matchF.table];rfl

include matchF first run src pool fall keep issue

theorem retained (hx : Mother H q x) : Covered R d (address R H x) := by
  have pick := (R5WTerminal.receive run keep issue hx).1
  obtain ⟨z,_,l⟩ := R5WCrossStep.loaded matchF first (R5WChanges.present run pick)
  obtain ⟨v,i,s,_,ls,att,_⟩ := R5WCrossStep.layer_of matchF first run src pool pick l
  rw [address_eq R l];exact ⟨v.2.1,i,nonzero src fall i,s,ls,att⟩

include parts reads app colours done'

/-- 同一签发下构造两母共同表。只在已读至实长的记录上使用末切键。 -/
theorem actual_pair (hx : Mother H q x) (hy : Mother H q y) :
    ∃ f h b, Common R x y a f h b ∧
      ((F.actual (view V g) e).key x < (F.actual (view V g) e).key y ↔
        BodyLT R E (address R H x) f (address R H y) h b) := by
  have under' (z) (h : Mother H q z) : R5WRebase.Under R z a := by
    apply R5WRebase.under R ((F.request run _ _).mp keep).1
    have u := (R5WChanges.enrolled run keep ⟨q,issue,h⟩).2.2
    rw [matchF.slots] at u;exact u
  obtain ⟨f,h,b,w⟩ := common R names app (under' x hx) (under' y hy)
  have l := retained matchF first run src pool fall keep issue hx
  have r := retained matchF first run src pool fall keep issue hy
  refine ⟨f,h,b,w,?_⟩
  rw [actual_key matchF,actual_key matchF]
  exact (w.columns R colours l r ord).terminal R parts reads (done' _ hx) (done' _ hy)

omit matchF first run src pool fall keep issue parts reads app colours done'

variable {kid : Old V → Num V → Old V} {flag : Old V → Bool} {key : Old V → L} {rank : Ranking H}

include matchF reads in
theorem named (g : U) (x y : Old V) (l : (F.actual (view V g) F.first).name x ≠ ⊥)
    (r : (F.actual (view V g) F.first).name y ≠ ⊥) :
    let Z := F.actual (view V g) F.first
    (Z.name x < Z.name y → Z.key x < Z.key y) ∧ (Z.key x < Z.key y → Z.name x ≤ Z.name y) := by
  intro Z
  have nm (x) : Z.name x = label R H x (B.cut F.first x) := by
    change (F.raw _).name _ = _;rw [matchF.table];rfl
  obtain ⟨a,hx⟩ := WithBot.ne_bot_iff_exists.mp l
  obtain ⟨b,hy⟩ := WithBot.ne_bot_iff_exists.mp r
  change ↑a = Z.name x at hx
  change ↑b = Z.name y at hy
  rw [← hx,← hy,WithBot.coe_lt_coe,WithBot.coe_le_coe]
  have q := named_key R reads ((label_iff R).mp ((nm _).symm.trans hx.symm))
    ((label_iff R).mp ((nm _).symm.trans hy.symm))
  unfold Z;rw [actual_key matchF,actual_key matchF];exact q

variable (cmp : Compares H R E d key)
  (point : ∀ x, Mother H q x → ∀ i < count R (address R H x),
    Point R a (firstAt F g).name flag (scope R H x i) (kid x i))
  (closed : ∀ x, Mother H q x → ∀ i < count R (address R H x),
    (firstAt F g).name (kid x i) = ⊥ → closedAt R H d (scope R H x i) (kid x i))
  (self : ∀ x, Mother H q x → ∀ i j, i < count R (address R H x) → j < count R (address R H x) →
    ∀ f, SelfTable R H x f → Open R E (firstAt F g) flag (scope R H x i) f (scope R H x j) f
      (limit R H x) (kid x i) (kid x j))
  (pair : ∀ x y, Mother H q x → Mother H q y → ∀ i, i < count R (address R H x) → i < count R (address R H y) →
    ∀ f h b, Common R x y a f h b → Open R E (firstAt F g) flag (scope R H x i) f (scope R H y i) h
      b (kid x i) (kid y i))

include matchF reads cmp closed in
theorem actual_price (hx : Mother H q x) (hy : Mother H q y) {i j f h b : Num V}
    (hi : i < count R (address R H x)) (hj : j < count R (address R H y))
    (v : Open R E (firstAt F g) flag (scope R H x i) f (scope R H y j) h b (kid x i) (kid y j)) :
    Price R E (firstAt F g) (R5WBlocks.pool R d H key rank) (firstAt F g).name flag
      (scope R H x i) f (scope R H y j) h b (kid x i) (kid y j) := by
  refine ⟨?_,v,fun l r _ => named matchF reads g _ _ l r⟩
  intro l r
  obtain ⟨s,p,u,k⟩ := closed _ hx _ hi l
  obtain ⟨t,q,w,m⟩ := closed _ hy _ hj r
  rw [← p,← q,u,w]; exact (cmp s t k m).symm

include matchF first run src pool fall keep issue parts reads app colours done' cmp point closed self pair

theorem actual_reads (dec : Decodes R E d) :
    R5WRebase.Reads R E (address R H) (Mother H q)
      (fun r j => letter (firstAt F g) (R5WBlocks.pool R d H key rank) (firstAt F g).name flag (kid r j))
      (F.actual (view V g) e).key := by
  refine Prices.reads R (a := a) ⟨point,?_,?_⟩ dec (fun _ => retained matchF first run src pool fall keep issue)
  · intro x hx i j hi hj
    obtain ⟨f,l,t,w⟩ := identity R names app (address R H x)
    exact ⟨f,_,l,t,actual_price matchF reads cmp closed hx hx hi hj (self x hx i j hi hj f w)⟩
  intro x y hx hy
  obtain ⟨f,h,b,w,l⟩ := actual_pair matchF first run src pool fall keep issue parts reads app colours done' hx hy
  exact ⟨f,h,b,w.left,w.right,l.mp,fun i hi hj =>
    ⟨actual_price matchF reads cmp closed hx hy hi hj (pair _ _ hx hy i hi hj _ _ _ w),
      actual_price matchF reads cmp closed hy hx hj hi (pair _ _ hy hx i hj hi _ _ _ w.symm)⟩⟩
end
end R5WReselectBody
