import R5HighReadbackScale
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V K)


variable {q : Old V} (posA : zero H < a)
  (moms : ∀ x, Mother H q x → (M.slice keys).selected x ∧ (M.slice keys).short a x)
  (issue : Issued H a q) (domG : Graph.OnDomain (part V) q (NatPlus.wObj H))

open R5WRebase R5WRead
open R5WKeys (Complete TextOrder Parts lengthAt)
variable {I T L : Type} [LinearOrder I] [LinearOrder T] [LinearOrder L]
  {ord : TextOrder R H I} {p : Parts H I T}
  (parts : Complete R ord p) (reads : R5WKeys.Reads R p keys) (app : Append R) (colours : Colours R A d)
  (last : Fibre H K (O H)) (done' : ∀ x, Mother H q x → last.key x = keys.value x (lengthAt R H x))
include moms
theorem retained (hx : Mother H q x) : Covered R d (address R H x) := by
  have pick := (moms x hx).1
  obtain ⟨z,_,l⟩ := (stock M keys).loaded pick
  obtain ⟨v,i,s,_,ls,att,_⟩ := layer_of M keys pick l
  rw [address_eq R l];exact ⟨v.2.1,i,nonzero M.src M.fall i,s,ls,att⟩

include parts reads app colours done' posA

/-- 同一签发下构造两母共同表。只在已读至实长的记录上使用末切键。 -/
theorem actual_pair (hx : Mother H q x) (hy : Mother H q y) :
    ∃ f h b, Common R x y a f h b ∧
      (last.key x < last.key y ↔
        BodyLT R A (address R H x) f (address R H y) h b) := by
  have under' (z) (h : Mother H q z) : R5WRebase.Under R z a := by
    apply R5WRebase.under R posA
    exact (moms _ h).2.2
  obtain ⟨f,h,b,w⟩ := common R M.names app (under' x hx) (under' y hy)
  have l := retained M keys moms hx
  have r := retained M keys moms hy
  refine ⟨f,h,b,w,?_⟩
  rw [done' x hx,done' y hy]
  exact (w.columns R colours l r ord).terminal R parts reads le_rfl le_rfl

omit moms posA parts reads app colours done'

variable {kid : Old V → Num V → Old V} {flag : Old V → Bool} {key : Old V → L} {rank : Ranking H}

include reads in
theorem named (x y : Old V) (l : (M.raw keys).name x ≠ ⊥)
    (r : (M.raw keys).name y ≠ ⊥) :
    let Z := (M.raw keys)
    (Z.name x < Z.name y → Z.key x < Z.key y) ∧ (Z.key x < Z.key y → Z.name x ≤ Z.name y) := by
  intro Z
  have nm (x) : Z.name x = label R H x (M.cut x) := by
    rfl
  obtain ⟨a,hx⟩ := WithBot.ne_bot_iff_exists.mp l
  obtain ⟨b,hy⟩ := WithBot.ne_bot_iff_exists.mp r
  change ↑a = Z.name x at hx
  change ↑b = Z.name y at hy
  rw [← hx,← hy,WithBot.coe_lt_coe,WithBot.coe_le_coe]
  have q := named_key R reads ((label_iff R).mp ((nm _).symm.trans hx.symm))
    ((label_iff R).mp ((nm _).symm.trans hy.symm))
  exact q

variable (cmp : Compares H R A d key)
  (point : ∀ x, Mother H q x → ∀ i < count R (address R H x),
    Point R a (M.raw keys).name flag (scope R H x i) (kid x i))
  (closed : ∀ x, Mother H q x → ∀ i < count R (address R H x),
    (M.raw keys).name (kid x i) = ⊥ → closedAt R H d (scope R H x i) (kid x i))
  (self : ∀ x, Mother H q x → ∀ i j, i < count R (address R H x) → j < count R (address R H x) →
    ∀ f, SelfTable R H x f → Open R A (M.raw keys) flag (scope R H x i) f (scope R H x j) f
      (limit R H x) (kid x i) (kid x j))
  (pair : ∀ x y, Mother H q x → Mother H q y → ∀ i, i < count R (address R H x) → i < count R (address R H y) →
    ∀ f h b, Common R x y a f h b → Open R A (M.raw keys) flag (scope R H x i) f (scope R H y i) h
      b (kid x i) (kid y i))

include reads cmp closed in
theorem actual_price (hx : Mother H q x) (hy : Mother H q y) {i j f h b : Num V}
    (hi : i < count R (address R H x)) (hj : j < count R (address R H y))
    (v : Open R A (M.raw keys) flag (scope R H x i) f (scope R H y j) h b (kid x i) (kid y j)) :
    Price R A (M.raw keys) (R5WBlocks.pool R d H key rank) (M.raw keys).name flag
      (scope R H x i) f (scope R H y j) h b (kid x i) (kid y j) := by
  refine ⟨?_,v,fun l r _ => named M keys reads _ _ l r⟩
  intro l r
  obtain ⟨s,p,u,k⟩ := closed _ hx _ hi l
  obtain ⟨t,q,w,m⟩ := closed _ hy _ hj r
  rw [← p,← q,u,w]; exact (cmp s t k m).symm

include moms posA parts reads app colours done' cmp point closed self pair

theorem actual_reads (dec : Decodes R A d) :
    R5WRebase.Reads R A (address R H) (Mother H q)
      (fun r j => letter (M.raw keys) (R5WBlocks.pool R d H key rank) (M.raw keys).name flag (kid r j))
      last.key := by
  refine Prices.reads R (a := a) ⟨point,?_,?_⟩ dec (fun _ => retained M keys moms)
  · intro x hx i j hi hj
    obtain ⟨f,l,t,w⟩ := identity R M.names app (address R H x)
    exact ⟨f,_,l,t,actual_price M keys reads cmp closed hx hx hi hj (self x hx i j hi hj f w)⟩
  intro x y hx hy
  obtain ⟨f,h,b,w,l⟩ := actual_pair M keys posA moms parts reads app colours last done' hx hy
  exact ⟨f,h,b,w.left,w.right,l.mp,fun i hi hj =>
    ⟨actual_price M keys reads cmp closed hx hy hi hj (pair _ _ hx hy i hi hj _ _ _ w),
      actual_price M keys reads cmp closed hy hx hj hi (pair _ _ hy hx i hj hi _ _ _ w.symm)⟩⟩

end
end R5HighReadback
