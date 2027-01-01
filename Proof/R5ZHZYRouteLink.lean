import R5ZHZYRouteKey
/-! 实际占用决定带路径的栈。在此栈上逐条读回复，再装配发送路线。 -/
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
variable (ev : Evidence R H d) (cols : X.Columns W)
include run ev cols
/-- 一次真实栈移动，从同一条账单读出游标回复及命中后的严降。 -/
theorem linkAt {e : X.E} (a : Site X (i := i) z s v)
    (mx : (X.retained W e).member x) (load : Load R H x z f)
    (du : due X.code x k = e) (next : X.cursor e x = R.S k)
    {p l : Num V} (par : Parent R (get R s (phys R z)) k p)
    (lt : l < phys R z) (rec : Record R H x z l y) (my : (X.retained W e).member y) :
    let ask := query R s (phys R z) k
    let result := reply R ask l
    Answer R (head R (address R H y)) (X.cursor e y) result ∧
      (OnRoute R ask (phys R z) p result l → Answer R (get R s (phys R z)) (R.S k) result →
        (X.T W e).key x < (X.T W e).key y) := by
  obtain ⟨w,h,ld,down,rfl,cp⟩ := rec
  obtain ⟨_,t,_,b⟩ := X.frameAt run my.2 ld
  have cut := X.count_eq run cols ev a mx load par.1 du next b my ld down cp
  constructor
  · have ans := (R5WChanges.Boundary.read R (ev.boundary i) a.listed a.bound par.1 lt).2
    rw [← cut,a.lines _ (.inr down)] at ans
    rw [address_eq R ld];exact ans
  intro path ans
  have cmp := (a.bill ev b down par.1 _ R.zero).2 par path.2.1 ans
  rw [← cut] at cmp
  change X.k.value x (X.cursor e x) < X.k.value y (X.cursor e y)
  rw [next]
  exact X.compareSites run ev a b (Plan.present run.run mx.2) (Plan.present run.run my.2) load ld down cp
    (X.ordered run mx.2) (next ▸ X.lowerAt run cols mx.2 load e) (X.lowerAt run cols my.2 ld e) cmp

/-- 在登记栈本身带有相应祖先路径的情形，恢复原先全称式。 -/
theorem linksOfStacks (matchStack : ∀ x, (W X.startCut).take x → ∀ z f, Load R H x z f →
    ∀ j s, R.left z = d j → Listed R (d j) (R5WBranches.base R z) s →
    Attached R s (R5WBranches.base R z) (word R z) s → ∃ v, Site X (i := j) z s v) : X.Links W := by
  intro i e adj x pick z f load j s src ls att k du next p par l y lt rec my
  have mx := X.restrict adj _ (Plan.survives run.run adj pick)
  obtain ⟨_,a⟩ := matchStack x mx.2 z f load j s src ls att
  exact X.linkAt run ev cols a mx load du next par lt rec (X.restrict adj _ my)

theorem actualRoute {i e : X.E} (adj : Adjacent i e) (pick : (W i).take x)
    {a : O H} (was : (X.T W i).name x = ↑a) (drop : (X.T W e).name x < ↑a) :
    Nonempty (X.Route W e x a) := by
  have mx := X.restrict adj x (Plan.survives run.run adj pick)
  change label R H x (X.cursor i x) = ↑a at was
  have ne : X.cursor i x ≠ X.cursor e x := by
    intro eq
    rw [eq] at was
    exact drop.ne was
  obtain ⟨_,due,_,next⟩ := (X.panel run cols).changed adj x ne
  obtain ⟨z,f,load,p,par,slot⟩ := (R5WFreeze.label_iff R).mp was
  obtain ⟨j,s,_,a₀⟩ := X.frameAt run mx.2 load
  have lines := a₀.lines
  obtain ⟨y,h⟩ : ∃ y, Answer R (head R z) (X.cursor e x) y := by
    by_cases l : X.cursor e x < len R (head R z)
    · exact ⟨_,.inl ⟨l,rfl⟩⟩
    exact ⟨_,.inr ⟨l,rfl⟩⟩
  obtain ⟨us,now,_⟩ := X.readAnswer run cols mx load (x := x) (fun _ _ _ => Iff.rfl) h
  rw [← lines _ (.inl rfl)] at par h
  change X.cursor e x = R.S (X.cursor i x) at next
  rw [next] at h
  have facts := fun l y lt r m => X.linkAt run ev cols a₀ mx load due next par (l := l) (y := y) lt r (X.restrict adj _ m)
  refine ⟨⟨j,s,_,_,_,p,y,a₀.listed,a₀.bound,base_le R _ _,par,h,X.ledger run mx.2 load,
    .inr ⟨_,_,rfl,⟨_,_,load,slot⟩⟩,us,R5WChanges.here R ⟨_,_,load,slot⟩,now,?_,?_⟩⟩
  · intro l q lt r m
    have ans := (facts l q lt r m).1
    obtain ⟨t,g,ld,_,rfl,cp⟩ := r
    rw [address_eq R ld] at ans
    exact X.readAnswer run cols (X.restrict adj _ m) ld cp ans
  intro l q path r m exit
  refine ⟨(facts l q path.1 r m).2 (exit.symm ▸ path) (exit.symm ▸ h),?_⟩
  obtain ⟨t,g,ld,down,_⟩ := r
  obtain ⟨_,j,_,eq,_⟩ := X.layer_of run (X.restrict adj _ m).2 ld
  have phy : R5WInternal.Physical R 1 (R.left t) := eq.symm ▸ (X.src.marked j).2.1
  change X.cost.size x < X.cost.size q
  rw [cost,R5WCrossSize.rank_at R X.names X.p load,R5WCrossSize.rank_at R X.names X.p ld]
  exact R5WPool.cast_order R X.names (R5WCrossSize.below R phy down)
end Input
end
end R5ZHZYScan
