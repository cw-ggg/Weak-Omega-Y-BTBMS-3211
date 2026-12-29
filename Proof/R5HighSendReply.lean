import R5HighSendPanel

/-! 将物理回复路与两个不同层的残块对齐，再以完整重标键比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WBranches R5WFreeze R5WHistory R5WCode R5KProgram
open R5WCrossStep (Below depth)
open R5WChanges (Copy lookup used query count Boundary Diff)
open R5WReselectSend (Record Check Bill Scan)
open R5WRender (entire originAt)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {u : Num V → Old V} {L : Old V → Prop} {n : ℕ} {D : Decoder n}
  {x y f h : Old V} {z w s t v i j k r : Num V}
open R5WKeys (lengthAt suffix cell Parts TextOrder Complete)
variable {E A B K : Type} [LinearOrder E] [LinearOrder A] [LinearOrder B] [LinearOrder K]
  {X : Facts R H D u L} {T : E → Fibre H (WithBot K) (O H)}
  {p : Parts H A B} {cut : E → Old V → Num V} {g e : E}
namespace Panel
variable (M : Panel X p T cut) (pay : Pulse R D p T cut) (adj : Adjacent g e)
include M
theorem readAnswer (m : (T e).member y) (v : L y) (load : Load R H y w f)
    (cp : Copy R H x y (phys R w)) (ans : Answer R (head R w) (cut e y) j) :
    used R H x j ∧ R5WChanges.lookup R H x j = (T e).name y ∧ ∀ i, j = R.S i → i < phys R w := by
  rw [M.name]
  by_cases lt : cut e y < len R (head R w)
  · obtain ⟨a,c⟩ := M.consult m v (by rwa [lengthAt,address_eq R load])
    have labelEq := (R5WFreeze.label_iff R).mpr c
    obtain ⟨_,_,lr,i,pr,slot⟩ := c
    obtain ⟨rfl,rfl⟩ := Load.unique R load lr
    obtain rfl := (ans.parent _).mpr pr
    have l := (load.1 _ _ slot).1
    have u := (cp _ l _).mp ((Load.slot R load).mpr slot)
    exact ⟨.inr ⟨_,_,rfl,u⟩,(R5WChanges.here R u).trans labelEq.symm,fun _ eq => R.succ_injective eq ▸ l⟩
  obtain rfl := (ans.resolve_left fun a => lt a.1).2
  rw [R5WChanges.none]
  refine ⟨.inl rfl,?_,fun i t => ((R5WBlocks.zero_le R i).not_gt ((R5WBlocks.next R).mp t.ge)).elim⟩
  rcases R5WFreeze.support R y (cut e y) (H := H) with eq|⟨_,_,_,eq⟩
  · exact eq.symm
  obtain ⟨_,_,r,_,a,_⟩ := (R5WFreeze.label_iff R).mp eq
  exact (lt ((Load.unique R r load).1 ▸ a.1)).elim

variable (a : Frame X (i := i) z s v) (mx : (T e).member x) (load : Load R H x z f)
    (l : cut g x < len R (get R s (phys R z))) (ne : cut g x ≠ cut e x)
include pay adj a mx load l ne

theorem cursor (b : Frame X (i := j) w t r) (my : (T e).member y) (ld : Load R H y w h)
    (down : Below R w z) (cp : Copy R H x y (phys R w)) :
    cut e y = R5WChanges.count R s (phys R z) (cut g x) (phys R w) := by
  have lt := R5WCrossStep.Below.lt R down
  have sw := a.lines _ (.inr down)
  have sz := a.lines _ (.inl rfl)
  obtain ⟨ok,laws,_,rules,boundary,_⟩ := R5WLinkPrices.checked_layers R X.names X.history.finalCheck X.old X.fall
  have eq (p) : p < cut e y ↔ p < R5WChanges.count R s (phys R z) (cut g x) (phys R w) := by
    by_cases valid : p < len R (get R s (phys R w))
    case neg =>
      have cut := (Boundary.read R (boundary i) a.listed a.bound l lt).1.1
      refine iff_of_false (fun q => valid ?_) (fun h => valid (h.trans_le cut))
      have bnd := q.trans_le (M.bound _ _ my (M.first _ _ adj.1 _ my))
      rw [sw];rwa [lengthAt,address_eq R ld] at bnd
    have law := (a.bill b down l R.zero p).1 valid
    have lo : p < lengthAt R H y := by rw [lengthAt,address_eq R ld,← sw];exact valid
    have hi : (cut g x) < lengthAt R H x := by rw [lengthAt,address_eq R load,← sz];exact l
    have le : originAt R H y ≤ originAt R H x := by
      rw [originAt,originAt,address_eq R load,address_eq R ld];exact lt.le
    have copy : Copy R H x y (originAt R H y) := by rwa [originAt,address_eq R ld]
    have cross := R5WLinkPrices.cross (X.ordered (M.first _ _ adj.1 _ mx)) ok.sound laws M.top rules
      (a.support (M.first _ _ adj.1 _ mx) load) (b.support (M.first _ _ adj.1 _ my) ld) le copy hi lo
    simp only [R5WLinkPrices.origin,R5WPrices.col,address_eq R load,address_eq R ld] at cross
    refine ((pay _ _ adj _ mx ne).2 _ my _ lo).2.trans ?_
    rw [R5WLinkPrices.Law,sz,sw,cross] at law
    exact law.symm
  exact le_antisymm (le_of_not_gt fun h => ((eq _).mp h).false)
    (le_of_not_gt fun h => ((eq _).mpr h).false)

theorem aligned (p : Num V) (y : Old V) (lt : p < phys R z) (rec : Record R H x z p y)
    (my : (T e).member y) :
    let out := reply R (R5WChanges.query R s (phys R z) (cut g x)) p
    used R H x out ∧ R5WChanges.lookup R H x out = (T e).name y ∧ ∀ j, out = R.S j → j < p := by
  obtain ⟨_,_,_,_,boundary,_⟩ := R5WLinkPrices.checked_layers R X.names X.history.finalCheck X.old X.fall
  have ans := (Boundary.read R (boundary i) a.listed a.bound l lt).2
  obtain ⟨w,h,ld,down,rfl,cp⟩ := rec
  obtain ⟨_,_,_,b⟩ := frame X (M.first _ _ adj.1 _ my) ld
  rw [← M.cursor pay adj a mx load l ne b my ld down cp,a.lines _ (.inr down)] at ans
  exact M.readAnswer my (M.first _ _ adj.1 _ my) ld cp ans

/-- 同出口按整块和全深度重量作两个严格比较。 -/
theorem strict {p b : Num V} (par : Parent R (get R s (phys R z)) (cut g x) b)
    (path : Reaches R (R5WChanges.query R s (phys R z) (cut g x)) b p)
    (ans : Answer R (get R s (phys R z)) (R.S (cut g x)) (reply R (R5WChanges.query R s (phys R z) (cut g x)) p))
    (rec : Record R H x z p y) (my : (T e).member y) :
    (T e).key x < (T e).key y ∧ (T e).size x < (T e).size y := by
  obtain ⟨w,h,ld,down,rfl,cp⟩ := rec
  constructor
  case right =>
    obtain ⟨_,_,_,b⟩ := frame X (M.first _ _ adj.1 _ my) ld
    have phy : R5WInternal.Physical R n (R.left w) := by rw [b.src];exact (X.src.marked _).2.1
    rw [M.size,M.size,address_eq R load,address_eq R ld]
    exact R5WPool.cast_order R X.names (R5WCrossSize.below R phy down)
  obtain ⟨_,t,_,b⟩ := frame X (M.first _ _ adj.1 _ my) ld
  have eq := M.cursor pay adj a mx load l ne b my ld down cp
  have cmp := (a.bill b down l _ R.zero).2 par path ans
  rw [← eq] at cmp
  obtain ⟨_,_,laws,sound,_,shifts,_⟩ := R5WTapes.checked X.names X.history X.old X.fall X.src.marked
  have ordered := X.ordered (M.first _ _ adj.1 _ mx)
  obtain ⟨vx,lx⟩ := a.residual (M.first _ _ adj.1 _ mx) load (M.lowerAt mx (M.first _ _ adj.1 _ mx) load)
  have next := M.changed pay adj mx ne
  rw [next] at vx lx
  obtain ⟨vy,ly⟩ := b.residual (M.first _ _ adj.1 _ my) ld (M.lowerAt my (M.first _ _ adj.1 _ my) ld)
  have left := R5WRender.image laws sound load (x := x) (fun _ _ _ => Iff.rfl) vx lx
    (R5WRender.self_raised R _ _) a.cap ordered M.scale X.names
  let c := entire R t (phys R w) (cut e y)
  let q := R5WRender.liftTo R (phys R w) (phys R z) c
  have mov : R5WRender.Raised R (originAt R H y) (originAt R H x) c q := by
    rw [originAt,originAt,address_eq R load,address_eq R ld]
    exact shifts _ _ c (R5WCrossStep.Below.lt R down).le
  have right := R5WRender.image laws sound ld (by rw [originAt,address_eq R ld];exact cp) vy ly mov
    b.cap ordered M.scale X.names
  have c₁ := (laws (R5WChanges.child R s (phys R z) (cut g x)) q R.zero).2.1
  have c₂ := (laws q q R.zero).2.1
  rw [M.key,M.key,next,← left.2,← right.2]
  exact (R5WRender.code laws sound ordered M.scale X.names).compare D X.names ordered left.1 right.1 c₁ c₂
    ((core_pair R D c₁ c₂).mp cmp)

#print axioms cursor
#print axioms strict
end Panel
end
end R5HighSend
