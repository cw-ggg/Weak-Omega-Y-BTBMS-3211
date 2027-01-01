import R5ZHZYScanLedger
import R5ZHZYScanSend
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
open R5WHistory (Answer Parent Listed reply Attached)
open R5WChanges (Copy used query OnRoute)
open R5WReselectSend (Record)
variable (X : Input H R d u m b) {W : X.E → Row H} (v : X.Done W) (w : X.Columns W)
  {x y f : Old V} {z j : Num V}

/-- 只对新池中的旧记录比较实际游标及查询的回复。 -/
def Links (W : X.E → Row H) := ∀ i e, Adjacent i e → ∀ x, (W i).take x →
  ∀ z f, Load R H x z f → ∀ j s, R.left z = d j →
  Listed R (d j) (R5WBranches.base R z) s →
  Attached R s (R5WBranches.base R z) (word R z) s →
  let k := X.cursor i x
  due X.code x k = e → X.cursor e x = R.S k →
  ∀ p, Parent R (get R s (phys R z)) k p →
  ∀ l y, l < phys R z → Record R H x z l y → (X.T W e).member y →
  let ask := query R s (phys R z) k
  let result := reply R ask l
  Answer R (head R (address R H y)) (X.cursor e y) result ∧
    (OnRoute R ask (phys R z) p result l → Answer R (get R s (phys R z)) (R.S k) result →
      (X.T W e).key x < (X.T W e).key y)

include v w
theorem readAnswer {e : X.E} (m : (X.retained W e).member y) (load : Load R H y z f)
    (cp : Copy R H x y (phys R z)) (ans : Answer R (head R z) (X.cursor e y) j) :
    used R H x j ∧ R5WChanges.lookup R H x j = (X.T W e).name y ∧ ∀ i, j = R.S i → i < phys R z := by
  by_cases lt : X.cursor e y < len R (head R z)
  · have real : (X.panel v w).cell y (X.cursor e y) ≠ ⊥ := by
      apply (R5WKeys.live R X.P.height y (X.cursor e y) (H := H)).mpr
      rwa [R5WKeys.lengthAt,address_eq R load]
    obtain ⟨p,t⟩ := WithBot.ne_bot_iff_exists.mp real
    have labelEq : (X.retained W e).name y = ↑(ofLex p).1 := by
      rw [(X.panel v w).name _ _ m,← t];rfl
    have q : R5WFreeze.label R H y (X.cursor e y) = ↑(ofLex p).1 := labelEq
    obtain ⟨_,_,lr,i,pr,slot⟩ := (R5WFreeze.label_iff R).mp q
    obtain ⟨rfl,rfl⟩ := Load.unique R load lr
    obtain rfl := (ans.parent _).mpr pr
    have l := (load.1 _ _ slot).1
    have u := (cp _ l _).mp ((Load.slot R load).mpr slot)
    exact ⟨.inr ⟨_,_,rfl,u⟩,(R5WChanges.here R u).trans labelEq.symm,fun _ eq => R.succ_injective eq ▸ l⟩
  obtain rfl := (ans.resolve_left fun a => lt a.1).2
  rw [R5WChanges.none]
  refine ⟨.inl rfl,?_,fun i t => ((R5WBlocks.zero_le R i).not_gt ((R5WBlocks.next R).mp t.ge)).elim⟩
  rcases R5WFreeze.support R y (X.cursor e y) (H := H) with eq|⟨_,_,_,eq⟩
  · exact eq.symm
  obtain ⟨_,_,r,_,a,_⟩ := (R5WFreeze.label_iff R).mp eq
  exact (lt ((Load.unique R r load).1 ▸ a.1)).elim

theorem route (link : X.Links W) {i e : X.E} (adj : Adjacent i e) (pick : (W i).take x)
    {a : O H} (was : (X.T W i).name x = ↑a) (drop : (X.T W e).name x < ↑a) :
    Nonempty (X.Route W e x a) := by
  have mx := X.restrict adj x (Plan.survives v.run adj pick)
  change label R H x (X.cursor i x) = ↑a at was
  have ne : X.cursor i x ≠ X.cursor e x := by
    intro eq
    rw [eq] at was
    exact drop.ne was
  obtain ⟨_,due,_,next⟩ := (X.panel v w).changed adj x ne
  obtain ⟨z,f,load,p,par,slot⟩ := (R5WFreeze.label_iff R).mp was
  obtain ⟨val,j,s,eq,ls,att,lines⟩ := X.layer_of v mx.2 load
  have bound : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ val.2.1
  obtain ⟨y,h⟩ : ∃ y, Answer R (head R z) (X.cursor e x) y := by
    by_cases l : X.cursor e x < len R (head R z)
    · exact ⟨_,.inl ⟨l,rfl⟩⟩
    exact ⟨_,.inr ⟨l,rfl⟩⟩
  obtain ⟨us,now,_⟩ := X.readAnswer v w mx load (x := x) (fun _ _ _ => Iff.rfl) h
  rw [← lines _ (.inl rfl)] at par h
  change X.cursor e x = R.S (X.cursor i x) at next
  rw [next] at h
  have facts := link i e adj x pick z f load j s eq ls att due next p par
  refine ⟨⟨j,s,_,_,_,p,y,ls,bound,base_le R _ _,par,h,X.ledger v mx.2 load,
    .inr ⟨_,_,rfl,⟨_,_,load,slot⟩⟩,us,R5WChanges.here R ⟨_,_,load,slot⟩,now,?_,?_⟩⟩
  · intro l q lt r m
    have ans := (facts l q lt r m).1
    obtain ⟨t,g,ld,_,rfl,cp⟩ := r
    rw [address_eq R ld] at ans
    exact X.readAnswer v w (X.restrict adj _ m) ld cp ans
  intro l q path r m exit
  refine ⟨(facts l q path.1 r m).2 (exit.symm ▸ path) (exit.symm ▸ h),?_⟩
  obtain ⟨t,g,ld,down,_⟩ := r
  obtain ⟨_,j,_,eq,_⟩ := X.layer_of v (X.restrict adj _ m).2 ld
  have phy : R5WInternal.Physical R 1 (R.left t) := eq.symm ▸ (X.src.marked j).2.1
  change X.cost.size x < X.cost.size q
  rw [cost,R5WCrossSize.rank_at R X.names X.p load,R5WCrossSize.rank_at R X.names X.p ld]
  exact R5WPool.cast_order R X.names (R5WCrossSize.below R phy down)
end Input
end
end R5ZHZYScan
