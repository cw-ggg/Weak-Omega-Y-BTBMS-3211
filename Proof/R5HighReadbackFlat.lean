import R5HighReadbackRender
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
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V (WithBot K))


open R5WTapes (nonempty)
open R5WCrossStep (Flat)
open R5WChanges (same_step Copy Render child raised mother lookup used)
open R5WRender (originAt entire liftTo)
variable {I : Type} [LinearOrder I] {ord : R5WKeys.TextOrder R H I}

/-- 发送者与孩子同层时，保留其共同可见的全部前层日志，以首切残块比较。 -/
theorem flatKey
    {c : Num V → Num V} {Q : R5WHistory.Extra k} (book : R5WHistory.Book R H A (R5WTapes.checks A Q) d c)

    (scale : R5WRender.Scale R ord K) (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i)))
    {x y t h f : Old V} {v z w p : Num V}
    (sel : (M.slice keys).selected x) (ld : Load R H x v f) (chain : Chain H x t)
    (pick : (M.slice keys).selected t) (load : Load R H t z h) (live : Live M keys y) (ly : Load R H y w h)
    (step : Below R v w) (down : Below R z w) (flat : Flat R z w)
    (par : R5WHistory.Parent R (head R w) R.zero (phys R v)) (reply : Reply R (head R w) p)
    (rep : Reply R (head R z) p) (lo : p < phys R v) : (M.raw keys).key y < (M.raw keys).key t := by
  obtain ⟨_,_,laws,sound,seen,shifts,test,_⟩ := R5WTapes.checked M.names book M.old M.fall M.src.marked
  obtain ⟨_,_,_,_,more⟩ := R5WRebase.checked R M.names (R5WTapes.terminal book) M.old M.fall M.src.marked
  obtain ⟨_,i,_,eq',_⟩ := layer_of M keys pick load
  have srcEq := down.2.2.1.symm.trans eq'
  obtain ⟨s,ls,att,lines⟩ := R5WCrossStep.visible R (srcEq.symm ▸ M.src.inspect i) down.2.1
  rw [srcEq] at ls
  have zw := flat.2.2
  have small := R5WCrossStep.Below.lt R down
  have early := R5WCrossStep.Below.lt R step
  obtain ⟨bareW,second⟩ := reply.resolve_right fun u => lo.ne (first_eq R u.2 par)
  have wz := lines w (.inl rfl)
  have zz := lines z (.inr down)
  have hi : phys R w < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ down.2.1.2.1
  have parent : R5WHistory.Parent R (get R s (phys R w)) R.zero (phys R v) := by rw [wz];exact par
  let ask := R5WChanges.query R s (phys R w) R.zero
  have read (l) (lt : l < phys R w) (j) : R5WHistory.reply R ask l = R.S j ↔ Reply R (get R s l) j := by
    unfold ask;rw [R5WTerminal.bare_reply R (more i).1.2.2.2 ls hi parent.1 (by rw [wz];exact bareW) lt,
      ((M.src.simple i).simple ls hi).once lt.le,rep_iff]
  have reach := path M keys sel chain load ld step down ((more i).1.2.1.atRow ls hi parent)
    read (fun q e => lines _ (.inr e))
  have ans : R5WHistory.Answer R (get R s (phys R w)) R.one (R5WHistory.reply R ask (phys R z)) := by
    rw [wz,(read _ small _).mpr (by rw [zz];exact rep)]
    exact .inl ⟨second.1,second.2.symm⟩
  obtain ⟨_,lft,rgt,lt'⟩ := R5WChanges.Check.read R A (more i).1.2.2.1 ls hi (base_le R _ _) parent early
    small (by rw [← zw.2];exact base_le R _ _) reach ans
  have lt : Live M keys t := present pick
  have lz : R5WHistory.Listed R (d i) (R5WBranches.base R z) s := by rw [zw.2];exact ls
  have az : R5WHistory.Attached R s (R5WBranches.base R z) (word R z) s := by rw [zw.1,zw.2];exact att
  have eq : originAt R H y = phys R w := by rw [originAt,address_eq R ly]
  have e : originAt R H t = phys R z := by rw [originAt,address_eq R load]
  have copy : Copy R H y t (originAt R H t) := fun _ _ _ => (Load.slot R load).trans (Load.slot R ly).symm
  have strict : StrictMonoOn (lookup R H y) (used R H y) := by
    rintro i (rfl|⟨a,p,rfl,h⟩) j (rfl|⟨b,q,rfl,k⟩) l
    · exact (lt_irrefl _ l).elim
    · rw [R5WChanges.none,R5WChanges.here R k];exact WithBot.bot_lt_coe _
    · exact ((R5WBlocks.zero_le R _).not_gt l).elim
    rw [R5WChanges.here R h,R5WChanges.here R k,WithBot.coe_lt_coe]
    exact (stock M keys).slot_lt pick ((R5WBlocks.next R).mp ((R5WBlocks.lt_next R).mp l))
      ((Load.slot R load).mpr ((Load.slot R ly).mp h)) ((Load.slot R load).mpr ((Load.slot R ly).mp k))
  let c := R5WRender.code laws sound strict scale M.names
  have short (p) (v : p = z ∨ Below R p z) : get R s (phys R p) = head R p :=
    lines _ (.inr (v.elim (fun e => e.symm ▸ down) (fun h => R5WCrossStep.Below.trans R h down)))
  have ok := test s (phys R w) (phys R z) (by rw [wz];exact nonempty reply)
    (by rw [wz];exact bareW) (by rw [zz];exact nonempty rep)
  have me : mother R s (phys R w) R.zero (phys R z) = entire R s (phys R z) (R5WFreeze.start R z) := by
    unfold R5WChanges.mother entire R5WFreeze.start
    by_cases q : R.right (get R (head R z) R.zero) = R.zero
    · rw [if_pos q,ok.1 (by rw [zz];exact q)]
    rw [if_neg q,ok.2 (by rw [zz];exact q)]
  have ce : child R s (phys R w) R.zero = entire R s (phys R w) (R5WFreeze.start R w) := by
    rw [R5WFreeze.start,if_pos bareW];rfl
  have mov : R5WRender.Raised R (originAt R H t) (originAt R H y)
      (entire R s (phys R z) (R5WFreeze.start R z)) (raised R s (phys R w) R.zero (phys R z)) := by
    rw [e,eq,raised,me];exact shifts _ _ _ small.le
  obtain ⟨vy,qy⟩ := residual M keys seen down.2.1 lines live ly ls att le_rfl
  obtain ⟨vt,qt⟩ := residual M keys seen down.1 short lt load lz az le_rfl
  change keys.value y (firstIndex H _) < keys.value t (firstIndex H _)
  rw [init R M.names ly reply,init R M.names load rep,value,value]
  have left := R5WRender.reindex eq (R5WRender.image laws sound ly (x := y) (fun _ _ _ => Iff.rfl)
    vy qy (R5WRender.self_raised R _ _) (R5WReselectBody.cap M.src down.2.1 ls att) strict scale M.names)
  have right := R5WRender.reindex eq (R5WRender.image laws sound load copy vt qt mov
    (R5WReselectBody.cap M.src down.1 lz az) strict scale M.names)
  rw [← left.2,← right.2,← ce]
  exact Render.compare A (eq ▸ c : Render R H (WithBot K) y (phys R w)) M.names strict
    (by rw [ce];exact left.1) right.1 lft rgt lt'

end
end R5HighReadback
