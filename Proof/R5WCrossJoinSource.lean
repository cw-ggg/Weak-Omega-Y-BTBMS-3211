import R5WCrossSizeCell
import R5WLetterOrder
import R5WSlotsReview

/-! 旧请求照常运行。只在旁证中把同一签发源的实体格放入跨层原表。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WCrossJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra)
open R5WCrossStep (Below Valid)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x y t f h : Old V} {z w i j p q : Num V}
local notation "H₀" => M.toHeadData
local notation "ma" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))

abbrev oldPick := X.pre.picked (view V (execute M X.pre).choose) X.pre.first
abbrev aux (r : Ranking H₀) := R5WCrossStep.bareSetup R X.names X.ad X.k
  (R5WCrossSize.rank R X.names r) X.h X.F X.adm
abbrev expanded (r : Ranking H₀) := (aux X r).raw (aux X r).first
abbrev closed (r : Ranking H₀) := R5WBlocks.pool R X.d H₀ X.key r

theorem anchor_lt (ip : InPool R X.d p) (a : Anchor R p z) : Below R p z := by
  have vp := R5WCrossStep.valid_pool R X.src ip
  obtain ⟨v,e,b,_⟩ := Valid.move R vp a.2.1
  rw [a.2.2.1] at v e b
  exact ⟨vp,v,e,.inl ⟨b,a.1,a.2.2.2⟩⟩

theorem physical (pick : oldPick X x) (l : Load R H₀ x z f) :
    Valid R z ∧ R5WInternal.Physical R n (R.left z) := by
  obtain ⟨_,_,a,e,b,s⟩ := R5WLetterPay.source X pick l
  exact ⟨(anchor_lt X (rooted X.src X.pool e).1 b).2.1,by rw [s];exact (X.src.marked a).2.1⟩

/-- 从一个实际旧发送者回到该次签发的直接母亲。保留零名及正名两种来源。 -/
theorem live_step (live : R5WChanges.Live X.pre (execute M X.pre).choose t) :
    ∃ b r p q, (R5WCrossStep.origin R X.names X.ad).source b r ∧ Step R p q ∧
      R5WCrossStep.Step R p q ∧
      ((b = zero H₀ ∧ r = numeral H₀ p ∧ t = numeral H₀ q) ∨
        (zero H₀ < b ∧ ∃ g, Load R H₀ r p g ∧ pack H₀ b r q (put H₀ g (phys R p) b) = t)) := by
  obtain ⟨b,r,reg,p,q,st,c⟩ := R5WTerminal.readLive ma ph live
  have info : Valid R p ∧ ∃ a, R.left p = X.d a := by
    rcases c with ⟨rfl,rfl,_⟩|⟨pos,g,l,_⟩
    · obtain ⟨_,j,e⟩ := reg.1.resolve_right (fun h => lt_irrefl _ h.1)
      have ip := (rooted X.src X.pool e).1
      exact ⟨R5WCrossStep.valid_pool R X.src ip,ip.choose,ip.choose_spec.1⟩
    have pick := ((origin R X.names X.ad).chosen X.pre run₀ pos reg).1
    obtain ⟨_,_,a,_,_,s⟩ := R5WLetterPay.source X pick l
    exact ⟨(physical X pick l).1,a,s⟩
  obtain ⟨v,a,e⟩ := info
  have check : R5WHistory.Inspect R (R.left p) := e.symm ▸ X.src.inspect a
  obtain ⟨s,ls,att,_⟩ := R5WCrossStep.visible R check v
  exact ⟨b,r,p,q,reg.1,st,R5WCrossStep.lift_step R v (x := R.left p) ⟨s,ls,att⟩
    check (e.symm ▸ X.src.simple a) st,c⟩

theorem live_mem (r : Ranking H₀) (live : R5WChanges.Live X.pre (execute M X.pre).choose t) :
    (expanded X r).member t := by
  obtain ⟨b,s,p,q,src,_,step,c⟩ := live_step X live
  exact ⟨b,s,src,p,q,step,c⟩

open BoundedDef HullTriangle in
theorem prefix_below (pick : oldPick X x) (path : Chain H₀ x t) (s : Load R H₀ t q h)
    (l : Load R H₀ x z f) : q = z ∨ Below R q z := by
  let J := fun y => q = R5WFreeze.address R H₀ y ∨ Below R q (R5WFreeze.address R H₀ y)
  have d : Def V {old} J := by
    refine (address_read R X.names).bind (numbers H₀) (S := fun y => q = y.2 ∨ Below R q y.2) ?_
    have e := R5WFreeze.test_def R X.names ((Raw.PR.id.left.eq Raw.PR.id.right).or R5WCrossStep.below_pr)
      (z := fun _ => q) (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  rw [← address_eq R l]
  refine along ma ph run₀ d (fun _ => .inl (address_eq R s).symm) ?_ pick path
  intro b r v w a sel load st e
  have val := (physical X sel load).1
  obtain ⟨_,_,k,_,_,eq⟩ := R5WLetterPay.source X sel load
  have chk : R5WHistory.Inspect R (R.left v) := eq.symm ▸ X.src.inspect k
  obtain ⟨u,ls,att,_⟩ := R5WCrossStep.visible R chk val
  have step := R5WCrossStep.lift_step R val ⟨u,ls,att⟩ chk (eq.symm ▸ X.src.simple k) st
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (push_load R load st)]
  exact .inr (e.elim (fun u => u.symm ▸ step.1) (fun u => Below.trans R u step.1))

/-- 同一次旧签发产生的发送者和跨层回复。 -/
def Sender (y t : Old V) (w : Num V) :=
  oldPick X t ∧ ∃ b s p q h, (R5WCrossStep.origin R X.names X.ad).source b s ∧
    Step R p q ∧ R5WCrossStep.Step R p w ∧ Below R q w ∧
    R5WCrossStep.Child R H₀ b s t ∧ R5WCrossStep.Child R H₀ b s y ∧
    Load R H₀ t q h ∧ Load R H₀ y w h ∧ CopyAt H₀ t (numeral H₀ w) y

theorem inherited (pick : oldPick X x) (l : Load R H₀ x z f) (down : Below R z w)
    (reply : Reply R (head R w) i) (inh : Inherit R H₀ x (numeral H₀ i) (numeral H₀ w) y) :
    ∃ t, Chain H₀ x t ∧ Sender X y t w := by
  obtain ⟨t,path,r,atT,resp,copy⟩ := inh
  have sel := prefix_picked ma ph run₀ pick path
  obtain ⟨b,s,p,q,req,st,step,c⟩ := live_step X (R5WChanges.present run₀ sel)
  have ct : R5WCrossStep.Child R H₀ b s t := ⟨_,_,step,c⟩
  have load : ∃ h, Load R H₀ t q h := by
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,a,rfl⟩
    · exact ⟨_,zero_load R st⟩
    exact ⟨_,push_load R a st⟩
  obtain ⟨h,ld⟩ := load
  obtain rfl := (place ld).mp atT
  obtain rfl : i = phys R p := reply_unique R ((test_num (P := fun a k => Reply R (head R a) k)).mp resp) step.2
  have qw : Below R q w := (prefix_below X pick path ld l).elim
    (fun e => e.symm ▸ down) (fun e => Below.trans R e down)
  have nxt : R5WCrossStep.Step R p w := ⟨Below.trans R step.1 qw,reply⟩
  have ly := load_copy ld copy (Below.lt R qw) (fun _ e => reply_unique R step.2 e ▸ reply)
  refine ⟨t,path,sel,b,s,p,q,h,req,st,nxt,qw,ct,⟨p,w,nxt,?_⟩,ld,ly,copy⟩
  rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,g,a,rfl⟩
  · exact .inl ⟨rfl,rfl,copy_num.mp copy⟩
  exact .inr ⟨pos,g,a,(copy_pack.mp copy).symm⟩

variable {X}
theorem Sender.stored (s : Sender X y t w) (r : Ranking H₀) :
    let Z := expanded X r
    Z.member y ∧ Z.name y ≠ ⊥ ∧ Z.name t = Z.name y ∧ Z.size y < Z.size t := by
  obtain ⟨pick,b,u,p,q,h,src,_,_,down,ct,cy,ld,ly,_⟩ := s
  have m := R5WCrossStep.bareMatch R X.names X.ad X.k (R5WCrossSize.rank R X.names r) X.h X.F X.adm
  have tag := R5WCrossStep.signed m ph b u y cy
  refine ⟨⟨b,u,src,cy⟩,by rw [tag];exact WithBot.coe_ne_bot,(R5WCrossStep.signed m ph b u t ct).trans tag.symm,?_⟩
  change (R5WCrossSize.rank R X.names r).size y < (R5WCrossSize.rank R X.names r).size t
  rw [R5WCrossSize.rank_at R X.names r ly,R5WCrossSize.rank_at R X.names r ld]
  exact cast_order R X.names (R5WCrossSize.below R (physical X pick ld).2 down)
end
end R5WCrossJoin
