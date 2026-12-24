import R5WCrossStepLive
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WCrossStep
open R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present phys_def)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first run

theorem prefix_below (pick : F.picked (view V g) F.first x) (path : Chain H x t) {h : Old V}
    (p : Load R H t w h) (l : Load R H x z f) : w = z ∨ Below R w z := by
  let J := fun y => w = R5WFreeze.address R H y ∨ Below R w (R5WFreeze.address R H y)
  have d : Def V {old} J := by
    refine (address_read R names).bind (numbers H) (S := fun y => w = y.2 ∨ Below R w y.2) ?_
    have e := R5WFreeze.test_def R names ((Raw.PR.id.left.eq Raw.PR.id.right).or below_pr)
      (z := fun _ => w) (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  rw [← address_eq R l]
  refine along m first run d (fun _ => .inl (address_eq R p).symm) ?_ pick path
  intro b s v q a sel load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (push_load R load st)]
  exact .inr (e.elim (fun h => h.symm ▸ st.1) (fun h => Below.trans R h st.1))

/-- 原母原名的两次签发，第二次只替换末址，同一已选记录及其原日志可查。 -/
theorem open_source (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (down : Below R z w) (e : Reply R (head R w) i)
    (inh : Inherit R H x (numeral H i) (numeral H w) y) :
    Live F g y ∧ ∃ b t r p q h, Slot R H x i b ∧ Chain H x t ∧ F.picked (view V g) F.first t ∧
      (origin R names ad).request F g b r ∧ phys R p = i ∧ Step R p q ∧ Step R p w ∧ Below R q w ∧
      Child R H b r t ∧ Child R H b r y ∧ Load R H t q h ∧ Load R H y w h ∧
      CopyAt H t (numeral H w) y ∧ (F.raw F.first).name t = ↑b ∧ (F.raw F.first).name y = ↑b := by
  obtain ⟨t,path,r,place',reply,copy⟩ := inh
  have sel := prefix_picked m first run pick path
  obtain ⟨b,s,req,p,q,st,c⟩ := readLive m first (present run sel)
  have ct : Child R H b s t := ⟨p,q,st,c⟩
  have load : ∃ h, Load R H t q h ∧ Entry H h (phys R p) b := by
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,a,rfl⟩
    · exact ⟨_,zero_load R st,one_entry.mpr ⟨rfl,rfl⟩⟩
    exact ⟨_,push_load R a st,put_entry.mpr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨h,ld,hit⟩ := load
  obtain rfl := (place ld).mp place'
  obtain rfl : i = phys R p := reply_unique R ((test_num (P := fun a k => Reply R (head R a) k)).mp reply) st.2
  have qw : Below R q w := (prefix_below m first run pick path ld l).elim
    (fun h => h.symm ▸ down) (fun h => Below.trans R h down)
  have st' : Step R p w := ⟨Below.trans R st.1 qw,e⟩
  have cy : Child R H b s y ∧ Load R H y w h := by
    rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,d,a,rfl⟩
    · obtain rfl := copy_num.mp copy
      obtain rfl := (Load.unique R ld (zero_load R st)).2
      exact ⟨⟨_,_,st',.inl ⟨rfl,rfl,rfl⟩⟩,zero_load R st'⟩
    obtain rfl := copy_pack.mp copy
    obtain rfl := (Load.unique R ld (push_load R a st)).2
    exact ⟨⟨_,_,st',.inr ⟨pos,_,a,rfl⟩⟩,push_load R a st'⟩
  have live := (pool_iff m first g b y).mpr ⟨_,req,cy.1⟩
  exact ⟨live.1,b,t,s,p,q,h,prefix_slot m first run pick path ⟨_,_,ld,hit⟩,path,sel,req,rfl,
    st,st',qw,ct,cy.1,ld,cy.2,copy,signed m first _ _ _ ct,live.2⟩

end
end R5WCrossStep
