import R5WTerminalSupport
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present shortest same_step earlier_head)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))

def New (R : RawModel (Tests V)) (H : HeadData V) (a : O H) (x y : Old V) :=
  ∃ z f w, Load R H x z f ∧ Step R z w ∧ y = pack H a x w (put H f (phys R z) a)

def Reused (R : RawModel (Tests V)) (F : Setup C H n K (O H)) (g : U) (x y : Old V) (w : Num V) :=
  ∃ b t q h p, Chain H x t ∧ F.picked (view V g) F.first t ∧ Load R H t q h ∧ Step R p q ∧ col R q < col R w ∧
    R5WFreeze.Slot R H x (phys R p) b ∧ Step R p w ∧
    ∃ r, Child R H b r t ∧ Child R H b r y ∧ CopyAt H t (numeral H w) y ∧
      (F.raw F.first).name t = ↑b ∧ Live F g y ∧ (F.raw F.first).name y = ↑b

include m first run src pool

theorem reused (pick : F.picked (view V g) F.first x) (l : Load R H x z f) (dj : Direct R z j)
    (h : Reply R (get R (word R z) j) i)
    (inh : Inherit R H x (numeral H i) (numeral H (replace R z j)) y) :
    Reused R F g x y (replace R z j) := by
  obtain ⟨t,path,r,place',reply,copy⟩ := inh
  have chosenT := prefix_picked m first run pick path
  obtain ⟨b,s,reg,p,q,st,c⟩ := readLive m first (present run chosenT)
  have childT : Child R H b s t := ⟨p,q,st,c⟩
  have load : ∃ v, Load R H t q v ∧ R5WFreeze.Slot R H t (phys R p) b := by
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,ll,rfl⟩
    · exact ⟨_,zero_load R st,(Load.slot R (zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)⟩
    exact ⟨_,push_load R ll st,(inherit_slots R ll st).mpr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨v,ll,slot⟩ := load
  obtain rfl := (place ll).mp place'
  obtain rfl : i = phys R p := reply_unique R ((test_num (P := fun t k => Reply R (head R t) k)).mp reply) st.2.2.2.2
  obtain ⟨lo,same,rep⟩ := along_place m first run src pool pick path ll l j
  have aligned := earlier_head st same
  have move := (moved m first run src pool pick l dj.2.1).1
  have step : Step R p (replace R z j) := by
    have eq : replace R p j = replace R z j := by
      rcases c with ⟨rfl,rfl,_⟩|⟨pos,_,load',_⟩
      · obtain ⟨_,_,e⟩ := reg.1.resolve_right fun v => lt_irrefl _ v.1
        have e' := ((rooted src pool e).2.move _ st.2.1).2.2.2 j
        rw [st.2.2.2.1] at e';exact e'.symm.trans rep
      have e' := (moved m first run src pool ((origin R names ad).chosen F run pos reg).1 load' st.2.1).2 j
      rw [st.2.2.2.1] at e';exact e'.symm.trans rep
    simp only [Step,row,col,word,move,layer,site,R.right_pair,R.left_pair]
    exact ⟨st.1.trans_le lo |>.trans dj.1,by change j < len R (word R p); rw [aligned.1]; exact dj.2.1,
      by rw [aligned.2]; exact congrArg (fun v => R.pair (R.pair v _) j) aligned.1.symm,eq,h⟩
  have childY : Child R H b s y := by
    refine ⟨p,_,step,?_⟩
    rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,_,load',rfl⟩
    · exact .inl ⟨rfl,rfl,copy_num.mp copy⟩
    exact .inr ⟨pos,_,load',(copy_pack.mp copy).symm⟩
  exact ⟨_,_,_,_,_,path,chosenT,ll,st,by simp only [col,move,site,R.right_pair];exact lo.trans_lt dj.1,prefix_slot m first run pick path slot,step,s,childT,childY,copy,
    signed m first _ _ _ childT,(pool_iff m first g _ _).mpr ⟨s,reg,childY⟩⟩

theorem classify (a : O H) (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (valid : j < count R z) :
    let i := pos R z j
    let y := kid R H a x j
    let w := R5WBranches.index R z j
    (∃! v, Output R H a x j v) ∧
    ((R5WBlocks.Closed R (word R z) i ∧ y = numeral H w ∧ ∀ p, ¬Reply R (head R w) p) ∨
      (¬R5WBlocks.Closed R (word R z) i ∧ ((Step R z w ∧ y = pack H a x w (put H f (phys R z) a)) ∨
       (R.right (get R (head R w) R.zero) = R.zero ∧ Reused R F g x y w)))) := by
  intro i y w
  have dj := direct R valid
  have eq := (moved m first run src pool pick l dj.2.1).1
  have headEq : head R w = get R (word R z) i := by
    simp only [w,i,R5WBranches.index,head,word,col,eq,site,layer,R.left_pair,R.right_pair]
  have one (v) (e : ∀ t, Make R H a x (numeral H z) (numeral H w) t ↔ t = v) :
      (∃! t, Output R H a x j t) ∧ y = v := by
    refine ⟨?_,chosen R l e⟩
    simp only [Output,address_eq R l]
    exact ⟨v,(e _).mpr rfl,fun t => (e _).mp⟩
  rcases outcomes m first run src pool pick l dj with ⟨c,no⟩|⟨c,k,rep,t⟩
  · have h : ∀ p, ¬Reply R (head R w) p := by rw [headEq];exact no
    have q := one _ (fun _ => make_none R a h)
    exact ⟨q.1,.inl ⟨c,q.2,h⟩⟩
  have rep' : Reply R (head R w) k := by rw [headEq];exact rep
  rcases t with rfl|old
  · have q := one (pack H a x w (put H f (phys R z) a)) (by
      intro t;rw [make_reply R a l rep'];simp)
    refine ⟨q.1,.inr ⟨c,.inl ⟨?_,q.2⟩⟩⟩
    have colEq : col R w = i := by rw [col,show loc R w = _ from eq,site,R.right_pair]
    exact ⟨colEq.symm ▸ dj.1,colEq.symm ▸ dj.2.1,by rw [colEq];exact eq,by rw [colEq],rep'⟩
  obtain ⟨b,v⟩ := old
  have ne := (l.1 _ _ ((Load.slot R l).mp v)).1.ne'
  obtain ⟨t,inh,u⟩ := (exactSlot m first run k w pick).2 ⟨b,v⟩
  have q := one t (by
    intro v;rw [make_reply R a l rep'];simp only [ne,false_and,false_or,ne_eq,not_false_eq_true,true_and]
    exact ⟨u v,by rintro rfl;exact inh⟩)
  have bare : R.right (get R (head R w) R.zero) = R.zero := by
    rw [headEq];exact (rep.resolve_right fun v => ne (first_eq R dj.2.2 v.2)).1
  exact ⟨q.1,.inr ⟨c,.inr ⟨bare,by rw [q.2];exact reused m first run src pool pick l dj rep inh⟩⟩⟩
end
end R5WTerminal
