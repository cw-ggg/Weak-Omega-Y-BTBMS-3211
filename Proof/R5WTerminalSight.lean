import R5WTerminalCells
import R5WRebaseLetter
import R5WRebaseLive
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
open Classical

def High (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) := ∃ z,
  Place H x z ∧ Test H (fun i _ => ¬R5WMixed.Bare R (loc R i)) z z

def markHigh (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) := decide (High R H x)

theorem flag_at (pl : ∀ t, Place H y t ↔ t = numeral H w) :
    markHigh R H y = false ↔ R5WMixed.Bare R (loc R w) := by
  simp only [markHigh,decide_eq_false_iff_not,High,pl,exists_eq_left,test_num,not_not]

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem place_num (H : HeadData V) (w : Num V) : ∀ t, Place H (numeral H w) t ↔ t = numeral H w := by
  intro t
  exact ⟨fun h => (h.resolve_right (by rintro ⟨_,_,_,v⟩;exact v.1 (NatPlus.mem H _))).2.symm,
    by rintro rfl;exact .inl ⟨NatPlus.mem H _,rfl⟩⟩

theorem load_copy (l : Load R H x z f) (cp : CopyAt H x (numeral H w) y) (bound : phys R z < phys R w)
    (rep : ∀ i, Reply R (head R z) i → Reply R (head R w) i) : Load R H y w f := by
  refine ⟨fun i b v => ⟨(l.1 i b v).1.trans bound,(l.1 i b v).2⟩,?_⟩
  rcases l.2 with ⟨rfl,i,h,t⟩|⟨b,r,rfl⟩
  · exact .inl ⟨copy_num.mp cp,i,rep _ h,t⟩
  exact .inr ⟨_,_,(copy_pack.mp cp).symm⟩

theorem Reused.load (v : Reused R F g x y w) : ∃ h, Load R H y w h := by
  obtain ⟨_,_,_,_,_,_,_,l,st,lt,_,step,_,_,_,copy,_⟩ := v
  have eq := (same_step st).2.symm.trans (same_step step).2
  exact ⟨_,load_copy l copy (by
    unfold phys R5WPool.number; rw [show R5WPool.bottom R _ = _ from eq]; exact R5WBlocks.shift_strict R _ lt)
      (fun _ e => (reply_unique R st.2.2.2.2 e) ▸ step.2.2.2.2)⟩

include m first run src pool

theorem point (a : O H) (mother : F.mother (view V g) F.first a x) (posA : zero H < a)
    (valid : j < lenAt R H x) :
    let y := kid R H a x j
    let w := R5WBranches.index R (R5WFreeze.address R H x) j
    let T := F.actual (view V g) F.first
    R5WRebase.Point R a T.name (markHigh R H) (loc R w) y ∧
    loc R w = R5WRebase.atKid R (R5WFreeze.address R H) x j ∧
    (∀ t, Place H y t ↔ t = numeral H w) ∧ (T.name y = ⊥ → y = numeral H w) := by
  obtain ⟨z,f,l⟩ := loaded m first (present run mother.1)
  unfold lenAt at valid
  rw [address_eq R l] at valid ⊢
  intro y w T
  have pick := mother.1
  have dj := direct R valid
  have move : loc R w = site R (word R z) (R5WBranches.base R z) (pos R z j) :=
    (moved m first run src pool pick l dj.2.1).1
  have shut : R5WMixed.Shut R (loc R w) ↔ R5WBlocks.Closed R (word R z) (pos R z j) := by
    rw [R5WMixed.Shut,move,layer,site,R.left_pair,R.left_pair,R.right_pair]
  have h : head R w = get R (word R z) (pos R z j) := by rw [head,word,col,move,layer,site,R.left_pair,R.left_pair,R.right_pair]
  have cases := (classify m first run src pool a pick l valid).2
  have pl : ∀ t, Place H y t ↔ t = numeral H w := by
    rcases cases with ⟨_,e,_⟩|⟨_,⟨st,e⟩|⟨_,v⟩⟩
    · rw [show y = _ from e];exact place_num _ _
    · rw [show y = _ from e];exact fun _ => place (push_load R l st)
    obtain ⟨_,p⟩ := v.load;exact fun _ => place p
  have bare := (flag_at (R := R) pl).symm
  have loc' : loc R w = R5WRebase.atKid R (R5WFreeze.address R H) x j := by
    unfold R5WRebase.atKid;rw [address_eq R l];exact move
  rcases cases with ⟨closed,e,no⟩|⟨opened,cases⟩
  · have tag : T.name y = ⊥ := by
      change (F.raw F.first).name (kid R H a x j) = ⊥
      rw [e,m.table];apply last_label R
      intro q g load
      rcases load.2 with ⟨eq',p,rep,_⟩|⟨_,_,bad⟩
      · obtain rfl := OldInduction.old_inj H eq';exact (no _ rep).elim
      exact (pack_ne bad).elim
    have f' : markHigh R H y = false := by
      apply bare.mp
      change R.right (get R (head R w) R.zero) = R.zero;rw [h]
      obtain ⟨_,p,t,an⟩ := anchor m first run src pool pick l
      obtain ⟨⟨n,eq,_⟩,root⟩ := rooted src pool t
      have bnd := (anchor_same an root).1.symm.le.trans (root.bound.trans_eq eq)
      exact (R5WBranches.bare R (src.marked n).2.1.1 bnd dj.2.1 dj.2.2.1).mp
        ((closed.2.resolve_left dj.2.2.1.ne').2)
    exact ⟨⟨iff_of_true (shut.mpr closed) tag,bare,fun _ => f',tag.le.trans bot_le,by simp [f']⟩,
      loc',pl,fun _ => e⟩
  have read : ∃ b : O H, T.name y = ↑b ∧ b ≤ a ∧ (markHigh R H y = true → b = a) := by
    rcases cases with ⟨st,e⟩|⟨b',reuse⟩
    · exact ⟨a,signed m first _ x y ⟨_,_,st,.inr ⟨posA,_,l,e.symm⟩⟩,le_rfl,fun _ => rfl⟩
    obtain ⟨b,t,q,h,p,_,_,_,_,_,slot,_,_,_,_,_,_,_,eq⟩ := reuse
    have high := mother.2.2
    rw [m.slots] at high
    exact ⟨b,eq,(high _ _ slot).le,by rw [bare.mp b'];simp⟩
  obtain ⟨b,tag,lo,hi⟩ := read
  have non : T.name y ≠ ⊥ := by rw [tag];exact WithBot.coe_ne_bot
  exact ⟨⟨iff_of_false (mt shut.mp opened) non,bare,fun p => (non p).elim,by rw [tag];exact WithBot.coe_le_coe.mpr lo,
    fun t => by rw [tag,hi t]⟩,loc',pl,fun p => (non p).elim⟩
end
end R5WTerminal
