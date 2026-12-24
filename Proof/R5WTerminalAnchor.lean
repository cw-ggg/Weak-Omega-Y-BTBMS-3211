import R5WTerminalWindow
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

theorem anchor_same (e : Anchor R z w) (p : R5WBranches.Root R (R.left z) z) :
    R5WChanges.same R z w := by
  have b := (p.move _ e.2.1).2.1
  rw [e.2.2.1] at b
  unfold R5WChanges.same word R5WBranches.base layer R5WPool.bottom
  simp only [b,site,R.left_pair,R.right_pair,word,R5WBranches.base,layer,R5WPool.bottom];trivial

include src pool in
theorem rooted (h : u i = numeral H z) : InPool R d z ∧ R5WBranches.Root R (R.left z) z := by
  have e := pool i
  rw [h,← inPool_iff] at e
  exact ⟨e,src.atRoot R e⟩

include m first run src pool

theorem anchor (pick : F.picked (view V g) F.first x) (l : Load R H x z f) :
    ∃ i p, u i = numeral H p ∧ Anchor R p z := by
  let J := fun x => ∃ i p, u i = numeral H p ∧ Anchor R p (R5WFreeze.address R H x)
  have small : Def V {old} J := by
    obtain ⟨q,rep⟩ := ad
    refine exN H ?_
    intro Y Δ π n i t
    refine exN H ?_
    intro Z Θ ρ w p b
    have e := at_def H (g := fun _ => q) (j := i ∘ ρ) (r := numeral H ∘ p)
      (Term.const _) (w.term t) b
    refine (e.congr (fun _ => rep.2 _ _)).and ?_
    have read := (address_read R names).comp (π ∘ ρ) (by rintro _ rfl; exact (n.trans w).term (.inl rfl))
    refine read.bind (numbers H) (S := fun v => Anchor R (p v.1) v.2) ?_
    have h := R5WFreeze.test_def R names anchor_pr (z := p ∘ Prod.fst) (y := Prod.snd)
      (b.fst nat) (Term.snd _ _)
    simpa only [comp_apply,R.left_pair,R.right_pair] using h
  rw [← address_eq R l]
  refine ascend m first run small ?_ ?_ pick
  · rintro p q st ⟨i,h⟩ _
    obtain ⟨⟨j,e,_⟩,b⟩ := rooted src pool h
    have seen := b.listed
    rw [e] at seen
    refine ⟨i,p,h,?_⟩
    rw [address_eq R (zero_load R st)]
    exact ⟨st.1,st.2.1,st.2.2.2.1,span_step R seen (src.inspect j) (src.simple j) st⟩
  rintro b s p q h _ _ a st _ ⟨i,t,c,w⟩
  rw [address_eq R a] at w
  obtain ⟨⟨j,e,_⟩,v⟩ := rooted src pool c
  have same := anchor_same w v
  have seen := v.listed
  rw [e,same.1,same.2] at seen
  have rep := (v.move _ w.2.1).2.2.2
  rw [w.2.2.1] at rep
  refine ⟨i,t,c,?_⟩
  rw [address_eq R (push_load R a st)]
  exact ⟨w.1.trans st.1,by rw [same.1];exact st.2.1,(rep _).symm.trans st.2.2.2.1,
    join R w.1 same w.2.2.2 (span_step R seen (src.inspect j) (src.simple j) st)⟩

theorem moved (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (lt : j < len R (word R z)) :
    loc R (replace R z j) = site R (word R z) (R5WBranches.base R z) j ∧
      ∀ k, replace R (replace R z j) k = replace R z k := by
  obtain ⟨i,p,e,t⟩ := anchor m first run src pool pick l
  have v := (rooted src pool e).2
  have s := anchor_same t v
  have a := (v.move _ t.2.1).2.2.2
  rw [t.2.2.1] at a
  have b := v.move j (by rw [s.1];exact lt)
  rw [s.1,s.2] at b
  rw [a j];exact ⟨b.2.1,fun k => (b.2.2.2 k).trans (a k).symm⟩

theorem along_place (pick : F.picked (view V g) F.first x) (path : Chain H x t) {h : Old V}
    (p : Load R H t w h) (l : Load R H x z f) (j : Num V) :
    col R w ≤ col R z ∧ R5WChanges.same R w z ∧ replace R w j = replace R z j := by
  let J := fun y => let v := R5WFreeze.address R H y
                    col R w ≤ col R v ∧ R5WChanges.same R w v ∧ replace R w j = replace R v j
  have d : Def V {old} J := by
    refine (address_read R names).bind (numbers H) (S := fun y => col R w ≤ col R y.2 ∧
      R5WChanges.same R w y.2 ∧ replace R w j = replace R y.2 j) ?_
    have a := Raw.PR.id.left.left
    have b := Raw.PR.id.right
    have c := loc_pr.comp a
    have e := loc_pr.comp b
    have i := Raw.PR.id.left.right
    have o := ((e.right.lt c.right).neg.and (((c.left.left.eq e.left.left).and
      (c.left.right.eq e.left.right)).and
      ((replace_pr.comp (a.pair i)).eq (replace_pr.comp (b.pair i)))))
    have t' := R5WFreeze.test_def R names o (z := fun _ => R.pair w j) (y := Prod.snd)
      (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair,not_lt] using t'
  rw [← address_eq R l]
  refine along m first run d (by intro _;unfold J;rw [address_eq R p];exact ⟨le_rfl,⟨rfl,rfl⟩,rfl⟩) ?_ pick path
  intro b s v q a sel load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (push_load R load st)]
  have eq := (moved m first run src pool sel load st.2.1).2 j
  rw [st.2.2.2.1] at eq
  exact ⟨e.1.trans st.1.le,⟨e.2.1.1.trans (same_step st).1,e.2.1.2.trans (same_step st).2⟩,
    e.2.2.trans eq.symm⟩
end
end R5WTerminal
