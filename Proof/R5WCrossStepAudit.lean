import R5WCrossStepFrame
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

theorem slot_lt (pick : F.picked (view V g) F.first x) (l : i < j)
    (p : Slot R H x i a) (q : Slot R H x j b) : a < b := by
  by_contra bad
  let J := fun r => Slot R H r i a ∧ Slot R H r j b
  have low : Def V {old} J :=
    (slot_def R names (Γ := {old}) (x := id) (i := fun _ => i) (a := fun _ => a) (.inl rfl) (Term.const _) (Term.const _)).and
    (slot_def R names (Γ := {old}) (x := id) (i := fun _ => j) (a := fun _ => b) (.inl rfl) (Term.const _) (Term.const _))
  refine ascend m first run low.neg ?_ ?_ pick ⟨p,q⟩
  · rintro u v st _ _ ⟨h,k⟩
    have lr := zero_load (H := H) R st
    rw [Load.slot R lr,one_entry] at h k
    exact l.ne (h.1.trans k.1.symm)
  rintro c r u v f pos req load st _ no ⟨h,k⟩
  rw [inherit_slots R load st] at h k
  have bound : j ≤ phys R u := k.elim (fun s => (load.1 _ _ ((Load.slot R load).mp s)).1.le)
    (fun s => s.1.le)
  have old := h.resolve_right fun s => (l.trans_le bound).ne s.1
  obtain ⟨_,rfl⟩ := k.resolve_left fun s => no ⟨old,s⟩
  have mom := (origin R names ad).chosen F run pos req
  rw [Setup.mother,m.slots] at mom
  exact bad (mom.2.2 i a old)

theorem ordered (pick : F.picked (view V g) F.first x) : R5WPrices.Ordered R H x := by
  rintro i (rfl|⟨a,p,rfl,h⟩) j (rfl|⟨b,q,rfl,k⟩) lt
  · exact (lt_irrefl _ lt).elim
  · rw [R5WChanges.none,R5WChanges.here R k];exact WithBot.bot_lt_coe _
  · exact ((R5WBlocks.zero_le R _).not_gt lt).elim
  rw [R5WChanges.here R h,R5WChanges.here R k,WithBot.coe_lt_coe]
  exact slot_lt m first run pick ((R5WBlocks.next R).mp ((R5WBlocks.lt_next R).mp lt)) h k

open R5WKeys (lengthAt Profile)
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
  (test : ∀ n, Profile R (d n)) {T : R5KProgram.BitTest (good k)} (cert : Certified A T)
include src pool test
theorem all_logged (pick : F.picked (view V g) F.first x) (load : Load R H x z f) (lt : i < lengthAt R H x) :
    R5WPrices.Logged R H x (R5WPrices.val R (R5WPrices.col R H x) i) := by
  obtain ⟨val,n,s,_,ls,att,rows⟩ := layer_of m first run src pool pick load
  have uz := val.2.1
  have lt' : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ uz
  have row := (((src.inspect n).layer ls).2 _ lt' (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ uz
  have simple := (src.simple n).simple ls lt'
  obtain ⟨j,jl,e⟩ := ls
  have v := test n j jl
  simp only [e,R.left_pair,R.right_pair] at v
  rw [lengthAt,address_eq R load] at lt
  have q := v _ lt' (base_le R _ _).not_gt i (by rw [atZ];exact lt)
  rw [atZ] at q
  rw [R5WPrices.Logged,R5WPrices.val,R5WPrices.col,address_eq R load]
  intro k l
  unfold R5WPrices.TokenOK
  rcases q _ l with ⟨tag,hi|⟨p,w,r,b⟩⟩|⟨tag,r⟩
  · rw [if_pos tag,R5WPrices.baseAt,address_eq R load];exact .inl hi
  · rw [if_pos tag]
    obtain ⟨b,c⟩ := prior m first run src pool (present run pick) load rows simple row.2.1 w le_rfl b
    exact .inr ⟨b,p,r,c⟩
  rw [if_neg tag];exact r


include cert in
theorem old_price (pick : F.picked (view V g) F.first x) : R5WPrices.Physical R A H x := by
  obtain ⟨z,f,load⟩ := loaded m first (present run pick)
  obtain ⟨v,j,_,eq,_⟩ := layer_of m first run src pool pick load
  obtain ⟨u,w,_,wordEq,baseEq⟩ := Valid.walk R v
  rw [eq] at w
  have ok := cert R _ (src.marked j).1
  have atZ := R5WKeys.walk_at R ok w
  rw [← wordEq,← baseEq] at atZ
  have q := ok.2.2 _ atZ.1 _ atZ.2.1 atZ _ v.2.1
  refine ⟨ordered m first run pick,fun _ => all_logged m first run src pool test pick load,?_⟩
  rw [lengthAt,R5WPrices.col,R5WPrices.baseAt,address_eq R load]
  exact fun i l => (q i l).1.2.2.2.2.1
end
end R5WCrossStep
