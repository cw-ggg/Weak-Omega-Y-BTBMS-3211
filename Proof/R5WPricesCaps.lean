import R5WPricesRoot

set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges Classical
open HeadClock R5WRegister R5WDescent R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {m : ℕ} {D : R5WCode.Decoder m}
  [LinearOrder A] [LinearOrder C] [LinearOrder B] {d : TextOrder R H A} {p : Parts H A B}
  (s : Sound R D) (c : Complete R d p) {r : Old V} {u v i j : Num V}
open R5WLogic R5WChoose R4Forest R5WPool
variable (names : BareRun.Named H)

include names in
theorem bump_eq (R : RawModel (Tests V)) (k : Nat) : R.S (num H k) = num H (k+1) := by
  have eq (j) : j < R.S (num H k) ↔ j < num H (k+1) := by
    rw [R5WBlocks.lt_next,← (cast_order R names).lt_iff_lt]
    change _ ↔ HeadClock.cast H j < HeadClock.cast H (bump H (num H k))
    rw [bump_cast,lt_next_iff,(cast_order R names).le_iff_le]
  exact le_antisymm (le_of_not_gt fun h => ((eq _).mp h).false) (le_of_not_gt fun h => ((eq _).mpr h).false)

include s names in
theorem cap_size (t : Num V) (j : Nat) : len R (tapeCap R t j) = span H j := by
  induction j with
  | zero =>
    have e := (s.base R.zero R.zero).2.2.2.1.mp rfl
    change len R (expr R R.zero) = num H 0
    rw [e]
    apply le_antisymm (R5WBlocks.zero_le R _)
    exact le_of_not_gt fun l => (PacketTower.zero H).choose_spec.2 R.zero.val (cast_order R names l)
  | succ j ih =>
    refine (s.check (cap R t j) t).1.1.trans ?_
    unfold span tapeCap at *
    rw [ih]
    simp only [bump_eq names R,Nat.mul_succ]

include s names in
def pureCaps (x : Old V) : Pure R H where
  code j := (x,tapeCap R (baseAt R H x) j)
  pre j i l := by
    let t := baseAt R H x
    change text R H x (tapeCap R t j) i = text R H x (tapeCap R t (j+1)) i
    have h := (s.check (cap R t j) t).1.2.1
    change Agree R (tapeCap R t (j+1)) (tapeCap R t j) (len R (tapeCap R t j)) at h
    have z : span H j < span H (j+1) := (cast_order R names).lt_iff_lt.mp (R5WRegister.inc H (show 6*j < 6*(j+1) by omega))
    rw [text,text,cap_size s names,cap_size s names,if_pos l,if_pos (l.trans z),
      h i (by rw [cap_size s names];exact l)]
  step j := by
    let t := baseAt R H x
    change text R H x (tapeCap R t j) _ < text R H x (tapeCap R t (j+1)) _
    have z : span H j < span H (j+1) := (cast_order R names).lt_iff_lt.mp (R5WRegister.inc H (show 6*j < 6*(j+1) by omega))
    rw [text,text,cap_size s names,cap_size s names,if_neg (lt_irrefl _),if_pos z]
    exact WithBot.bot_lt_coe _

include s in
theorem cap_tokens (t w : Num V) (a : Nat) (k : Num V) (h : k < len R (tapeCap R t a)) :
    let x := get R (tapeCap R t a) k
    let y := get R (tapeCap R w a) k
    (x = R.pair R.zero R.zero ∧ y = R.pair R.zero R.zero) ∨
    (x = R.pair R.one R.zero ∧ y = R.pair R.one R.zero) ∨
    (x = R.pair (R.S R.one) (R.S t) ∧ y = R.pair (R.S R.one) (R.S w)) := by
  have e (t w : Num V) (a : Nat) : len R (tapeCap R t a) = len R (tapeCap R w a) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      exact (s.check (cap R t a) t).1.1.trans ((congrArg (fun i => R.S (R.S (R.S (R.S (R.S (R.S i)))))) ih).trans
        (s.check (cap R w a) w).1.1.symm)
  induction a with
  | zero =>
    change k < len R (expr R R.zero) at h
    rw [(s.base R.zero R.zero).2.2.2.1.mp rfl] at h
    exact ((R5WBlocks.zero_le R _).not_gt h).elim
  | succ a ih =>
    have f (b : Num V) : Appends R (cap R b a) b := (s.check _ _).1
    have g := f t
    have l := f w
    unfold Appends at g l
    dsimp only at g l
    rw [show len R (expr R (cap R w a)) = _ from e w t a] at l
    change k < len R (expr R (extend R (cap R t a) t)) at h
    rw [g.1] at h
    simp only [R5WBlocks.lt_next] at h
    obtain ⟨_,g0,g1,g2,g3,g4,g5,g6⟩ := g
    obtain ⟨_,l0,l1,l2,l3,l4,l5,l6⟩ := l
    rcases h.eq_or_lt with rfl|h
    · exact .inl ⟨g6,l6⟩
    rcases ((R5WBlocks.lt_next R).mp h).eq_or_lt with rfl|h
    · exact .inl ⟨g5,l5⟩
    rcases ((R5WBlocks.lt_next R).mp h).eq_or_lt with rfl|h
    · exact .inr (.inr ⟨g4,l4⟩)
    rcases ((R5WBlocks.lt_next R).mp h).eq_or_lt with rfl|h
    · exact .inl ⟨g3,l3⟩
    rcases ((R5WBlocks.lt_next R).mp h).eq_or_lt with rfl|h
    · exact .inr (.inr ⟨g2,l2⟩)
    rcases ((R5WBlocks.lt_next R).mp h).eq_or_lt with rfl|h
    · exact .inr (.inl ⟨g1,l1⟩)
    have v : get R (tapeCap R t (a+1)) k = _ := g0 k h
    have z : get R (tapeCap R w (a+1)) k = _ := l0 k h
    rw [v,z];exact ih h

include s in
theorem cap_logged (r : Old V) (a : Nat) : Logged R H r (cap R (baseAt R H r) a) := by
  intro k h
  have t := cap_tokens s (baseAt R H r) R.zero a k h
  have e : R.one < R.S R.one := (R5WBlocks.lt_next R).mpr le_rfl
  have f := (R5WBlocks.zero_le R R.one).trans_lt e
  change TokenOK R H r (get R (tapeCap R (baseAt R H r) a) k)
  rcases t with ⟨p,_⟩|⟨p,_⟩|⟨p,_⟩ <;> simp only [TokenOK,p,R.left_pair,R.right_pair,f.ne,e.ne,if_false,if_true]
  exact .inl ((R5WBlocks.lt_next R).mpr le_rfl)

theorem no_ink (R : RawModel (Tests V)) (r : Old V) (h : i = R.zero ∨ i = R.S (baseAt R H r)) :
    ink R H r i = zero H := by
  unfold ink
  split
  · rename_i q
    obtain ⟨j,e,z,g,l,u⟩ := q.choose_spec
    have t := (l.1 j _ u).1
    rcases h with h|h
    · exact ((R5WBlocks.zero_le R j).not_gt ((R5WBlocks.lt_next R).mpr le_rfl |>.trans_eq (e.trans h))).elim
    rw [R.succ_injective (e.trans h),baseAt,address_eq R l] at t
    exact t.false.elim
  rfl

include s names in
theorem cap_equal (d : TextOrder R H A) (r y : Old V) (a : Nat) :
    d.weight r (tapeCap R (baseAt R H r) a) = capText d (pureCaps s names y) a := by
  apply (d.same ..).mpr
  funext k
  change text R H r (tapeCap R (baseAt R H r) a) k = text R H y (tapeCap R (baseAt R H y) a) k
  rw [text,text,cap_size s names,cap_size s names]
  split
  · rename_i h
    have z (r : Old V) := (s.base R.zero (baseAt R H r)).2.2.2.2.mp (R5WBlocks.zero_le R _)
    have l (r : Old V) := (s.check (baseAt R H r) R.zero).2.1
    have w (r : Old V) : ink R H r R.zero = zero H := no_ink R r (.inl rfl)
    have g (r : Old V) : ink R H r (R.S (baseAt R H r)) = zero H := no_ink R r (.inr rfl)
    have t := cap_tokens s (baseAt R H r) (baseAt R H y) a k (by rw [cap_size s names];exact h)
    unfold gap at l
    unfold baseAt at z l g
    rcases t with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;>
      simp only [glyph,R.right_pair,R.left_pair,baseAt,z,l,w,g]
  rfl
end
end R5WPrices
