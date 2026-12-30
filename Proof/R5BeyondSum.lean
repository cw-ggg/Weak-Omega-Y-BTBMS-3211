import R5BeyondTimes
/-! 在本层正窗口直接反解加法，分别核查左、右两段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Figure.Gate.Zero (weakParts ordParts)
open Higher (Hit)

def sumAt (K : ℕ) (p q : Data) := up K (Figure.Gate.Zero.add (strip p) (strip q))

def parts (f : Forest) : Forest × Forest :=
  let (x,y) := ordParts (unplace f)
  (place (tierB f) x,place (tierB f) y)

def Ready (K : ℕ) (s t : List ℕ) := Check K s ∧ Check K t ∧ Clean s ∧ t < s ++ [3]
instance (K : ℕ) (s t : List ℕ) : Decidable (Ready K s t) := by unfold Ready;infer_instance

variable (g : Translation)

def plusY (w : List ℕ) : Option Forest := do
  let (s,t) := weakParts w
  let k := tag w
  if Ready k s t ∧ s ++ t.drop 2 = w then
    let x ← g.toOrdinary s
    let y ← g.toOrdinary t
    some (sumAt k (s,x) (t,y)).2
  else none

def plusB (f : Forest) : Option (List ℕ) := do
  let (x,y) := parts f
  let k := tierB f
  if x.cols.length < f.cols.length ∧ y.cols.length < f.cols.length then
    let s ← g.toWeak x
    let t ← g.toWeak y
    if Ready k s t ∧ (sumAt k (s,x) (t,y)).2 = f then some (s ++ t.drop 2) else none
  else none

def Joint (H : Data → Prop) (t : Data) := ∃ K p q, Inner K p ∧ Inner K q ∧ Fits p q ∧
    H (up K p) ∧ H (up K q) ∧ t = up K (Figure.Gate.Zero.add p q)

theorem build (a : Hit g p) (b : Hit g q) (c : Ready K p.1 q.1) : Joint (Hit g) (sumAt K p q) := by
  obtain ⟨u,m⟩ := extract (p:=p) (g.sound a) c.1
  obtain ⟨v,n⟩ := extract (p:=q) (g.sound b) c.2.1
  exact ⟨_,_,_,u,v,c.2.2,by rw [← m];exact a,by rw [← n];exact b,rfl⟩

theorem join_eq (K : ℕ) (p q : Data) : sumAt K (up K p) (up K q) = up K (Figure.Gate.Zero.add p q) := by
  rw [sumAt,undo,undo]

theorem plusY_iff : plusY g w = some f ↔ Joint (Hit g) (w,f) := by
  constructor
  · simp only [plusY,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨⟨d,e⟩,x,a,y,b,rfl⟩
    have u := build g (p:=((weakParts w).1,x)) (q:=((weakParts w).2,y)) a b d
    exact (show sumAt (tag w) ((weakParts w).1,x) ((weakParts w).2,y) = (w,_) from Prod.ext e rfl) ▸ u
  rintro ⟨k,p,q,a,b,c,h,l,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have v := (lift_up (inner_add a b c)).2.2.1
  have r : Ready k p.1 q.1 := ⟨(lift_up a).2.1,(lift_up b).2.1,c⟩
  have m : g.toOrdinary p.1 = some (up k p).2 := h
  have n : g.toOrdinary q.1 = some (up k q).2 := l
  change plusY g (Figure.Gate.Zero.add p q).1 = _
  unfold plusY;rw [v,Figure.Gate.Zero.weak_parts a.1 b.1 c]
  dsimp only;rw [if_pos ⟨r,rfl⟩,m,n];exact congrArg some (congrArg Prod.snd (join_eq k p q))

theorem lengths (a : Inner K p) (b : Inner K q) :
    (up K p).2.cols.length < (up K (Figure.Gate.Zero.add p q)).2.cols.length ∧
    (up K q).2.cols.length < (up K (Figure.Gate.Zero.add p q)).2.cols.length := by
  obtain ⟨_,_,_,_,u,v⟩ := Figure.Gate.Zero.sizes a.1 b.1
  simp only [Figure.Nest.Floor.wide] at u v
  simp only [up,Exponents.sizeB];omega

theorem parts_eq (a : Inner K p) (b : Inner K q) (c : Fits p q) :
    parts (up K (Figure.Gate.Zero.add p q)).2 = ((up K p).2,(up K q).2) := by
  unfold parts;rw [(lift_up (inner_add a b c)).2.2.2,up,Level.recover,Figure.Gate.Zero.ord_parts a.1 b.1 c];rfl

theorem plusB_iff : plusB g f = some w ↔ Joint (Hit g) (w,f) := by
  constructor
  · simp only [plusB,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨_,s,a,t,b,⟨d,e⟩,rfl⟩
    have u := build g (p:=(s,(parts f).1)) (q:=(t,(parts f).2)) ((g.inverse _ _).mpr a) ((g.inverse _ _).mpr b) d
    exact (show sumAt (tierB f) (s,(parts f).1) (t,(parts f).2) = (s ++ t.drop 2,f) from Prod.ext rfl e) ▸ u
  rintro ⟨k,p,q,a,b,c,h,l,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have v := (lift_up (inner_add a b c)).2.2.2
  have r : Ready k p.1 q.1 := ⟨(lift_up a).2.1,(lift_up b).2.1,c⟩
  have m := (g.inverse _ _).mp h
  have n := (g.inverse _ _).mp l
  change plusB g (up k (Figure.Gate.Zero.add p q)).2 = _
  unfold plusB;rw [v,parts_eq a b c];dsimp only;rw [if_pos (lengths a b),m,n]
  exact if_pos ⟨r,congrArg Prod.snd (join_eq k p q)⟩

def sum : Translation where
  toOrdinary := plusY g
  toWeak := plusB g
  inverse _ _ := (plusY_iff g).trans (plusB_iff g).symm
  sound := by
    intro w f h
    obtain ⟨_,_,_,a,b,c,_,_,e⟩ := (plusY_iff g).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (lift_up (inner_add a b c)).1

end R5Global.Layers.Beyond
