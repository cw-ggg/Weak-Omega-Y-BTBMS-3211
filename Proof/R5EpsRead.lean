import R5EpsCut
/-! 两侧独立反解局部底数与幂指数，核验界与字面重建。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}
open Higher (Hit)
open Beyond (lift_up extract undo)

def Fits (p q : Data) := Deep p.1 ∧ q.1 < p.1 ++ [4]

theorem bound (a : Inner K p) (b : Inner K q) (d : Deep p.1) : q.1 < p.1 ++ [4] ↔ q.2 < (four p).2 :=
  b.1.1.lt (cert a d).top

theorem raised_inner (a : Inner K p) (b : Inner K q) (d : Fits p q) : Inner K (raise p q) :=
  (cert a d.1).join b ((bound a b d.1).mp d.2)

def powerAt (K : ℕ) (p q : Data) := Beyond.up K (raise (strip p) (strip q))

def parts (f : Forest) : Forest × Forest :=
  let (x,y) := ordParts (unplace f)
  (place (tierB f) x,place (tierB f) y)

def Ready (K : ℕ) (s t : List ℕ) := Check K s ∧ Check K t ∧ Deep s ∧ t < s ++ [4]
instance (K : ℕ) (s t : List ℕ) : Decidable (Ready K s t) := by unfold Ready;infer_instance

variable (g : Translation)

def readY (w : List ℕ) : Option Forest := do
  let (s,t) := weakParts w
  let k := tag w
  if Ready k s t ∧ s ++ (t.drop 2).map Nat.succ = w then
    let x ← g.toOrdinary s
    let y ← g.toOrdinary t
    some (powerAt k (s,x) (t,y)).2
  else none

def readB (f : Forest) : Option (List ℕ) := do
  let (x,y) := parts f
  let k := tierB f
  if x.cols.length < f.cols.length ∧ y.cols.length < f.cols.length then
    let s ← g.toWeak x
    let t ← g.toWeak y
    if Ready k s t ∧ (powerAt k (s,x) (t,y)).2 = f then some (s ++ (t.drop 2).map Nat.succ) else none
  else none

def Join (H : Data → Prop) (t : Data) := ∃ K p q, Inner K p ∧ Inner K q ∧ Fits p q ∧
    H (Beyond.up K p) ∧ H (Beyond.up K q) ∧ t = Beyond.up K (raise p q)

theorem build (a : Hit g p) (b : Hit g q) (c : Ready K p.1 q.1) : Join (Hit g) (powerAt K p q) := by
  obtain ⟨u,m⟩ := extract (p:=p) (g.sound a) c.1
  obtain ⟨v,n⟩ := extract (p:=q) (g.sound b) c.2.1
  exact ⟨_,_,_,u,v,c.2.2,by rw [← m];exact a,by rw [← n];exact b,rfl⟩

theorem join_eq (K : ℕ) (p q : Data) : powerAt K (Beyond.up K p) (Beyond.up K q) = Beyond.up K (raise p q) := by
  rw [powerAt,undo,undo]

theorem readY_iff : readY g w = some f ↔ Join (Hit g) (w,f) := by
  constructor
  · simp only [readY,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨⟨d,e⟩,x,a,y,b,rfl⟩
    have u := build g (p:=((weakParts w).1,x)) (q:=((weakParts w).2,y)) a b d
    exact (show powerAt (tag w) ((weakParts w).1,x) ((weakParts w).2,y) = (w,_) from Prod.ext e rfl) ▸ u
  rintro ⟨k,p,q,a,b,c,h,l,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have v := (lift_up (raised_inner a b c)).2.2.1
  have r : Ready k p.1 q.1 := ⟨(lift_up a).2.1,(lift_up b).2.1,c⟩
  have m : g.toOrdinary p.1 = some (Beyond.up k p).2 := h
  have n : g.toOrdinary q.1 = some (Beyond.up k q).2 := l
  change readY g (raise p q).1 = _
  unfold readY;rw [v,weak_parts a b c.1]
  dsimp only;rw [if_pos ⟨r,rfl⟩,m,n];exact congrArg some (congrArg Prod.snd (join_eq k p q))

theorem lengths (a : Inner K p) (b : Inner K q) :
    (Beyond.up K p).2.cols.length < (Beyond.up K (raise p q)).2.cols.length ∧
    (Beyond.up K q).2.cols.length < (Beyond.up K (raise p q)).2.cols.length := by
  obtain ⟨_,_,u,v⟩ := sizes a b
  simp only [Beyond.up,Exponents.sizeB];omega

theorem parts_eq (a : Inner K p) (b : Inner K q) (c : Fits p q) :
    parts (Beyond.up K (raise p q)).2 = ((Beyond.up K p).2,(Beyond.up K q).2) := by
  unfold parts;rw [(lift_up (raised_inner a b c)).2.2.2,Beyond.up,Level.recover,ord_parts a b c.1];rfl

theorem readB_iff : readB g f = some w ↔ Join (Hit g) (w,f) := by
  constructor
  · simp only [readB,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨_,s,a,t,b,⟨d,e⟩,rfl⟩
    have u := build g (p:=(s,(parts f).1)) (q:=(t,(parts f).2)) ((g.inverse _ _).mpr a) ((g.inverse _ _).mpr b) d
    exact (show powerAt (tierB f) (s,(parts f).1) (t,(parts f).2) = (s ++ (t.drop 2).map Nat.succ,f) from Prod.ext rfl e) ▸ u
  rintro ⟨k,p,q,a,b,c,h,l,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have v := (lift_up (raised_inner a b c)).2.2.2
  have r : Ready k p.1 q.1 := ⟨(lift_up a).2.1,(lift_up b).2.1,c⟩
  have m := (g.inverse _ _).mp h
  have n := (g.inverse _ _).mp l
  change readB g (Beyond.up k (raise p q)).2 = _
  unfold readB;rw [v,parts_eq a b c];dsimp only;rw [if_pos (lengths a b),m,n]
  exact if_pos ⟨r,congrArg Prod.snd (join_eq k p q)⟩

def power : Translation where
  toOrdinary := readY g
  toWeak := readB g
  inverse _ _ := (readY_iff g).trans (readB_iff g).symm
  sound := by
    intro w f h
    obtain ⟨_,_,_,a,b,c,_,_,e⟩ := (readY_iff g).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (lift_up (raised_inner a b c)).1

def step := (rise g).merge (power g)

theorem action : Hit (step g) p ↔ Rise (Hit g) p ∨ Join (Hit g) p := by
  rw [Hit,step,Translation.merge_iff]
  exact or_congr ((endY_iff _ _ _ _ _).trans (valid_iff g)) (readY_iff g)

end R5Global.Layers.Eps
