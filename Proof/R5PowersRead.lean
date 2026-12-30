import R5PowersBasis
/-! 从两侧独立解出局部指数并校验重建。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal OneY.PairPTO
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}
open Higher (Hit)

inductive Key | one | eight | nine

def key : Key → ℕ → Data
  | .eight, k+1 => shift k (Beyond.eightAt k)
  | .nine, k+1 => shift k (Beyond.nineAt k)
  | _, k => unit k

theorem cert (i : Key) (k : ℕ) : Basis k (key i k) := by
  cases i <;> cases k <;> first | exact basic _ | exact eight _ | exact nine _

theorem Basis.inner (d : Basis K p) : Inner K p := by obtain ⟨_,_,_,_,_,a,_⟩ := d;exact a

theorem backY (a : Basis K p) (d : Inner K q) : undoY p.1.length (raise p q).1 = q.1 := by
  have w := (Figure.Gate.Zero.lower a.inner.1).1
  have e := (Figure.Gate.Zero.lower a.inner.1).2.2.1.trans (Figure.Gate.Zero.lower d.1).2.2.1.symm
  rw [undoY,raise,List.take_append_of_le_length w.le,e,List.drop_left,List.map_map,
    show Nat.pred ∘ Nat.succ = id from rfl,List.map_id,List.take_append_drop]

theorem width_pos (a : Basis K p) : 0 < p.2.cols.length := by
  have e := a.inner.1.1.positive;rw [Figure.Nest.Floor.wide] at e;exact e

theorem smaller (a : Basis K p) (d : Inner K q) (l : q.2 < (four p).2) :
    massY (Beyond.up K q).1 < massY (Beyond.up K (raise p q)).1 ∧ massB (Beyond.up K q).2 < massB (Beyond.up K (raise p q)).2 := by
  have m := a.join d l
  rw [(Beyond.size d).1,(Beyond.size m).1,(Beyond.size d).2,(Beyond.size m).2,
    Figure.Nest.Floor.wide,Figure.Nest.Floor.wide,raise,Figure.Gate.Fall.power_cols p q,
    List.length_append,List.length_map,List.length_drop]
  have h := width_pos a;have u := (Figure.Gate.Zero.lower a.inner.1).1;omega

variable (i : Key) (g : Translation)

def valid (k : ℕ) (p : Data) := Check k p.1 ∧ (strip p).2 < (four (key i k)).2
instance (k : ℕ) (p : Data) : Decidable (valid i k p) := by unfold valid;infer_instance

def build (k : ℕ) (q : Data) := Beyond.up k (raise (key i k) (strip q))

def readY (w : List ℕ) : Option Forest := do
  let k := tag w
  let b := key i k
  let t := undoY b.1.length w
  if Check k t ∧ b.1 ++ (t.drop 2).map Nat.succ = w then
    let x ← g.toOrdinary t
    if valid i k (t,x) then some (build i k (t,x)).2 else none
  else none

def prev (k : ℕ) (f : Forest) := place k (pullB (key i k).2.cols.length 0 (unplace f))

def readB (f : Forest) : Option (List ℕ) := do
  let k := tierB f
  let x := prev i k f
  if (build i k ([],x)).2 = f then
    let t ← g.toWeak x
    if valid i k (t,x) then some (build i k (t,x)).1 else none
  else none

def Project (H : Data → Prop) (p : Data) := ∃ K q, Inner K q ∧ q.2 < (four (key i K)).2 ∧
  H (Beyond.up K q) ∧ p = Beyond.up K (raise (key i K) q)

theorem built (h : Hit g q) (v : valid i K q) : Project i (Hit g) (build i K q) := by
  obtain ⟨b,e⟩ := Beyond.extract (p:=q) (g.sound h) v.1
  exact ⟨_,_,b,v.2,by rw [← e];exact h,rfl⟩

theorem ready (a : Inner K q) (l : q.2 < (four (key i K)).2) : valid i K (Beyond.up K q) := by
  rw [valid,Beyond.undo];exact ⟨(Beyond.lift_up a).2.1,l⟩

theorem built_eq (i : Key) (K : ℕ) (q : Data) :
    build i K (Beyond.up K q) = Beyond.up K (raise (key i K) q) := by rw [build,Beyond.undo]

theorem readY_iff : readY i g w = some f ↔ Project i (Hit g) (w,f) := by
  constructor
  · simp only [readY,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨⟨_,d⟩,x,h,v,rfl⟩
    let t := undoY (key i (tag w)).1.length w
    have a := built i g (q:=(t,x)) h v
    exact (show build i (tag w) (t,x) = (w,_) from Prod.ext d rfl) ▸ a
  rintro ⟨k,q,a,l,h,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have t := cert i k
  have z := (Beyond.lift_up (t.join a l)).2.2.1
  have j := ready i a l
  have r : g.toOrdinary q.1 = some (Beyond.up k q).2 := h
  change readY i g (raise (key i k) q).1 = _
  unfold readY;rw [z];dsimp only;rw [backY t a]
  rw [if_pos ⟨j.1,rfl⟩,r];exact (if_pos j).trans (congrArg some (congrArg Prod.snd (built_eq i k q)))

theorem prev_eq (i : Key) (K : ℕ) (q : Data) :
    prev i K (Beyond.up K (raise (key i K) q)).2 = (Beyond.up K q).2 := by
  rw [prev,Beyond.up,Level.recover,raise,unpower _ _ (width_pos (cert i K))];rfl

theorem readB_iff : readB i g f = some w ↔ Project i (Hit g) (w,f) := by
  constructor
  · simp only [readB,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false]
    rintro ⟨d,t,h,v,rfl⟩
    let x := prev i (tierB f) f
    have a := built i g (q:=(t,x)) ((g.inverse _ _).mpr h) v
    exact (show build i (tierB f) (t,x) = (_,f) from Prod.ext rfl d) ▸ a
  rintro ⟨k,q,a,l,h,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have t := cert i k
  have z := (Beyond.lift_up (t.join a l)).2.2.2
  have j := ready i a l
  have r := (g.inverse _ _).mp h
  change readB i g (Beyond.up k (raise (key i k) q)).2 = _
  unfold readB;rw [z];dsimp only;rw [prev_eq]
  have v : (build i k ([],(Beyond.up k q).2)).2 = (Beyond.up k (raise (key i k) q)).2 :=
    by have u := congrArg Prod.snd (built_eq i k q);exact u
  rw [if_pos v,r];have u := congrArg Prod.fst (built_eq i k q);exact (if_pos j).trans (congrArg some u)

def project : Translation where
  toOrdinary := readY i g
  toWeak := readB i g
  inverse _ _ := (readY_iff i g).trans (readB_iff i g).symm
  sound := by
    intro w f h
    obtain ⟨k,_,a,l,_,e⟩ := (readY_iff i g).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (Beyond.lift_up ((cert i k).join a l)).1
end R5Global.Layers.Powers
