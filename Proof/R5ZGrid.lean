import R5ZSimple
/-! A successful bounded normalization records a value of the original finite grid recursion. -/
namespace R5Z.Short
open TBMSY TBMSY.BTBMS TBMS.Native TBMSY.Machine
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {h : ℕ}

def nextGrid (f : ℕ → Bool) (g : BM.Table h → Option (BM.Table h)) (p : BM.Table h) :=
  match Locator.locate p with
  | none => some p
  | some z => g (Locator.takeStep p z f)

def walk (f : ℕ → Bool) (n : ℕ) : BM.Table h → Option (BM.Table h) :=
  (nextGrid f)^[n] (fun _ => none)

theorem step (f : ℕ → Bool) (n : ℕ) (p : BM.Table h) :
    walk f (n+1) p = nextGrid f (walk f n) p := by
  rw [walk,Function.iterate_succ_apply'];rfl

theorem walk_ok (r : Nonempty (BM.Table.Rank h)) (f : ℕ → Bool) (n : ℕ)
    (p q : BM.Table h) (o : p.Ordinary) (w : walk f n p = some q) :
    Locator.run r f p o = q := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [step,nextGrid] at w
    rw [Locator.run]
    split
    · next e => rw [e] at w; exact Option.some.inj w
    · next z e => rw [e] at w;exact ih _ _ w

def normAt (x : Expr) (W : Vertical) (d k : ℕ) : Option Expr :=
  let g := table d W x
  if g.Ordinary then (walk (single W) k g).map (output W) else some x

theorem normAt_ok (x : Expr) (W : Vertical) (d k : ℕ) (y : Expr)
    (a : normAt x W d k = some y) : Rapid.runOn x W d = y := by
  simp only [normAt] at a
  simp only [Rapid.runOn]
  split
  · next h =>
    rw [if_pos h] at a
    obtain ⟨q,w,rfl⟩ := Option.map_eq_some_iff.mp a
    rw [Rapid.runGrid,walk_ok _ _ _ _ _ _ w]
  · next h => rw [if_neg h] at a;exact Option.some.inj a

def bounded (s : ZeroY.Expr) (k : ℕ) : Option Node :=
  let x := readRaw s
  let W := thicken (gather x.columns)
  (normAt x W (W.length+1) k).map Node.finite

theorem normalized (s : ZeroY.Expr) (k : ℕ) {a : Node} (e : bounded s k = some a) :
    Node.finite (Rapid.translate s) = a := by
  obtain ⟨y,w,rfl⟩ := Option.map_eq_some_iff.mp e
  change Node.finite (Rapid.normalize (raw s)) = Node.finite y
  rw [readRaw_eq]
  exact congrArg Node.finite (normAt_ok _ _ _ _ _ w)

theorem routed {s : ZeroY.Expr} {x : _root_.BTBMS.Forest} {k : ℕ}
    (g : Digits.inside (TowerPlacement.root false) s = true)
    (m : toT (R4Validity.enc x) = bounded s k ∧ (bounded s k).isSome = true) :
    R5Translator.Succeeds Compare.reference (s.values,x) := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp m.2
  have p : Rapid.encode false s = some t := by
    rw [Rapid.encode_eq,Program.encode_strict (Digits.inside_iff.mp g),← Rapid.translate_eq,normalized s k h]
  apply Compare.direct
  rw [Base.wire,Data.byWord,Data.bt,Data.unpack_iff.mpr (rfl : Data.raw _ = Data.raw _)]
  simp only [m.1.trans h,Option.map_some,Wire.fromT,Wire.parse_code,bind,Option.bind,Rapid.pairs.mp p]
  rfl

end R5Z.Short
