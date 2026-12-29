import R5HighCheapScan
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace R5HighCheap
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighLevels R5HighUp
open R5WFreeze R5WKeys R5WChanges R5WInternal R5WPool R5WPrices Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {X : Ty} {v : Layout X} {i j : Fn X N} {x y : Fn X U}

/-- 暂不删去公共前缀，段界仍为相同的纯字。 -/
def raw (m : World) : Alphabet m.e.A m.e.A :=
  ⟨_,increasing m.e.order (pureZero m.e.sound m.e.X.names),fun _ => id,fun _ _ _ _ _ l => l⟩

theorem caps (m : World) : Caps m.e.split (raw m) :=
  caps_of_text m.R m.e.split (raw m) m.e.order m.e.complete (fun _ => ⟨_,_,rfl⟩) m.e.X.names

variable (K d : ℕ)

abbrev full (m : World) (x : U m) (k : N m) :=
  normal m.R (decoderFor (K+1)) m.B.H m.e.split.height x (m.R.S k)

abbrev origin (m : World) (x : U m) (k : N m) :=
  offset m.R (decoderFor (K+1)) m.e.X.names (caps m) d x (m.R.S k)

theorem levelAt (p : At v x) (h : Calc v i) (g : Calc v j) :
    Read v (fun m t => (raw m).lo d ≤ full K m (x m t) (i m t) (j m t)) := by
  have a := successor h
  refine ((g.lt (sizes K p a)).and (above d p (indices K p a g))).congr fun m t => ?_
  rw [full,form,Alphabet.lo]
  split <;> rename_i l <;> simp [l,raw]

theorem origins (p : At v x) (h : Calc v i) :
    Calc v (fun m t => origin K d m (x m t) (i m t)) := by
  have w := Calc.var (snd v nat)
  have z := Calc.var (snd (R5HighLevels.extend v nat) nat)
  have a := levelAt K (d+1) (p.fst nat) (h.fst nat) w
  have b := levelAt K (d+1) ((p.fst nat).fst nat) ((h.fst nat).fst nat) z
  refine (a.neg.and (Read.allN (p:=fun m t s => s < t.2 → (raw m).lo (d+1) ≤ full K m (x m t.1) (i m t.1) s) ((z.lt (w.fst nat)).imp b))).congr ?_
  rintro m ⟨t,s⟩
  have e := (start_exists m.R (decoderFor (K+1)) m.e.X.names (caps m) d (x m t) (m.R.S (i m t))).choose_spec
  change _ ↔ origin K d m (x m t) (i m t) = s
  exact ⟨fun q => le_antisymm (le_of_not_gt fun l => q.1 (e.2 _ l))
    (le_of_not_gt fun l => e.1 (q.2 _ l)),by rintro rfl; exact e⟩

abbrev position (m : World) (x : U m) (k s : N m) := add m.R (origin K d m x k) s

abbrev physical (m : World) (x : U m) (k s : N m) :=
  R5WPrices.index m.R (decoderFor (K+1)) m.B.H x (m.R.S k) (position K d m x k s)

abbrev PointArgs : Ty := fun m => N m × N m × N m × U m × Env m.B

def pointLayout : Layout PointArgs := fun m t =>
  nat m t.1 ::: nat m t.2.1 ::: nat m t.2.2.1 ::: t.2.2.2.1 ::: t.2.2.2.2

theorem pointRead : Read pointLayout (fun m t =>
    (raw m).lo d ≤ full K m t.2.2.2.1 t.2.2.1 (position K d m t.2.2.2.1 t.2.2.1 t.2.1) ∧
    physical K d m t.2.2.2.1 t.2.2.1 t.2.1 = t.1) := by
  have p : At pointLayout (fun _ t => t.2.2.2.1) := ⟨3,fun _ _ => rfl⟩
  have h : Calc pointLayout (fun _ t => t.2.2.1) := Calc.var ⟨2,fun _ _ => rfl⟩
  have g : Calc pointLayout (fun _ t => t.2.1) := Calc.var ⟨1,fun _ _ => rfl⟩
  have a : Calc pointLayout (fun _ t => t.1) := Calc.var ⟨0,fun _ _ => rfl⟩
  have u := R5HighLevels.sum (origins K d p h) g
  exact (levelAt K d p h u).and (Cmp.numbers (indices K p (successor h) u) a).eq

def source (K r d : ℕ) : Code K r := (pointRead K d K r).choose

variable {B : Base} {K n r : ℕ} {z : Obj B} {I : Oracle K r B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : R5HighUp.Entry B.H K n z) {C : Type} [LinearOrder C]
  (trim : Trim e.order (pureZero e.sound e.X.names) C)
local notation "M" => (World.mk B K n z e)
local notation "T" => R5HighPrice.physicalTable e.sound e.complete e.X.names trim K n

variable (d : ℕ)

theorem low_eq : (raw M).lo d = trim.alpha.lo d := by
  rw [Alphabet.lo,Alphabet.lo,trim.cap_eq]; rfl

theorem origin_eq (x : Obj B) (k : Num B.V) : origin K d M x k = (T).start x k d := by
  have a := (start_exists e.R (decoderFor (K+1)) e.X.names (caps M) d x (e.R.S k)).choose_spec
  have b := (start_exists e.R (decoderFor (K+1)) (T).names (T).test d x (e.R.S k)).choose_spec
  have c := low_eq e trim (d+1)
  exact le_antisymm (le_of_not_gt fun l => b.1 (c.symm.trans_le (a.2 _ l)))
    (le_of_not_gt fun l => a.1 (c.trans_le (b.2 _ l)))

theorem source_eval (x : Obj B) (k i a : Num B.V) (v : Env B) :
    (source K r d).eval I (num B a ::: num B i ::: num B k ::: x ::: v) ↔
      trim.alpha.lo d ≤ (T).full x k (add e.R ((T).start x k d) i) ∧
      R5WPrices.index e.R (decoderFor (K+1)) B.H x (e.R.S k) (add e.R ((T).start x k d) i) = a := by
  refine ((pointRead K d K r).choose_spec M I (a,i,k,x,v)).trans ?_
  dsimp only [physical,position]
  rw [low_eq e trim,origin_eq e trim]

end
end R5HighCheap
