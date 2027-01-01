import R5ZTipDepthAtoms
import R5ZTipDepthCrown

namespace R5ZTipDepth
open R5ZTipStruct R5ZTipCompress R5Z.Cantor.Queries R5ZHeadWF
open R5Z.Cantor (Named)
open R5Z.Cantor.Weak (Word)
open R5Z.Cantor.Codec (words forests word_ready forest_ready)
open LiftRun (yRun bRun)
open BTBMS (Forest)
set_option maxHeartbeats 2200000
variable {X Y : Type} {A : LiftRun X} {D : LiftRun Y} {P : Machine X Y} {H : X → Prop}

/-- 两端只参数化物理整头读写、有限比较键和各类预算。 -/
structure Port (X : Type) where
  read : X → Option (List (Tree X))
  write : List (Tree X) → Option X
  key : Tip X → ℕ
  depth : ℕ
  fuel : X → List (Tree X) → ℕ

def sourceY (p : Port Word) := codec words YSide.frame p.key p.depth
def sourceB (p : Port Forest) := codec forests BT.frame p.key p.depth

def forward (p : Port Word) (q : Port Forest) : Machine Word Forest :=
  ⟨sourceY p,sourceB q,p.read,q.write,p.fuel⟩

def backward (q : Port Forest) (p : Port Word) : Machine Forest Word :=
  ⟨sourceB q,sourceY p,q.read,p.write,q.fuel⟩

theorem widthY (p : Port Word) {x : Word} (v : yFace.Fin x) :
    words.width (R5ZZoneYRun.supportLeaves x) = some (fresh ((sourceY p).headLeaves x)) :=
  R5ZTipTails.width word_ready.toCorrect v.2

theorem widthB (q : Port Forest) {x : Forest} (v : bFace.Fin x) :
    forests.width (R5ZZoneBTRun.supportLeaves x) = some (fresh ((sourceB q).headLeaves x)) :=
  R5ZTipTails.width forest_ready.toCorrect v.2

variable {m : ℕ} {k : Grade}

theorem finiteY {p : Port Word} {d h : Word} {w : List (Packet Word)} {atoms : List (Tip Word)}
    {ts : List (Named ℕ Word)} (i : R5ZYZone.Internal d)
    (a : Input words R5Z.Cantor.Y p.key p.depth m [] w ts)
    (l : w.length = (R5ZZoneYRun.names d).length)
    (e : (sourceY p).compressTip m k (YSide.frame.body d) w = some (h,atoms)) :
    Packed (sourceY p) m k (YSide.frame.body d) w h atoms ∧ (yFace.Fin h ↔ yFace.real h) := by
  obtain ⟨z,s,r,_,u,b,_⟩ := YSide.packY k i a l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans r.read))
  refine ⟨r,fun f => f.1,fun t => ⟨t,?_⟩⟩
  intro x j
  obtain ⟨i,g,_⟩ := (word_ready.safe_directory u).mp b x j
  exact ⟨i,g⟩

theorem finiteB {p : Port Forest} {d h : Forest} {w : List (Packet Forest)}
    {atoms : List (Tip Forest)} {ts : List (Named ℕ Forest)} (i : R5ZZoneBTRun.Regular d)
    (a : Input forests R5Z.Cantor.B p.key p.depth m .empty w ts)
    (l : w.length = (R5ZZoneBTRun.values d).length)
    (e : (sourceB p).compressTip m k (BT.frame.body d) w = some (h,atoms)) :
    Packed (sourceB p) m k (BT.frame.body d) w h atoms ∧ (bFace.Fin h ↔ bFace.real h) := by
  obtain ⟨z,s,r,_,u,b,_⟩ := BT.packBT k i a l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans r.read))
  refine ⟨r,fun f => f.1,fun t => ⟨t,?_⟩⟩
  intro x j
  obtain ⟨i,g,_⟩ := (forest_ready.safe_directory u).mp b x j
  exact ⟨i,g⟩

/-- 任何足深森林预算可同时替换，任意统一头预算下的整次运行不变。 -/
theorem extra [SizeOf X] (sub : Nested P.src)
    (base : ∀ x l, P.read x = some l → sizeOf l < P.fuel x l)
    (fuel : X → List (Tree X) → ℕ) (le : ∀ x l, P.fuel x l ≤ fuel x l) (n : ℕ) :
    run A D P n = run A D {P with fuel := fuel} n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let Q := {P with fuel := fuel}
    change step A D P (run A D P n) = step A D Q (run A D Q n)
    rw [ih]
    let f := run A D Q n
    have same : resolve A D P f = resolve A D Q f := by
      funext x
      simp only [resolve,Q]
      cases r : P.read x with
      | none => rfl
      | some l =>
        simp only [Option.bind_some,resolveTrees]
        rw [(forest_eq sub P.dst _ _ (base _ _ r) (le x l)).1]
    exact congrArg (fun g => A.step D g f) same

theorem lifted {x : X} (q : Closed A D P H) (v : H x) :
    limit A D P x = A.head D (resolve A D P (limit A D P)) x :=
  q.drop.unique (fun _ _ => equation) v

/-- 只在无穷下降排除之后作唯一性断言。 -/
structure Solved (A : LiftRun X) (D : LiftRun Y) (P : Machine X Y) (H : X → Prop) : Prop where
  terminates : ∀ x, H x → ∃ n, ∀ r ≥ n, eval A D P r x = some (limit A D P x)
  recursive : ∀ x, H x → limit A D P x = A.head D (resolve A D P (limit A D P)) x
  only : ∀ f, (∀ x, H x → f x = step A D P f x) → ∀ x, H x → f x = limit A D P x

theorem solved [LinearOrder X] (q : Closed A D P H)
    (wf : WellFounded ((· < ·) : Subtype H → Subtype H → Prop))
    (test : ∀ x, H x → A.stable x = true → check A P x = true) : Solved A D P H where
  terminates x v := by
    obtain ⟨n,i⟩ := finite.mpr (acc q wf test v)
    refine ⟨n,fun r l => ?_⟩
    rw [eval,if_pos (more i l),value (more i l)]
  recursive _ v := lifted q v
  only _ e _ v := unique_on q e v (acc q wf test v)

structure Local [LinearOrder X] (A : LiftRun X) (P : Machine X Y) (H : X → Prop) : Prop where
  initial : ∀ c, H c → A.stable c = true → ∀ h ∈ inner P c, H h ∧ h < c
  first : ∀ c, H c → A.stable c = true → ∀ x, Inside A P c x → x < c → A.stable x = false →
    ∀ b w, A.raise x = some (b,w) → ∀ h ∈ top A w, h < c

theorem local_solved [LinearOrder X] (l : Lift A D H) (k : Crown A H)
    (wf : WellFounded ((· < ·) : Subtype H → Subtype H → Prop))
    (d : Local A P H) : Solved A D P H := by
  have q : Closed A D P H := ⟨l,fun x v t h m => (d.initial x v t h m).1⟩
  apply solved q wf
  intro c v t
  exact check_of_interval q v t ((interval_iff q v t k).mpr
    ⟨fun _ m => (d.initial c v t _ m).2,d.first c v t⟩)

theorem solveY {p : Port Word} {q : Port Forest}
    (d : Local yRun (forward p q) yFace.Fin) : Solved yRun bRun (forward p q) yFace.Fin :=
  local_solved liftY crownY wellY d

theorem solveB {p : Port Word} {q : Port Forest}
    (d : Local bRun (backward q p) bFace.Fin) : Solved bRun yRun (backward q p) bFace.Fin :=
  local_solved liftB crownB wellB d

/-- 经过任意多层的成功必定包含这些头的实际成功。 -/
theorem reached {x z : X} {y : Y} (e : limit A D P x = some y) (s : A.stable x = true)
    (i : Inside A P x z) : ∃ w, limit A D P z = some w := by
  induction i with
  | start m => exact step_domain (equation.symm.trans e) _ (by rw [stable s];exact m)
  | next _ _ m ih =>
    obtain ⟨_,r⟩ := ih
    exact step_domain (equation.symm.trans r) _ m
end R5ZTipDepth
