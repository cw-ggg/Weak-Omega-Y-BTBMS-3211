import R5ZFrontYEntries
import R5ZStableLineYRows
import R5ZFullWriteYMass

/-! Direct roots of the stable line writer, with any number of ordinary D₁
    children, nonempty retained bodies and nested same-rank low continuations.
    The input contains neither the desired digits nor their relative words. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5ZFrontYEntries.Write
open R5Z R5Z.Fee R5Z.Failure R5Z.Outer R5ZZoneYRun
open R5ZTipStruct (Grade)
open R5ZStableEntryY (symbol symbol_eq level level_mono copyRow)
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5ZFrontYReturn
open R5ZStableLineY (allocate saturated)

abbrev Rows := List (List Item)

def plain : Pack → Option Letter.Word
  | .mk [] v => some v
  | _ => none

def shift (z : ℕ) (f : Letter.Word) : Rows :=
  (List.range' 3 ((fullHead f).length-3)).map fun i =>
    (symbol (fullHead f) i).map (moved 2 (z-2))

def start (q u : ℕ) : List Item :=
  if u = q then [entry q secondRow] else [entry u ground,entry q secondRow]

abbrev Walker := ℕ → ℕ → List TreeY → Option Rows

def kidsStep (q : ℕ) (prev : Walker) : Walker
  | _, _, [] => some []
  | u, z, .mk (.even g b w) (.mk ls []) :: tail => do
    if g.val ≠ 2 then none else
      let vs ← w.mapM plain
      let f ← R5ZTipCompress.YSide.frame.install b vs
      let rows := shift z f
      let l ← prev z (z+1+rows.length) ls
      let r ← prev u (z+1+rows.length+l.length) tail
      return start q u :: (rows ++ (l ++ r))
  | _, _, _ => none

/-- q is the last active B-parent and u is the physical attachment. -/
def kids (q : ℕ) : ℕ → Walker :=
  Nat.rec (motive := fun _ => Walker) (fun _ _ hs => if hs.isEmpty then some [] else none)
    (fun _ prev => kidsStep q prev)

def rootsStep (n : ℕ) : TreeY → (ℕ → Option Rows) → ℕ → Option Rows
  | .mk (.odd 0 r hs) (.mk [] []), next, q => do
    let p ← saturated (← allocate r) 0
    let first := [entry 2 (R5ZStableEntryY.level p.height)] :: List.replicate p.copies (copyRow q)
    let h ← kids q n q (q+first.length) hs
    let t ← next (q+first.length+h.length)
    return first ++ (h ++ t)
  | _, _, _ => none

def roots (n q : ℕ) (ts : List TreeY) := ts.foldr (rootsStep n) (fun _ => some []) q

theorem roots_cons (n q : ℕ) (t : TreeY) (ts : List TreeY) :
    roots n q (t::ts) = rootsStep n t (fun i => roots n i ts) q := rfl

def readRows (f : Letter.Word) : Rows :=
  (List.range' 3 ((fullHead f).length-3)).map (symbol (fullHead f))

/-- A successful write also checks the strict-record representation after
    filling and decoding. This check is independent of every return test. -/
def write (fuel : ℕ) (ts : List TreeY) : Option Letter.Word := do
  let r ← roots fuel 3 ts
  let g ← R5ZFullWriteY.fill r
  let f := (LetterRun.decode g).drop 2
  if readRows f = r then some f else none

variable {s t : Expr} {q u z n d m : ℕ} {a : TreeY} {hs ts : List TreeY} {r : Rows} {H f : Letter.Word}

theorem read_eq (h : t.val = fullHead f) : readRows f = after (code t) 2 := by
  rw [readRows,after,code_n,len,←h];exact List.map_congr_left (fun i _ => symbol_eq t i)

theorem shift_eq (h : t.val = fullHead f) : shift (2+d) f = forecast (code t) 2 d := by
  rw [forecast,←read_eq h,readRows,List.map_map,shift,Nat.add_sub_cancel_left];rfl

theorem plain_eq {w : List Pack} {vs : List Letter.Word} (v : w.mapM plain = some vs) : w = vs.map bare := by
  induction w generalizing vs with
  | nil => cases v;rfl
  | cons a w ih =>
    rw [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at v
    obtain ⟨y,e,p⟩ := v
    obtain ⟨⟨_|_,x⟩⟩ := a
    · cases e;obtain ⟨xs,k,b⟩ := Option.bind_eq_some_iff.mp p;cases b;rw [ih k];rfl
    contradiction

theorem split_kids (e : kids q (n+1) u z (a::hs) = some r) :
    ∃ g b vs ls f l t, a = .mk (.even g b (vs.map bare)) (.mk ls []) ∧
      R5ZTipCompress.YSide.frame.install b vs = some f ∧
      kids q n z (z+1+(shift z f).length) ls = some l ∧
      kids q n u (z+1+(shift z f).length+l.length) hs = some t ∧
      r = start q u :: (shift z f ++ (l ++ t)) := by
  obtain ⟨(_|⟨_,_,_⟩|⟨g,b,w⟩),⟨ls,_|_⟩⟩ := a <;> try contradiction
  change kidsStep q (kids q n) u z (.mk (.even g b w) (.mk ls []) :: hs) = _ at e
  rw [kidsStep] at e
  split at e
  · contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
  obtain ⟨vs,c,f,p,l,h,t,j,rfl⟩ := e
  exact ⟨g,b,vs,ls,f,l,t,by rw [plain_eq c],p,h,j,rfl⟩

theorem front (e : kids q n u z hs = some r) : r = [] ∨ ∃ v, r = start q u :: v := by
  cases n <;> cases hs
  · cases e;exact .inl rfl
  · contradiction
  · cases e;exact .inl rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := split_kids e
  exact .inr ⟨_,h⟩

theorem front_roots (e : roots n z ts = some r) :
    r = [] ∨ ∃ i v, r = [entry 2 (R5ZStableEntryY.level i)] :: v := by
  cases ts with
  | nil => cases e;exact .inl rfl
  | cons a ts =>
    obtain ⟨(_|⟨_|_,_,_⟩|⟨_,_,_⟩),⟨_|_,_|_⟩⟩ := a <;> try contradiction
    simp only [roots_cons,rootsStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,_,p,_,_,_,_,_,rfl⟩ := e
    exact .inr ⟨p.height,_,rfl⟩
end R5ZFrontYEntries.Write
