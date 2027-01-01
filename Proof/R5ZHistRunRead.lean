import R5ZHistRunKeys
/-! 依原始列试口。首次纯口每次按当前第一棵重算，清单只取入场表一次。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z : ℕ} {A P R : Stack} {b : Column} {D V G : Forest} {s : List Key}

def pureTop (x : ℕ) (b : Column) (D : Forest) : Option (List Key) := do
  let r := priceRow x b
  guard (mark r = none)
  let c ← D.cols.head?
  guard (PhysBT.parent (priceRow (x+1) c) 0 = some x)
  let k := if b.isEmpty then two else amount r
  let h := charge x (priceRow (x+1) c)
  guard (k < h)
  let j := ((k.zip h).takeWhile fun v => decide (v.1 = v.2)).length
  let a ← h[j]?
  guard (positivePure a && decide (h.head? = some a))
  return nu (k ++ [a])

def Allowed (x : ℕ) (b : Column) (D : Forest) (s : List Key) :=
  port (priceRow x b) s = true ∧ (rest (priceRow x b) s = [] → pureTop x b D ≠ some s)

/-- 已移出的同胞号不可再用。实际段恰为相邻坐标正文 V 的插号像。 -/
structure Draw (x : ℕ) (b : Column) (s : List Key) (D : Forest) (P R : Stack) (V : Forest) : Prop where
  openGate : Allowed x b D s
  first : P = top x s D.cols
  low : bottom x s D.cols = crown x b s P :: R
  high : (shift (x+1) P.length V).cols = top (x+1+P.length) s R

theorem Draw.layout (d : Draw x b s D P R V) : D.cols = P ++ crown x b s P :: R := by
  exact (divide x s D.cols).symm.trans (by rw [← d.first,d.low])

theorem Draw.selection (d : Draw A.length b s D P R V) : Selection A b s P V D := by
  refine ⟨by rw [d.high];exact scanned _ _ _,?_⟩
  rw [d.layout,d.high,List.append_assoc,List.singleton_append]
  exact ⟨_,by rw [List.append_assoc,List.cons_append,divide]⟩

theorem Draw.earlier (d : Draw x b s D P R V) : Scanned x s P := by rw [d.first];exact scanned _ _ _

theorem Draw.formed (d : Draw x b s D P R V) (v : Formed D) : Formed V := by
  apply formed_back (w := x+1) (d := P.length)
  apply Protect.shorter_formed v
  rw [d.high,d.layout]
  exact fun a h => List.mem_append.mpr (.inr (List.mem_cons_of_mem _ ((read_high _ _ _ _).1.subset h)))

theorem Draw.closed (d : Draw A.length b s D P R V) (s0 : Sound (A ++ [b]))
    (er : Early A.length s) (v : Sealed (A ++ [b]) D) : Sealed (receive A b s) V := by
  have f := s0 A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at f
  have pre : D = forest ((P ++ [crown A.length b s P]) ++ R) := by
    rw [List.append_assoc,List.singleton_append,← d.layout];cases D;rfl
  rw [pre] at v
  have t : Sealed (installed A b s P) (forest R) := by simpa [installed] using seal_drop v
  have y := high_closed t (x := A.length+1+P.length) (by simp [installed];omega) s
  rw [← d.high] at y
  have gap := (gap_insert s0 (by simp) P).append [headColumn A.length (A.length+1) b s]
  rw [List.length_append,List.length_singleton,List.map_singleton,crown_shift f er] at gap
  apply gap.seal.mp
  rw [show shift (A.length+1) P.length V = forest (shift (A.length+1) P.length V).cols by cases shift (A.length+1) P.length V;rfl]
  exact y

def Matched (x : ℕ) (b : Column) (s : List Key) (D : Forest) :=
  Allowed x b D s ∧ (bottom x s D.cols).head? = some (crown x b s (top x s D.cols))

theorem Draw.matched (d : Draw x b s D P R V) : Matched x b s D := by
  refine ⟨d.openGate,?_⟩
  rw [d.low,← d.first];rfl

theorem cols_inj {E F : Forest} (e : E.cols = F.cols) : E = F := by
  cases E;cases F;exact congrArg forest e

theorem shift_inj (x z : ℕ) : Function.Injective (shift x z) :=
  Tree.map_injective (ker_shiftVal_strictMono x z).injective

theorem Draw.same {P' R' : Stack} {V' : Forest} (d : Draw x b s D P R V)
    (e : Draw x b s D P' R' V') : P = P' ∧ R = R' ∧ V = V' := by
  obtain rfl := d.first.trans e.first.symm
  obtain rfl := (List.cons.inj (d.low.symm.trans e.low)).2
  exact ⟨rfl,rfl,shift_inj _ _ (cols_inj (d.high.trans e.high.symm))⟩

theorem Draw.seal_projection (d : Draw A.length b s D P R V) (h : Sound (A ++ [b]))
    (er : Early A.length s) (n : Noninc s) (hi : two < s) (v : Sealed (A ++ [b]) D)
    (form : Formed D) (weak : Weak A.length (receive A b s).length V)
    (cl : Closes (A ++ [b]) (project A.length V) G) : Sealed (A ++ [b]) G := by
  have g := insertion h er n hi
  exact project_sealed ⟨g.size.le,g.len,g.active⟩ g.size (d.formed form) weak (d.closed h er v) cl

end R5Z.HistRun
