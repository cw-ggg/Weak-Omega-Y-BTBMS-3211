import R5ZCompare
/-! Check small entries by the native digit search and an independent finite TBMS reading.
The top normalization may be omitted exactly when the raw term is already standard. -/
namespace R5Z.Short
open TBMSY TBMSY.BTBMS TBMS.Native
open OneY.Numeric (expandValuesCompute expandValues_eq_compute StrictDescent)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

def top (s : ZeroY.Expr) (n : ℕ) : ZeroY.Expr :=
  (⟨expandValuesCompute s.values s.legal n, by
    rw [←expandValues_eq_compute];exact OneY.Numeric.expandValues_legal _ _ _⟩ : ZeroY.Expr).take n

theorem top_eq (s : ZeroY.Expr) (n : ℕ) : Digits.ceilingAt s n = top s n := by
  apply ZeroY.Expr.ext
  exact congrArg (List.take n) (expandValues_eq_compute s.values s.legal n)

def raw (s : ZeroY.Expr) := Reader.build
  (fun xs => Rapid.normalize (Reader.shiftPower (Rapid.iterate s.values.length (Reader.term xs))))
  (Cached.scan s)

theorem render (s : ZeroY.Expr) (ok : Standard (raw s)) : Rapid.translate s = raw s := by
  change Rapid.normalize (raw s) = raw s
  rw [Rapid.same_normalize,Machine.canonical (Shift.generated ok),Machine.fixed ok]

theorem pair {s : ZeroY.Expr} {x : _root_.BTBMS.Forest}
    (g : Digits.inside (TowerPlacement.root false) s = true)
    (m : toT (R4Validity.enc x) = some (.finite (raw s))) :
    R5Translator.Succeeds Compare.reference (s.values,x) := by
  have ok := read_standard (at_finite.mp m)
  have p : Rapid.encode false s = some (.finite (raw s)) := by
    rw [Rapid.encode_eq,Program.encode_strict (Digits.inside_iff.mp g),← Rapid.translate_eq,render s ok]
  apply Compare.direct
  rw [Base.wire,Data.byWord,Data.bt,Data.unpack_iff.mpr (rfl : Data.raw _ = Data.raw _)]
  simp only [m,Option.map_some,Wire.fromT,Wire.parse_code,bind,Option.bind,Rapid.pairs.mp p]
  rfl

end R5Z.Short
