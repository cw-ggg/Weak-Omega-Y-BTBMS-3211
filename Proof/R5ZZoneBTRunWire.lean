import R5ZZoneBTRunTail

/-! 实际骨架直接存储带整数父号的列。安装从第一槽读出 -1-q。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS R5ZFan R5ZSupportBT

abbrev Signed := Tree Int × List Layer

theorem wire_negative (p : ℕ) (b : Body) :
    (Body.gap p b).cols = [(-1 - (p : Int),.empty)] :: b.cols := by
  rw [show -1 - (p : Int) = Int.negSucc p by omega];rfl

theorem marker_negative (p : ℕ) : marker [(-1 - (p : Int),.empty)] = some p := by
  rw [show -1 - (p : Int) = Int.negSucc p by omega];rfl

def signed (g : Zones) : Signed := (.node g.1.cols,g.2)

def installSigned (m : Bool) (g : Signed) := install m (⟨g.1.cols⟩,g.2)

theorem signed_eq (m : Bool) (g : Zones) : installSigned m (signed g) = install m g := rfl

theorem roundtrip {d : Forest} (h : Supplied d) (m : Bool) :
    let f := if m then d else fullHead d
    installSigned m (signed (extractZones m f)) = some f := by
  dsimp only;rw [signed_eq]
  cases m with
  | false => exact install_extract h
  | true => exact lift_back h
end R5ZZoneBTRun
