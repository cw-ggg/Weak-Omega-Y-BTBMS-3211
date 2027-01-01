import R5ZZoneBTRunWire

/-! zones.hpp 与 zones.cpp 的普通支撑及有限换名接口。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone
open R5Z.Cantor (Codec B)
open R5Z.Cantor.Codec (forests)
variable {d : Forest} {vs : List Forest} {f g : Forest → Option Forest}

def supportLeaves (d : Forest) := forests.directory (values d)

def renameMap (map : List (Forest × Forest)) (d : Forest) :=
  if map.isEmpty then some d else rename (fun x => map.lookup x) d

theorem support_exact (d : Forest) : supportLeaves d = atoms d := support_eq d

theorem renamed (u : Supplied d) (r : (values d).mapM (forests.rename f) = some vs)
    (n : Codec.Native B vs) (k : vs.mapM (forests.rename g) = some (values d)) :
    ∃ y, rename f d = some y ∧ (zones y).1 = (zones d).1 ∧ values y = vs ∧
      supportLeaves y = forests.directory vs ∧ rename g y = some d := by
  obtain ⟨y,c⟩ := again u (good_of_reverse n k) (R5Z.Cantor.Table.map_iff.mp k).length_eq
  refine ⟨y,by rw [rename,r,Option.bind_some,c.run],c.body,c.values,?_,?_⟩
  · rw [supportLeaves,c.values]
  rw [rename,c.values,k,Option.bind_some,c.back]

theorem real (h : RealHead d) : Codec.Native B (values d) ∧ Codec.Native B (tails d) ∧
    install false (zones d) = some (fullHead d) ∧ install true (lifted d) = some d ∧
    replace d (values d) = some d ∧ supportLeaves d = atoms d :=
  ⟨native h.1,native_tails h.1,install_extract h.1,lift_back h.1,identity h.1,support_eq _⟩
end R5ZZoneBTRun
