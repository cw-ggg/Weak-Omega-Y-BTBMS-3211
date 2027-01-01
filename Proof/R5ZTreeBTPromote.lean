import R5ZTreeBTLift
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor

theorem empty (w : Named.Books Forest Forest) : Named.demoteOne forests w .empty = some nilT := by
  rfl

theorem packets_pos (u : Supplied d) : nilT ∉ packets d := by
  intro m
  obtain ⟨w,m,e⟩ := List.mem_map.mp m
  have g := (prepared u m).back;rw [e] at g
  obtain rfl := g
  obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨cs,t⟩ := db.start
  have z := whole_context d
  change unpack nilT ∈ (read true [none,some 0] 1 d.cols.tail).2 at m
  rw [t] at z m
  obtain ⟨v,c,ds,p,a,r,k⟩ := origin (Context.tail (ds:=[doubleRoot]) z) rfl m
  have b := (peel_back h a r).1
  rw [← k] at b;contradiction

abbrev book (d : Forest) := Named.books forests (depth d) (packets d)

def promote (d : Forest) := Named.promote forests (depth d) (packets d)

def demote (n : ℕ) (b : Named.Books Forest Forest) (xs : List Forest) :=
  (Named.demote forests b xs).map (List.map (back n))

def raiseHead (d : Forest) := (promote d).bind (R5ZZoneBTRun.pack d)

def lowerHead (n : ℕ) (b : Named.Books Forest Forest) (y : Forest) :=
  (demote n b ((extractZones false y).2.map Layer.val)).bind (R5ZZoneBTRun.restore y)

theorem promote_run (u : Supplied d) : ∃ xs, promote d = some xs ∧
    demote (depth d) (book d) xs = some (R5ZZoneBTRun.lifted d).2 ∧ Codec.Native B xs ∧
    R5ZZoneBTRun.Good xs ∧ xs.length = (R5ZZoneBTRun.lifted d).2.length ∧
    forests.directory xs = (List.range ((book d).old.length + (book d).high.length)).map forests.tag := by
  obtain ⟨xs,t,g,v,_,_,e⟩ := Named.roundtrip forest_ready Named.forests_order (admissible_packets u)
  have f := Table.map_iff.mp g
  refine ⟨xs,t,by rw [demote,g,Option.map_some,back_packets u],v,?_,?_,e⟩
  · intro a m
    obtain ⟨z,rfl⟩ := v a m
    apply native_pos z
    intro ez
    obtain ⟨s,k,q⟩ := Table.memberLeft f m
    change Named.demoteOne forests _ z.val.val = some s at q
    rw [ez,empty] at q;obtain rfl := Option.some.inj q;exact packets_pos u k
  simpa [packets] using f.length_eq

theorem raise_lower (u : Supplied d) : ∃ y, raiseHead d = some y ∧
    lowerHead (depth d) (book d) y = some d ∧
    (extractZones false y).1 = (R5ZZoneBTRun.lifted d).1 ∧
    atoms (dropBase y) = (List.range ((book d).old.length + (book d).high.length)).map forests.tag := by
  obtain ⟨xs,t,g,_,a,l,e⟩ := promote_run u
  obtain ⟨y,p,k,_,b,c⟩ := lift_again u a l
  refine ⟨y,by rw [raiseHead,t,Option.bind_some,p],?_,by rw [k],b.trans e⟩
  have f : (extractZones false y).2.map Layer.val = xs := by rw [k];simp only [List.map_map];exact List.map_id _
  rw [lowerHead,f,g,Option.bind_some,c]
end R5ZTreeBT
