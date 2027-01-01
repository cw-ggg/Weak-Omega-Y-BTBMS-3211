import R5ZZoneBTRunReplace

/-! 连接已有的整表压名、复原和支撑定理。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5Z.Cantor (B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (generated_ok)
open R4Validity (cell)

variable {d x y : Forest} {vs : List Forest}

theorem native_pos (a : Cut) (l : a.val.val ≠ Tree.empty) : Positive a.val.val := by
  cases e : a.val.val.cols with
  | nil => exact (l (by generalize a.val.val = w at *;cases w;rw [Tree.cols] at e;rw [e];rfl)).elim
  | cons c cs =>
    obtain ⟨_,u,_⟩ := scope_split (bs:=[]) (generated_ok (R5PointAnchor.gen a)) e
    cases c with
    | nil => exact ⟨cs,e⟩
    | cons z zs =>
      have g := u.2 (cell z) (by rw [R4Validity.entries];exact List.mem_map_of_mem (.head _))
      have : z.1+1 < 1 := g.2.1
      omega

theorem good_of_reverse (n : Codec.Native B vs) {f : Forest → Option Forest}
    (g : vs.mapM (forests.rename f) = some (values d)) : Good vs := by
  intro v m
  obtain ⟨x,rfl⟩ := n v m
  obtain ⟨z,l,u⟩ := R5Z.Cantor.Table.memberLeft (R5Z.Cantor.Table.map_iff.mp g) m
  apply native_pos x
  intro e
  change forests.rename f x.val.val = some z at u
  rw [e] at u
  have a : Tree.empty = z := Option.some.inj u
  obtain ⟨cs,b⟩ := positive d _ l
  rw [← a] at b;contradiction

def lower (d : Forest) := (forests.replace (values d)).bind (replace d)

def rename (f : Forest → Option Forest) (d : Forest) :=
  ((values d).mapM (forests.rename f)).bind (replace d)

theorem compressed (u : Supplied d) : ∃ y,
    lower d = some y ∧ Changed d (values y) y ∧ Codec.Native B (values y) ∧
    atoms y = (List.range (atoms d).length).map R5ZFan.finite ∧
    rename (forests.high (atoms d)) y = some d := by
  have n := native u
  obtain ⟨vs,g⟩ := forest_ready.replace_all n
  have v := (forest_ready.every n g).1
  have r := forest_ready.unreplace n g
  have l := (R5Z.Cantor.Table.map_iff.mp r).length_eq
  obtain ⟨y,c⟩ := again u (good_of_reverse v r) l
  refine ⟨y,by rw [lower,g,Option.bind_some,c.run],?_,?_,?_,?_⟩
  · rw [c.values];exact c
  · rw [c.values];exact v
  · rw [c.support,← support_eq];exact forest_ready.exact_directory n g
  rw [rename,c.values,← support_eq,r,Option.bind_some,c.back]
end R5ZZoneBTRun
