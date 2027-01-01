import R5ZBTZoneLower

/-! 严格支撑可以直接在整张去重叶表的末项上读取。 -/
set_option maxHeartbeats 1400000
namespace R5ZBTZone
open BTBMS R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
open R5PointAnchor (mixed)
open R5TriProbe (R)
variable {d : Forest} {x : Cut} {w : List Forest}

def readSupport (d : Forest) : List Forest :=
  match (atoms d).getLast? with
  | none => []
  | some a => above d (scanLetters a)

theorem read_strict (s : Standard d) (f : LeafFormula Occurs d) : strictSupport d = readSupport d := by
  unfold readSupport
  rcases List.eq_nil_or_concat (atoms d) with n|⟨l,a,e⟩
  · rw [n];change strictSupport d = []
    rcases f.2 with h|⟨x,m,_⟩
    · exact h
    rw [Occurs,n] at m;contradiction
  rw [List.concat_eq_append] at e
  have o := (valid s).order
  rw [e,List.pairwise_append] at o
  have m : a ∈ atoms d := by rw [e];simp
  obtain ⟨b,rfl,k⟩ := sound s m
  have last (z : Forest) : (l ++ [z]).getLast? = some z := by simp
  rw [e,last]
  change strictSupport d = above d (scanLetters b.val.val)
  rw [scan_letters ((strong_raw _).mp k.1).1]
  refine le_antisymm ?_ (f.1 b m).2.2
  rcases f.2 with h|⟨x,t,h⟩
  · rw [h];exact le_of_not_gt (List.not_lt_nil _)
  rw [h];apply above_le k.1 (f.1 x t).1.1
  rw [Occurs,e,List.mem_append,List.mem_singleton] at t
  exact t.elim (fun j => (o.2.2 _ j _ (.head _)).le) Eq.le

theorem mount_strict (p : 0 < R x) (v : R x < R mixed) :
    strictSupport (mount x.val.val) = readSupport (mount x.val.val) :=
  read_strict (mounted_standard p) (mounted_formula p v)

def Mounted (d : Forest) := ∃ x : Cut, 0 < R x ∧ R x < R mixed ∧ d = mount x.val.val

theorem mounted_test (o : Desc w) (c : ∀ d ∈ w, Mounted d) : Test w ↔ LeafTest Occurs w := by
  apply leaf_test o
  intro d m;obtain ⟨x,p,v,rfl⟩ := c _ m;exact mounted_formula p v

theorem mounted_image (n : w ≠ []) (c : ∀ d ∈ w, Mounted d) (j : ∀ d ∈ w, Pasting d) :
    Image w ↔ Desc w ∧ LeafTest Occurs w := by
  have h (d : Forest) (m : d ∈ w) : Supplied d ∧ Native (support d) := by
    obtain ⟨x,p,v,rfl⟩ := c _ m;exact ⟨mounted_supplied v,mounted_native p (mounted_supplied v)⟩
  rw [strict_image n (fun d m => (h d m).2) j,and_iff_right (fun d m => (h d m).1)]
  exact and_congr_right fun o => mounted_test o c
end R5ZBTZone
