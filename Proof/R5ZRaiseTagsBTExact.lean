import R5ZRaiseTagsBTMaterial
import R5ZRaiseTagsBTCalls
set_option maxHeartbeats 2200000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (packet tree book packets raiseHead)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5ZHeadWF (bFace)
variable {b : Book} {d e h x y : Forest} {w : Layer}
open R5WReselectReview (Cut)
variable {a : Cut}

theorem reverse (u : Strong a.val.val) :
    scan 1 a.val.val.cols.tail ⊆ (scanLetters a.val.val).flatMap names := by
  rw [scan_letters ((strong_raw _).mp u).1]
  intro x m
  rw [split_word u] at m
  rcases List.mem_append.mp m with m|m
  case inr =>
    obtain ⟨e,k,i⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨_,doubles_sub k,i⟩
  have ne : R5ZFan.high a.val.val ≠ rootBT := by intro y;rw [y] at m;contradiction
  have pos := (high_trivial u).mp ne
  obtain ⟨f,fs,q,_⟩ := first_cap pos
  have p := R5ZSupportBT.supplied u (d:=f) (by rw [q];exact .head _)
  rw [q];apply List.mem_flatMap.mpr;refine ⟨_,.head _,?_⟩
  rcases hat_or_doubles u q with ⟨_,rfl,_⟩|⟨_,k⟩
  · rw [cap p];exact m
  obtain ⟨z,e,_⟩ := high_spec u
  have t := (k.resolve_left ne).le
  rw [e] at m t
  exact support_names p ((first_support u q).trans e) t m

theorem names_iff (u : Strong a.val.val) : x ∈ scan 1 a.val.val.cols.tail ↔
    ∃ e ∈ scanLetters a.val.val, x ∈ names e := by
  refine ⟨fun k => List.mem_flatMap.mp (reverse u k),?_⟩
  rintro ⟨e,k,m⟩
  exact letter_names u k (R5ZSupportBT.supplied u (by
    rw [scan_letters ((strong_raw _).mp u).1] at k;exact k)) m

theorem scan_iff (a : Raised b d y) (u : RealHead d) :
    x ∈ forests.directory (vals y) ↔ ∃ e ∈ scanLetters y, x ∈ supportLeaves e := by
  obtain ⟨⟨v,rfl⟩,s,_⟩ := R5ZRaiseNativeBT.native a u
  refine ⟨?_,fun ⟨_,k,m⟩ => letter a u k m⟩
  rw [vals_eq _ a.start,R5ZTreeSB.mem_directory]
  rintro ⟨z,k,m⟩
  obtain ⟨e,l,j⟩ := (names_iff s).mp k
  refine ⟨_,l,?_⟩
  rw [← R5ZTreeSB.dir_names];exact R5ZTreeSB.mem_directory.mpr ⟨_,j,m⟩

theorem letters_iff (u : RealHead d) (g : raiseHead d = some y) :
    (∃ e ∈ scanLetters y, x ∈ supportLeaves e) ↔
      ∃ i < (book d).old.length + (book d).high.length, x = forests.tag i := by
  obtain ⟨z,j,a⟩ := raise u.1
  obtain rfl := Option.some.inj (j.symm.trans g)
  rw [← scan_iff a u,dense u.1 j,List.mem_map]
  simp only [List.mem_range,eq_comm]

theorem tree_iff (a : Raised b d y) (u : RealHead d) : x ∈ forests.directory (vals y) ↔
    x ∈ forests.directory (((scanLetters y).map tree).flatMap Named.values) ∨
      ∃ h ∈ ((scanLetters y).map tree).flatMap Named.heads, x ∈ supportLeaves h := by
  rw [scan_iff a u,dir_flat]
  simp only [List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨e,k,m⟩
    rcases (R5ZTreeSB.support_iff (supplied a u k)).mp m with r|⟨h,l,w⟩
    · exact .inl ⟨_,⟨_,k,rfl⟩,r⟩
    exact .inr ⟨_,⟨_,⟨_,k,rfl⟩,l⟩,w⟩
  rintro (⟨_,⟨e,k,rfl⟩,r⟩|⟨h,⟨_,⟨e,k,rfl⟩,l⟩,m⟩)
  · exact ⟨_,k,(R5ZTreeSB.support_iff (supplied a u k)).mpr (.inl r)⟩
  exact ⟨_,k,(R5ZTreeSB.support_iff (supplied a u k)).mpr (.inr ⟨_,l,m⟩)⟩

theorem slots (u : RealHead d) (g : raiseHead d = some y) (i : ℕ) :
    (∃ e ∈ scanLetters y, forests.tag i ∈ supportLeaves e) ↔
    (∃ x, (book d).old[i]? = some x) ∨
      ∃ j h, i = (book d).old.length + j ∧ (book d).high[j]? = some h := by
  rw [letters_iff u g]
  constructor
  · rintro ⟨k,v,e⟩
    obtain rfl := Codec.forests_ok.tag_inj e
    by_cases t : i < (book d).old.length
    · exact .inl ⟨_,List.getElem?_eq_getElem t⟩
    have l : i - (book d).old.length < (book d).high.length := by omega
    exact .inr ⟨_,_,by show i = (book d).old.length + (i - (book d).old.length);omega,List.getElem?_eq_getElem l⟩
  rintro (⟨x,m⟩|⟨j,h,rfl,m⟩)
  · exact ⟨_,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp m).1 (Nat.le_add_right _ _),rfl⟩
  exact ⟨_,Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp m).1 _,rfl⟩
end R5ZRaiseTagsBT
