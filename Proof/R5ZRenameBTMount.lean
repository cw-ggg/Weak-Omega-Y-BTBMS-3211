import R5ZRenameBTWord

/-! 一整片外层弱区的任意改宽及真实供应。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


open R5PointAnchor (L)
open R5Z.Phys (stays)
open R5TriProbe (R)
open R5WReselectReview (Cut)
variable {x y : Cut} {d z : Forest} {f : Map} {S : List Forest}

theorem small_lt : Small.limit < R R5PointAnchor.mixed := by
  have h : Small.limit ≤ R L := by
    apply le_of_not_gt
    intro t
    obtain ⟨i,e⟩ := (finite_domain L).mpr ⟨left_leaf,t⟩
    have q := left_high
    rw [(index_iff _ _).mp e,R5ZFan.finite,Tree.cols,List.replicate_succ] at q
    exact q (.tail _ (.head _))
  obtain ⟨a,b,c,_⟩ := R5PointAnchor.strict
  exact h.trans_lt (a.trans (b.trans c))

theorem mount_body (v : Forest) (p : Positive v) :
    (zones (mount v)).1 = (zones (.node [doubleRoot,bare 1])).1 := by
  obtain ⟨cs,e⟩ := p
  have g : v = .node ([]::cs) := by rw [← e,R5ZPaste.node_cols]
  let ds := (cs.map (Tree.mapCol (BTBMS.shiftVal 0 2))).map (R5Series.Figure.Gate.fill 1)
  have k : ds.takeWhile (stays 1) = ds := by
    simpa using List.takeWhile_append_of_pos (p:=stays 1) (l₁:=ds) (l₂:=[]) (fun _ m => filled_body cs m)
  have z : ds.dropWhile (stays 1) = [] := by
    simpa [k] using List.takeWhile_append_dropWhile (p:=stays 1) (l:=ds)
  have u : mount v = .node (doubleRoot::bare 1::ds) := by
    rw [g,mount,BTBMS.Closure.ker_shift_node];rfl
  rw [u,zones_eq,zones_eq,Tree.cols,Tree.cols,read_cons,read_cons]
  simp only [show trigger false doubleRoot = none from rfl]
  rw [read_cons,read_cons]
  simp only [show trigger false (bare 1) = some 1 from rfl,z,read_nil]
  rfl

theorem small_values (h : FiniteLeaves d) (m : x.val.val ∈ values d) : R x < Small.limit := by
  apply (forests_ok.safe x).mpr
  intro a e
  have k : a ∈ atoms d := by
    rw [← support_eq,Codec.directory];exact Table.inside.mpr ⟨_,List.mem_map_of_mem m,e⟩
  obtain ⟨i,rfl⟩ := h _ k
  exact ⟨i,rfl,forests_ok.index _⟩

theorem mount_permit (p : 0 < R x) (r : Result S f (mount x.val.val) z)
    (bound : ∀ y : Cut, y.val.val ∈ values z → R y < R R5PointAnchor.mixed) : Supplied z := by
  have e : values (mount x.val.val) = [x.val.val] := by rw [values_eq,mount_names p]
  have q := r.pairs.length_eq
  rw [e] at q
  obtain ⟨a,v⟩ := List.length_eq_one_iff.mp q.symm
  have m : a ∈ values z := by rw [v];simp
  obtain ⟨y,rfl⟩ : ∃ y : Cut, y.val.val = a := r.native _ m
  have u := mounted_supplied (bound y m)
  have g := positive z _ m
  have k : 0 < R y := nonempty.mp (by
    obtain ⟨_,w⟩ := g
    intro l;rw [l] at w;contradiction)
  have b := r.change.run
  have j := identity u
  rw [replace,v,mount_body _ (positive _ _ (by rw [e];exact .head _))] at b
  rw [replace,mount_body _ g,values_eq,mount_names k] at j
  rw [← Option.some.inj (j.symm.trans b)];exact u

theorem mount_low (p : 0 < R x) (r : Result S (forests.low S) (mount x.val.val) z) :
    Supplied z ∧ Image [z] := by
  have h := finite_low r
  have u := mount_permit p r (fun _ m => (small_values h m).trans small_lt)
  exact ⟨u,(permitted u.1 h).mpr u⟩
end R5ZRenameBT
