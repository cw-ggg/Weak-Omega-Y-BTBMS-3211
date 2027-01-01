import R5ZBTMaterialKernel

/-! 空根填单裸，非空列整体平移，追踪内外地址和槽。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

abbrev push (r : ℕ) := shiftVal 0 r
abbrev raiseCol (r : ℕ) := Tree.mapCol (push r)
abbrev paint (r p : ℕ) (a : Column) := fill p (raiseCol r a)
abbrev paintAll (r p : ℕ) (cs : List Column) := cs.map (paint r p)

def Frame (E : Forest) (z : ColAddr) (p : ℕ) (B : Forest) :=
  p < z.num 0 ∧ segment p (localSuffix E z).cols = paintAll (z.num 0) p B.cols

variable {r p q i j k : ℕ} {a : Column} {cs ds : List Column} {z c o : ColAddr} {B E F : Forest}

theorem paint_cons (r p : ℕ) {e : ℕ × Forest} {t : Column} :
    paint r p (e::t) = (e.1+r,shift 0 r e.2) :: raiseCol r t := by
  simp [paint,R5Series.Figure.Gate.fill,raiseCol,treeMapCol_eq_map,push,shiftVal,shift]

theorem paint_ne (h : a ≠ []) (r p : ℕ) : paint r p a = raiseCol r a := by
  rw [paint,R5Series.Figure.Gate.fill,if_neg (by simp [raiseCol,treeMapCol_eq_map,h])]

theorem paint_nil (r p : ℕ) : paint r p [] = bare p := rfl

theorem Frame.outer (f : Frame E z p B) (h : B.cols[i]? = some a) :
    E.colAt (underCol z (outer i)) = some (paint (z.num 0) p a) := by
  have m : (segment p (localSuffix E z).cols)[i]? = some (paint (z.num 0) p a) := by
    rw [f.2,paintAll,List.getElem?_map,h];rfl
  have t : (localSuffix E z).cols[i]? = some (paint (z.num 0) p a) :=
    by
      obtain ⟨ds,g⟩ := List.takeWhile_prefix (stays p) (l:=(localSuffix E z).cols)
      unfold segment at m
      rw [← g,List.getElem?_append_left (List.getElem?_eq_some_iff.mp m).1];exact m
  rw [localSuffix,Tree.cols,List.getElem?_drop] at t
  change (E.forestAt z.path).bind (fun x => x.cols[z.col+i]?) = _
  cases e : E.forestAt z.path with
  | none => rw [e] at t;simp [Tree.empty,Tree.cols] at t
  | some F => rw [e] at t;exact t

theorem Frame.deep (f : Frame E z p B) (h : B.colAt c = some a) (ne : c.path ≠ []) :
    E.forestAt (underCol z c).path = (B.forestAt c.path).map (shift 0 (z.num 0)) := by
  obtain ⟨π,k⟩ := c
  cases π with
  | nil => contradiction
  | cons u π =>
    obtain ⟨i,j⟩ := u
    rw [Tree.colAt,ker_forestAt_cons] at h
    obtain ⟨F,y,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,g,_⟩ := Option.bind_eq_some_iff.mp y
    obtain ⟨d,t,v⟩ := Option.bind_eq_some_iff.mp g
    have r := f.outer t
    have n : d ≠ [] := List.ne_nil_of_mem (List.mem_of_getElem? v)
    rw [paint_ne n,Tree.colAt] at r
    obtain ⟨G,l,b⟩ := Option.bind_eq_some_iff.mp r
    change E.forestAt z.path = some G at l
    change G.cols[z.col+i]? = _ at b
    rw [underCol,Tree.forestAt_append,ker_forestAt_cons,g]
    change (E.forestAt z.path).bind _ = _
    rw [l,Option.bind_some,ker_forestAt_cons,b,Option.bind_some,raiseCol,treeMapCol_eq_map,
      List.getElem?_map,v,Option.map_some,Option.bind_some,Option.bind_some]
    exact ker_forestAt_map _ _ _

theorem Frame.col (f : Frame E z p B) (h : B.colAt c = some a) :
    E.colAt (underCol z c) = some (if c.path = [] then paint (z.num 0) p a else raiseCol (z.num 0) a) := by
  by_cases e : c.path = []
  · obtain ⟨π,i⟩ := c;change π = [] at e;subst π;exact f.outer h
  rw [if_neg e]
  have eq : (underCol z c).col = c.col := by unfold underCol;split <;> simp_all
  have d := f.deep h e
  rw [Tree.colAt,d,eq,Option.bind_map]
  rw [Tree.colAt] at h
  obtain ⟨G,u,t⟩ := Option.bind_eq_some_iff.mp h
  rw [u];simp [shift,ker_map_cols,List.getElem?_map,t,raiseCol,push]

theorem Frame.real (f : Frame E z p B) (h : B.colAt c = some a) (n : a ≠ []) :
    E.colAt (underCol z c) = some (raiseCol (z.num 0) a) := by rw [f.col h,paint_ne n,ite_self]

theorem Frame.mem (f : Frame E z p B) (h : c ∈ B.colAddrs) : underCol z c ∈ E.colAddrs := by
  obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp h)
  rw [Tree.mem_colAddrs_iff,f.col e];rfl

theorem Frame.entry (f : Frame E z p B) (h : B.entryAt ⟨c,i⟩ = some (q,F)) :
    E.entryAt ⟨underCol z c,i⟩ = some (q+z.num 0,shift 0 (z.num 0) F) := by
  obtain ⟨d,u,t⟩ := Tree.colAt_of_entryAt h
  rw [Tree.entryAt,f.real u (List.ne_nil_of_mem (List.mem_of_getElem? t)),Option.bind_some,
    raiseCol,treeMapCol_eq_map,List.getElem?_map,t];rfl
end R5ZBTMaterial
