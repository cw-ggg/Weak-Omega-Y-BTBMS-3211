import R5WRebasePaid

/-! At a real nonempty root the first cell is either a single bare head,
a bare head followed by more cells, or a head with nonempty height. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRebase
open R5WCode R5WInternal R5WPool R5WBranches R5WHistory Encodable Denumerable Classical
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WSiblings (pad pad_lt_iff)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {i : Nat} {a : ColAddr}

open R5WMixed (on_entries small Bare Shut here cut rest slice_head kinds shut_iff)

theorem cleared_key (f B : Nat) (src : InL E) (ma : a ∈ E.colAddrs) (h : out E a = none) :
    paid E a = relKey (B+1) ((cleared E a).map (freeze (spec f (B+1) (a.num 0)))) := by
  rw [clean_eq src ma h,relKey_eq_map,relKey_eq_map,map_map_D7]
  apply on_entries
  intro e x hx
  have l := R5WBranches.pure src h e x hx
  simp only [Function.comp_apply,relLabel,if_neg l.not_gt]
  rw [freeze_spec,if_neg l.not_gt,if_neg (by omega : ¬ B+1+(x.1-a.num 0) < B+1)]
  congr 1;omega

abbrev withBare (B : Nat) (c : Column) (r : List Column) := small ((B,Tree.empty)::c) r
abbrev tall (B : Nat) (h : Column) (s : List Column) (c : Column) (r : List Column) :=
  small ((B,small h s)::c) r

inductive Form (z f B : Nat) (t : Forest) (k : Key) : Prop where
  | closed (r : List Column) (cl : Shut StdM z) (e : t = withBare B [] r)
      (g : k = relKey (B+1) (small [] r))
  | next (x : Nat) (h : Forest) (c : Column) (r : List Column) (op : ¬Shut StdM z)
      (b : Bare StdM z) (e : t = withBare B ((x,h)::c) r)
      (g : paidText z f (B+1) = pad (enc (small ((x,h)::c) r)).columns)
  | high (h : Column) (s : List Column) (c : Column) (r : List Column) (op : ¬Shut StdM z)
      (b : ¬Bare StdM z) (e : t = tall B h s c r)
      (g : paidText z f (B+1) = pad (enc (tall B h s c r)).columns)

theorem form (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) (ci : F.cols[i] ≠ [])
    {u B : Nat} (atHead : ∀ q, (parents E ⟨π,i⟩)[0]? = some q → get StdM u q = B) :
    Form (here F p i) u B (full E ⟨π,i⟩ u B) (paid E ⟨π,i⟩) := by
  obtain ⟨⟨x,Y⟩,c,e⟩ := List.exists_cons_of_ne_nil ci
  obtain ⟨b,s⟩ := kinds p hi e
  have low : x < p.length+i := by
    rw [← v.number]
    exact parent_lt_num src.1 (k := 0) (by rw [parents,v.current (List.getElem?_eq_getElem hi),e];rfl)
  have z : freeze (spec u (B+1) (p.length+i)) x = B := by
    rw [freeze_spec,if_pos low]
    exact atHead x (by rw [parents,v.current (List.getElem?_eq_getElem hi),e];rfl)
  let a := freeze (spec u (B+1) (p.length+i))
  let r := Tree.mapCols a (rest E ⟨π,i⟩)
  have f : full E ⟨π,i⟩ u B = small ((B,Y.map a)::Tree.mapCol a c) r := by
    rw [full,slice_head src v hi,e,v.number,Tree.map,Tree.mapCols,Tree.mapCol,z]
  have g := paid_eq u (B+1) src v hi
  rw [e] at g
  cases Y with
  | node ys =>
    cases ys with
    | nil =>
      have be := b.mpr rfl
      rw [cut,if_pos be,List.tail_cons,Tree.map,Tree.mapCols] at g
      cases c with
      | nil =>
        have cl := s.mpr ⟨rfl,rfl⟩
        refine .closed r cl f ?_
        rw [cleared_key u B src (mem v hi) (closed_out v ((shut_iff p hi).mp cl)),v.number];rfl
      | cons u c =>
        obtain ⟨y,G⟩ := u
        exact .next (a y) (G.map a) (Tree.mapCol a c) r (fun h => List.cons_ne_nil _ _ (s.mp h).1) be f g
    | cons h t =>
      have no : ¬Bare StdM (here F p i) := fun l => List.cons_ne_nil _ _ (b.mp l)
      rw [cut,if_neg no,Tree.map,Tree.mapCols,Tree.mapCol,z] at g
      exact .high (Tree.mapCol a h) (Tree.mapCols a t) (Tree.mapCol a c) r
        (fun l => no (b.mpr (s.mp l).2)) no f g

variable {m : Nat} (D : Decoder m)

theorem of_form {x y l r b : Nat} {A B : Forest} {u v : Key}
    (a : Form x l b A u) (hform : Form y r b B v)
    (clean : Shut StdM x → Shut StdM y → (CleanLT StdM D x y ↔ u < v))
    (before : PaidLT StdM D x l y r (b+1) ↔ paidText x l (b+1) < paidText y r (b+1)) :
    Mixed StdM D x l y r (b+1) ↔ A < B := by
  cases a with
  | closed r hx f g =>
    cases hform with
    | closed s hy j k =>
      simp only [Mixed,hx,hy,not_true,false_or,false_and,true_and,or_false,clean hx hy,g,k,
        relKey_lt_iff,f,j]
      simp [Forest.lt_iff_cmp,withBare,small,Tree.cmp,Tree.cmpCols,Tree.cmpCol,Tree.empty]
    | next _ _ _ _ hy _ j _ | high _ _ _ _ hy _ j _ =>
      simp only [Mixed,hx,hy,not_false_eq_true,true_or,and_self,true_or,not_true,false_and,or_false,true_iff,f,j]
      simp [Forest.lt_iff_cmp,withBare,tall,small,Tree.cmp,Tree.cmpCols,Tree.cmpCol,Tree.empty]
  | next _ _ _ _ hx bx f g | high _ _ _ _ hx bx f g =>
    cases hform with
    | closed s hy j _ =>
      simp only [Mixed,hx,hy,not_true,false_and,or_self,and_false,false_iff,f,j]
      simp [Forest.lt_iff_cmp,withBare,tall,small,Tree.cmp,Tree.cmpCols,Tree.cmpCol,Tree.empty]
    | next _ _ _ _ hy by' j k | high _ _ _ _ hy by' j k =>
      simp [Mixed,hx,hy,bx,by',before,g,k,pad_lt_iff,f,j]
      all_goals simp [← not_lt,Forest.lt_iff_cmp,withBare,tall,small,Tree.cmp,Tree.cmpCols,Tree.cmpCol,Tree.empty]

namespace Frame
open R5WMixedRows (entry)
variable (X Y : Frame) {f g B j : Nat}

theorem head_name (hi : i < X.n) (a : X.Table f B) (q : Nat)
    (p : (parents X.E (X.t i))[0]? = some q) : get StdM f q = B := by
  rw [Option.some.inj (p.symm.trans (X.first_par hi))]; exact a.1

theorem mixed_std (a : X.Table f B) (b : Y.Table g B) (hi : i < X.n) (hj : j < Y.n) :
    BlockLT StdM D (entry StdM X.z (X.atI i)) f (entry StdM Y.z (Y.atI j)) g (B+1) ↔
    Mixed StdM D (entry StdM X.z (X.atI i)) f (entry StdM Y.z (Y.atI j)) g (B+1) := by
  change BlockLT StdM D _ _ _ _ (StdM.S B) ↔ _
  rw [← less_iff StdM D _ _ _ hi hj,X.less_std Y D _ _ _ hi hj,entry,entry,X.y,X.b,Y.y,Y.b]
  refine (of_form D (form X.src X.ctx (X.lim hi) (X.nonempty hi) (X.head_name hi a))
    (form Y.src Y.ctx (Y.lim hj) (Y.nonempty hj) (Y.head_name hj b)) ?_
    (paid_std D _ _ _ _ _ _ _ _ _ (by rw [length];exact Y.lim hj))).symm
  exact fun p q => clean_paid D X.src X.ctx ((shut_iff _ (X.lim hi)).mp p)
    Y.src Y.ctx ((shut_iff _ (Y.lim hj)).mp q)
end Frame
end
end R5WRebase
