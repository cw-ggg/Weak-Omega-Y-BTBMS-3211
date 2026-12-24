import R4LowerZero

/-! §3, conditional only on truncation inside a given final outer head. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open Relation

/-- Stop after an entry and a prefix of its height. This syntax never cuts
inside an address. All enclosing heads are retained. -/
inductive Fragment : Expr → Expr → Prop
  | empty (x : Expr) : Fragment .nil x
  | slot {b x h g : Expr} {p : Nat} {P c : Column} {cs : List Column} {es : List Entry}
      (outer : x.columns = b.columns ++ c :: cs)
      (inner : c.entries = P.entries ++ (p,h) :: es) (sub : Fragment g h) :
      Fragment (b.snoc (P.snoc p g)) x

def Frame.Reach (f : Frame) (src x : Expr) := ReflTransGen Raw.Step (f.put x) src

/-- A generic right truncation hypothesis for descendants of `src`. -/
def Cap (f : Frame) (src : Expr) :=
  ∀ {x y}, f.Reach src x → Fragment y x → ReflTransGen Raw.Step (f.put y) (f.put x)

variable {f : Frame} {src x y : Expr} {u j z v : Nat} {s : Column}

theorem Frame.Reach.cut (hx : f.Reach src x) (cap : Cap f src) (hy : Fragment y x) :
    f.Reach src y := (cap hx hy).trans hx

theorem Frame.Reach.next (hx : f.Reach src x) {n : Nat}
    (fs : Raw.fs (f.put x) n = some (f.put y)) : f.Reach src y :=
  ReflTransGen.head ⟨by simp [put],n,fs⟩ hx

theorem Starts.cut (h : Starts x v) : Fragment (.snoc .nil (bare v)) x := by
  obtain ⟨c,cs,g,es,eq,e⟩ := h
  exact .slot (b:=.nil) (P:=.nil) eq e (.empty _)

theorem Shell.one (u : Nat) : Shell u (bare (u+1)) := by
  exact ⟨⟨[],rfl⟩, by simp [bare,Column.entries]⟩

theorem Shell.pair (u v : Nat) : Shell u (two (u+1) (v+1)) := by
  exact ⟨⟨[(v+1,.nil)],rfl⟩, by simp [two,bare,Column.entries]⟩

/-- Repeat ordinary lowering and retain the restored head bare. -/
theorem down_to (cap : Cap f src) (a : Donors f u) (hs : Shell u s)
    (hx : f.Reach src (ctrl u j s z)) (hu : z ≤ u) (hv : v ≤ z) :
    f.Reach src (ctrl u j s v) := by
  induction z with
  | zero => exact (Nat.eq_zero_of_le_zero hv).symm ▸ hx
  | succ z ih =>
    rcases hv.eq_or_lt with rfl | lt
    · exact hx
    obtain ⟨y,fs,c,cs,h,es,e,ec,_⟩ := lower a hs (Nat.succ_pos z) hu j
    exact ih ((hx.next fs).cut cap (.slot e ec (.empty _))) (by omega) (by omega)

/-- On the last decrement retain the first bare column in the restored height
and take a special step of multiplicity two. This also works for `v = 0`. -/
theorem add_sentinel (cap : Cap f src) (a : Donors f u)
    (hx : f.Reach src (ctrl u j (bare (u+1)) z)) (hu : z ≤ u) (hv : v < z) :
    f.Reach src (ctrl u j (two (u+1) (v+1)) v) := by
  have next := down_to cap a (Shell.one _) hx hu (show v+1 ≤ z from hv)
  obtain ⟨y,fs,c,cs,h,es,e,ec,hh⟩ := lower a (Shell.one _) (Nat.succ_pos v) (by omega) j
  exact ((next.next fs).cut cap (.slot e ec hh.cut)).next (sentinel a.len j v)

theorem via_zero (cap : Cap f src) (a : Donors f u) (hs : Shell u s)
    (hx : f.Reach src (ctrl u j s z)) (hu : z ≤ u) :
    f.Reach src (((pile u j).snoc s).snoc (bare (u+1))) := by
  have zero := down_to cap a hs hx hu (Nat.zero_le z)
  obtain ⟨y,fs,w,eq,c,cs,h,es,e,ec⟩ := zero_two a hs j
  rw [e] at eq
  have first := (zero.next fs).cut cap (.slot (P:=.nil) eq ec (.empty _))
  have second := first.next (same_one a.len hs j)
  obtain ⟨l,el⟩ := hs.1
  exact second.cut cap (.slot (P:=.nil) (cs:=[]) rfl el (.empty _))

variable {w : Label} {i : Nat}

theorem value_le (ok : Legal u (atom i w)) : value u w ≤ u := by
  rw [legal_atom] at ok
  cases w using WithTop.recTopCoe with
  | top => exact Nat.le_refl _
  | coe x => exact (WithTop.coe_lt_coe.mp (ok.resolve_left WithTop.coe_ne_top)).le

theorem expose (le : j ≤ i) :
    ∃ z cs, (height u (atom i w)).columns =
      (pile u j).columns ++ two (u+1) (z+1) :: cs ∧ z = (if j = i then value u w else u) := by
  rw [height_cols,cols_atom,pile,TBMSY.Band.list_columns]
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨_,[],rfl,(if_pos rfl).symm⟩
  · refine ⟨u,stack u (i-j-1) ++ [two (u+1) (value u w+1)],?_,(if_neg lt.ne).symm⟩
    unfold stack
    conv_lhs => rw [show i = j+(i-j-1+1) by omega,List.replicate_add,List.replicate_succ]
    rw [List.append_assoc,List.cons_append]

theorem expose_ctrl (cap : Cap f src) (hx : f.Reach src (height u (atom i w)))
    (ok : Legal u (atom i w)) (le : j ≤ i) :
    ∃ z, f.Reach src (ctrl u j (bare (u+1)) z) ∧ z ≤ u ∧
      z = (if j = i then value u w else u) := by
  obtain ⟨z,cs,eq,ez⟩ := expose (w:=w) (u:=u) le
  refine ⟨z,hx.cut cap (.slot eq (es:=[]) rfl (.empty _)),?_,ez⟩
  rw [ez]; split
  · exact value_le ok
  · exact le_rfl

/-- Reach the input to `LetterHeight.special` for every strictly smaller
writable letter. The source need not itself consist of a single column. -/
theorem ready_atom (cap : Cap f src) (a : Donors f u)
    (hx : f.Reach src (height u (atom i w))) (ok : Legal u (atom i w))
    {b : Letter} (valid : Legal u b) (lt : b < atom i w) :
    f.Reach src ((height u b).snoc (bare (u+1))) := by
  cases b using WithBot.recBotCoe with
  | bot =>
    obtain ⟨z,hz,le,_⟩ := expose_ctrl cap hx ok (Nat.zero_le i)
    exact via_zero cap a (Shell.one u) hz le
  | coe t =>
    obtain ⟨j,l,e⟩ : ∃ j l, (t : Letter) = atom j l := ⟨(ofLex t).1,(ofLex t).2,rfl⟩
    rw [e] at valid lt ⊢
    rw [atom_lt] at lt
    cases l using WithTop.recTopCoe with
    | top =>
      have less : j < i := lt.resolve_right (by simp)
      obtain ⟨z,cs,eq,_⟩ := expose (w:=w) (u:=u) (show j+1 ≤ i from less)
      rw [star]
      exact hx.cut cap (.slot (P:=.nil) eq (es:=[(z+1,.nil)]) rfl (.empty _))
    | coe v =>
      have vlt : v < u := WithTop.coe_lt_coe.mp
        ((legal_atom u j v).mp valid |>.resolve_left WithTop.coe_ne_top)
      obtain ⟨z,hz,le,ez⟩ := expose_ctrl cap hx ok (show j ≤ i by omega)
      have vz : v < z := by
        rw [ez]; split
        · have h : (v : Label) < w := (lt.resolve_left (by omega)).2
          cases w using WithTop.recTopCoe with
          | top => exact vlt
          | coe x => exact WithTop.coe_lt_coe.mp h
        · exact vlt
      exact via_zero cap a (Shell.pair u v) (add_sentinel cap a hz le vz) vlt.le

/-- Positive multiplicity guarantees a genuine final step, also at `k = 1`
with empty outer shell, where the step uses index zero. -/
theorem split {b : Expr} {P : Column} {p k : Nat} {l m : Letter}
    (a : Donors ⟨b,P,p+1⟩ u)
    (cap : Cap ⟨b,P,p+1⟩ (b.snoc (P.snoc (p+1) (height u l))))
    (hl : Legal u l) (hm : Legal u m) (lt : m < l) (hk : 0 < k) :
    TransGen Raw.Step (b.snoc (TBMS.Floor.refine P (p+1) (List.replicate k (height u m))))
      (b.snoc (P.snoc (p+1) (height u l))) := by
  cases l using WithBot.recBotCoe with
  | bot => exact (not_lt_bot lt).elim
  | coe t =>
    have ready := ready_atom (i:=(ofLex t).1) (w:=(ofLex t).2) cap a .refl hl hm lt
    refine TransGen.head' ⟨by simp [Frame.put],if P = .nil then k-1 else k,?_⟩ ready
    have len : b.columns.length = u := a.len
    have step := special b P p (height u m) k hk
    rw [len] at step
    exact step

#print axioms down_to
#print axioms add_sentinel
#print axioms via_zero
#print axioms ready_atom
#print axioms split
end R4Lower
