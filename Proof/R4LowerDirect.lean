import R4LowerSame

/-! Unconditional physical splitting from a generated, shaped expression.
This proof uses only the structural prefix lemmas in `R4PrefixInner`. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Prefix (generated)
open WeakE.Cover (Shape)
open Relation

variable {u j i z : Nat} {f : Frame} {s : Column} {src : Expr} {w : Label}

theorem FinalShell.one (u : Nat) : FinalShell u (bare (u+1)) :=
  ⟨Shell.one _,[],rfl,by simp [R4Prefix.Ctx.Below]⟩

theorem FinalShell.pair {v : Nat} (h : v < u) : FinalShell u (two (u+1) (v+1)) :=
  ⟨Shell.pair _ _,[(v+1,.nil)],rfl,by simp [R4Prefix.Ctx.Below,h]⟩

theorem direct_finish (g : Generated src) (a : Base f u) (hs : FinalShell u s)
    (hx : f.Reach src (ctrl u j s z)) (hu : z ≤ u) :
    f.Reach src (((pile u j).snoc s).snoc (bare (u+1))) := by
  have zero := direct_down g a hs.toShell hx hu (Nat.zero_le z)
  have cut := direct_zero g a hs zero
  have step := cut.next (same_one a.len hs.toShell j)
  obtain ⟨es,e,bd⟩ := hs.small
  have ec : s.entries = (bare (u+1)).entries ++ es := e
  let b := (pile u j).snoc s
  have path := R4Prefix.inner_below (b:=f.b) (P:=f.P) (p:=f.p) (h:=b) (c:=bare (u+1))
    (generated g step) (by simp [bare]) ec (by rw [a.len]; exact bd)
  exact path.trans step

theorem direct_expose (g : Generated src) (hx : f.Reach src (height u (atom i w)))
    (ok : Legal u (atom i w)) (le : j ≤ i) :
    ∃ z, f.Reach src (ctrl u j (bare (u+1)) z) ∧ z ≤ u ∧
      z = (if j = i then value u w else u) := by
  obtain ⟨z,cs,eq,ez⟩ := expose (w:=w) (u:=u) le
  have path := R4Prefix.height (b:=f.b) (c:=f.P) (p:=f.p) (y:=ctrl u j (bare (u+1)) z)
    (generated g hx) ⟨cs,by rw [ctrl,Expr.columns,eq]; simp [two]⟩
  refine ⟨z,path.trans hx,?_,ez⟩
  rw [ez]; split
  · exact value_le ok
  · exact le_rfl

/-- Reach the input to `LetterHeight.special` for every strictly smaller
writable letter. The source need not itself consist of a single column. -/
theorem direct_ready (g : Generated src) (a : Base f u)
    (hx : f.Reach src (height u (atom i w))) (ok : Legal u (atom i w))
    {b : Letter} (valid : Legal u b) (lt : b < atom i w) :
    f.Reach src ((height u b).snoc (bare (u+1))) := by
  cases b using WithBot.recBotCoe with
  | bot =>
    obtain ⟨z,hz,le,_⟩ := direct_expose g hx ok (Nat.zero_le i)
    exact direct_finish g a (FinalShell.one u) hz le
  | coe t =>
    obtain ⟨j,l,e⟩ : ∃ j l, (t : Letter) = atom j l := ⟨(ofLex t).1,(ofLex t).2,rfl⟩
    rw [e] at valid lt ⊢
    rw [atom_lt] at lt
    cases l using WithTop.recTopCoe with
    | top =>
      have less : j < i := lt.resolve_right (by simp)
      obtain ⟨z,hz,le,_⟩ := direct_expose g hx ok (show j+1 ≤ i from less)
      rw [star]
      have cut := R4Prefix.inner_erase (b:=f.b) (P:=f.P) (p:=f.p) (h:=pile u (j+1))
        (c:=bare (u+1)) (r:=z+1) (generated g hz) (Shell.one u).ne (Shell.one u).2
        (by rw [a.len]; omega)
      exact cut.trans hz
    | coe v =>
      have vlt : v < u := WithTop.coe_lt_coe.mp
        ((legal_atom u j v).mp valid |>.resolve_left WithTop.coe_ne_top)
      obtain ⟨z,hz,le,ez⟩ := direct_expose g hx ok (show j ≤ i by omega)
      have vz : v < z := by
        rw [ez]; split
        · have h : (v : Label) < w := (lt.resolve_left (by omega)).2
          cases w using WithTop.recTopCoe with
          | top => exact vlt
          | coe x => exact WithTop.coe_lt_coe.mp h
        · exact vlt
      exact direct_finish g a (FinalShell.pair vlt) (direct_sentinel g a hz le vz) vlt.le

/-- Positive multiplicity guarantees a genuine final step, also at `k = 1`
with empty outer shell, where the step uses index zero. -/
theorem direct_split {b : Expr} {P : Column} {p k : Nat} {l m : Letter}
    (a : Base ⟨b,P,p+1⟩ u)
    (g : Generated (b.snoc (P.snoc (p+1) (height u l))))
    (hl : Legal u l) (hm : Legal u m) (lt : m < l) (hk : 0 < k) :
    TransGen Raw.Step (b.snoc (TBMS.Floor.refine P (p+1) (List.replicate k (height u m))))
      (b.snoc (P.snoc (p+1) (height u l))) := by
  cases l using WithBot.recBotCoe with
  | bot => exact (not_lt_bot lt).elim
  | coe t =>
    have ready := direct_ready (i:=(ofLex t).1) (w:=(ofLex t).2) g a .refl hl hm lt
    refine TransGen.head' ⟨by simp [Frame.put],if P = .nil then k-1 else k,?_⟩ ready
    have len : b.columns.length = u := a.len
    have step := special b P p (height u m) k hk
    rw [len] at step
    exact step

/-- §3 on an arbitrary shaped segment. No truncation or totality hypothesis. -/
theorem direct_shape {b : Expr} {P : Column} {p k : Nat} {l m : Letter}
    {X : WeakE.Segment} (shape : Shape X) (len : b.columns.length = u)
    (eq : X.val = b.snoc (P.snoc (p+1) (height u l)))
    (hl : Legal u l) (hm : Legal u m) (lt : m < l) (hk : 0 < k) :
    TransGen Raw.Step (b.snoc (TBMS.Floor.refine P (p+1) (List.replicate k (height u m)))) X.val := by
  have idx : X.val.columns[u]? = some (P.snoc (p+1) (height u l)) := by
    rw [eq,Expr.columns,← len]; exact List.getElem?_concat_length
  obtain ⟨_,read⟩ := (shape _ _ idx).1
  obtain ⟨hp,⟨_,hP⟩,fst⟩ := last_reads read
  have e := earlier_of_shape shape eq
  have a : Base ⟨b,P,p+1⟩ u :=
    ⟨donors e len hp hP fst,e,⟨_,hP⟩,hp,Nat.succ_pos _⟩
  have g := X.property.1
  rw [eq] at g ⊢
  exact direct_split a g hl hm lt hk

#print axioms direct_finish
#print axioms direct_ready
#print axioms direct_split
#print axioms direct_shape
end R4Lower
