import R5ZStableYJoint
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop High
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance star hidden)
variable {w u t h d pre v x r z : Word} {g : Zones} {ds es ys xs bs : Blocks} {m n j : ℕ} {s : Tree}

def children (w : Word) (bs : Blocks) := (book w).high ++ bs.flatMap (fun d => (Named.scanAt (d.length+1) (tree d)).1)

theorem children_eq (i : LettersOK bs) : children w bs =
    (book w).high ++ bs.flatMap (fun d => Named.heads (tree d)) := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp i
    have h := List.append_cancel_left (as:=(book w).high) (ih b)
    rw [children,List.flatMap_cons,List.flatMap_cons,Named.scan (R5ZTreeSY.height (R5ZYFirst.native_iff.mpr a)),h]

theorem mem_children (i : LettersOK bs) : h ∈ children w bs ↔ Calls w bs h := by
  simp only [children_eq i,List.mem_append,List.mem_flatMap,Calls]

/-- 仅检查输出字母，未加入反演、词序或树上头的任何条件。 -/
def Read (w : Word) (bs : Blocks) := RealHead w ∧ promote w = some (book w,bs) ∧ LettersOK bs

theorem charged_read (a : Stage w u v ys xs) (i : Internal (4 :: u)) : ∃ bs, Read w bs := by
  obtain ⟨_,_,g,_,_,_,k⟩ := charged_result a i
  exact ⟨_,a.head,g,fun _ m => R5ZYFirst.native_iff.mp (k _ m).1⟩

theorem frame_read (a : Stage w u v ys xs) (f : Frame u v xs ds) (i : NeedCap v ds → Internal (4 :: v)) :
    Read w (topped v ds) := by
  refine ⟨a.head,?_,fun _ m => R5ZYFirst.native_iff.mp (f.native i _ m)⟩
  simp only [promote,a.price,Option.bind_eq_bind,Option.bind_some,a.body,f.exec.1];rfl

theorem checked_drop (r : Read w bs) (n : stable w = false) (k : h ∈ children w bs) :
    RealHead h ∧ rank h < rank w := descend r.1 n r.2.1 r.2.2 ((mem_children r.2.2).mp k)

def Edge (h w : Word) := stable w = false ∧ ∃ bs, Read w bs ∧ h ∈ children w bs

theorem edge_lt (a : Edge h w) : RealHead h ∧ rank h < rank w := by
  obtain ⟨n,_,r,k⟩ := a;exact checked_drop r n k

theorem wf : WellFounded Edge := Subrelation.wf (fun a => (edge_lt a).2) (measure rank).wf

theorem pathBound (a : ℕ → Word) (n : ℕ) (k : ∀ i < n, Edge (a (i+1)) (a i)) :
    rank (a n) + n ≤ rank (a 0) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := (edge_lt (k n (Nat.lt_succ_self _))).2
    have := ih (fun i h => k i (by omega));omega

def Readable := ∀ w, RealHead w → stable w = false → ∃ bs, Read w bs

def Remaining := ∀ w u v ys xs, Stage w u v ys xs → (book w).high ≠ [] → ¬ LastPacket w → Internal (4 :: u)

theorem readable (k : Remaining) : Readable := by
  intro w a _
  obtain ⟨_,_,_,_,q⟩ := stage a
  apply charged_read q
  by_cases p : (book w).high = []
  · exact plain_internal q p
  by_cases r : LastPacket w
  · exact terminal_internal q r
  exact k _ _ _ _ _ q p r

inductive Finishes : Word → Prop where
  | stop {w : Word} : RealHead w → stable w = true → Finishes w
  | step {w : Word} {bs : Blocks} : stable w = false → Read w bs →
      (∀ h ∈ children w bs, Finishes h) → Finishes w

theorem terminates (v : Readable) (a : RealHead w) : Finishes w := by
  induction w using wf.induction with
  | h w ih =>
    cases f : stable w with
    | true => exact .stop a f
    | false =>
      obtain ⟨bs,r⟩ := v w a f
      refine .step f r ?_
      intro h k
      have e : Edge h w := ⟨f,bs,r,k⟩
      exact ih h e (edge_lt e).1

theorem terminates_of_internal (k : Remaining) (a : RealHead w) : Finishes w :=
  terminates (readable k) a
end R5ZStableY
