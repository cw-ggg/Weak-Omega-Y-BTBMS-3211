import R5ZRaisedBTLocal
/-! 从实头整表到普通双裸词，含空词。 -/
set_option maxHeartbeats 2100000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZTreeBT (depth book lowerHead raiseHead)
open R5ZPaste (check check_iff accepts accepts_iff)
open R5ZBTMaterial (TableTest)
variable {d e y z a : Forest} {b : Book} {n : ℕ} {w : List Forest}

def Valid (w : List Forest) := w = [] ∨ Image w

def admitWord (w : List Forest) := w.isEmpty || accepts w

theorem admitWord_iff : admitWord w = true ↔ Valid w := by
  simp only [admitWord,Bool.or_eq_true,List.isEmpty_iff,accepts_iff,Valid]

theorem valid_iff : Valid w ↔ Desc w ∧ (∀ a ∈ w, Supplied a) ∧ TableTest w := by
  cases w with
  | nil => simp [Valid,Desc,TableTest]
  | cons => simp [Valid,R5ZBTFirst.ordinary_image]

theorem Valid.decode (u : Valid w) : check (joinLetters w) = true ∧
    Strong (joinLetters w) ∧ scanLetters (joinLetters w) = w := by
  rw [check_iff]
  rcases u with rfl|⟨x,h,rfl⟩
  · obtain ⟨a,k,s⟩ := R5ZBTAdmit.root_exists
    exact ⟨⟨a,k.symm⟩,by rw [k] at s;exact s,rfl⟩
  rw [join_scan h.1];exact ⟨⟨x,rfl⟩,h.1,rfl⟩

theorem readable (s : Strong y) : Local y ↔
    Valid (scanLetters y) ∧ joinLetters (scanLetters y) = y := by
  rw [local_iff,check_iff]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨?_,join_scan s⟩
    by_cases h : x.val.val = rootBT
    · left;rw [h];rfl
    exact .inr ⟨x,⟨s,h⟩,rfl⟩
  rintro ⟨u,k⟩;rw [← k];exact check_iff.mp u.decode.1

def demoteWord (n : ℕ) (b : Book) (w : List Forest) := lowerHead n b (joinLetters w)

def word (d : Forest) := (raiseHead d).map scanLetters

theorem Raised.read (r : Raised b d y) (u : RealHead d) (v : Local y) :
    Valid (scanLetters y) ∧ joinLetters (scanLetters y) = y ∧
    demoteWord (depth d) b (scanLetters y) = some d ∧ (scanLetters y = [] ↔ d.cols.tail = []) := by
  obtain ⟨s,p⟩ := r.strong u
  obtain ⟨h,k⟩ := (readable s).mp v
  refine ⟨h,k,by rw [demoteWord,k,r.lower],?_⟩
  rw [← p];constructor
  · intro a;rw [← k,a];rfl
  intro a;rw [a];rfl

theorem Raised.word_order (l : Raised b d y) (r : Raised b e z)
    (u : RealHead d) (t : RealHead e) (a : Local y) (g : Local z) :
    d < e ↔ scanLetters y < scanLetters z := by
  rw [local_iff,check_iff] at a g
  obtain ⟨x,rfl⟩ := a;obtain ⟨j,rfl⟩ := g
  rw [l.compare r,scan_rank (l.strong u).1 (r.strong t).1,R5TriProbe.compare]

theorem Valid.trees (v : Valid w) (m : a ∈ w) :
    R5ZTreeBT.pack (R5ZTreeBT.width a+1) (R5ZTreeBT.tree a) = a ∧
    ∀ h ∈ R5Z.Cantor.Named.heads (R5ZTreeBT.tree a), RealHead h := by
  have u := (valid_iff.mp v).2.1 a m
  exact ⟨R5ZTreeBT.pack_tree u,R5ZTreeBT.all_real u⟩
end R5ZRaisedBT
