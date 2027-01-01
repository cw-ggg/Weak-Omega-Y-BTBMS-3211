import R5ZYRestoreJoin
import R5ZCantorDirect

/-! 对任意原始块列检查原生 ε 像。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.YRestore
open OmegaY.Expansion Dynamics
open OmegaY.Normalization (generated_rank rank)
open Ordinal hiding zero
open scoped Ordinal
open Letter Letter.SupportY Cantor
variable {s t : Expr} {bs cs : Blocks} {w : Word}

/-- 只看正规式的最外层构造子。 -/
def singleLeaf : Form Word → Bool
  | .atom _ => true
  | _ => false

theorem singleLeaf_iff {f : Form Word} (h : Normal Y.score f) :
    singleLeaf f = true ↔ ω ^ val Y.score f = val Y.score f := by
  cases h with
  | empty => exact iff_of_false (by simp [singleLeaf]) (Normal.empty (r:=Y.score) |>.rise (by intro _ e;cases e)).ne'
  | leaf e => exact iff_of_true rfl e
  | add a b k l => exact iff_of_false (by simp [singleLeaf]) ((Normal.add a b k l).rise (by intro _ e;cases e)).ne'

/-- 先查原生标准性，再判断是否为单个 ε 叶。 -/
def epsilon (w : Word) : Bool := Weak.valid w && singleLeaf (Cantor.Direct.cnf w).term

theorem generated_leaf (x : GeneratedExpr) :
    singleLeaf (Cantor.Direct.cnf (Roots.raw x)).term = true ↔ Epsilon x.val := by
  obtain ⟨h,v⟩ := Cantor.Direct.read x
  rw [singleLeaf_iff h,v,Epsilon,generated_rank x,and_iff_right x.property]

theorem epsilon_iff : epsilon w = true ↔ ∃ s : Expr, s.val = w ∧ Epsilon s := by
  rw [epsilon,Bool.and_eq_true,Weak.valid_iff]
  constructor
  · rintro ⟨⟨x,rfl⟩,k⟩
    exact ⟨_,rfl,(generated_leaf x).mp k⟩
  rintro ⟨s,rfl,e⟩
  exact ⟨⟨⟨s,e.1⟩,rfl⟩,(generated_leaf ⟨s,e.1⟩).mpr e⟩

/-- 原生检查与逐字重编码，两项都必须通过。 -/
def accepts (bs : Blocks) (w : Word) : Bool := epsilon w && decide (LetterRun.entry w = bs)

def check (bs : Blocks) : Bool := accepts bs (restoreY bs)

def read? (bs : Blocks) : Option Word :=
  let w := restoreY bs
  if accepts bs w then some w else none

theorem accepts_iff : accepts bs w = true ↔ ∃ s : Expr, s.val = w ∧ Epsilon s ∧ Entry s bs := by
  rw [accepts,Bool.and_eq_true,epsilon_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s,rfl,e⟩,f⟩
    exact ⟨s,rfl,e,(LetterRun.graph e).mp f⟩
  rintro ⟨s,rfl,e,f⟩
  exact ⟨⟨s,rfl,e⟩,(LetterRun.graph e).mpr f⟩

theorem check_iff : check bs = true ↔ Admissible bs := by
  rw [check,accepts_iff]
  constructor
  · rintro ⟨_,_,e,f⟩;exact (entry_spec e f).2.2.2
  intro h
  obtain ⟨s,⟨e,f⟩,_⟩ := entry_image.mp h
  exact ⟨s,(restore_entry e f).symm,e,f⟩

theorem check_native : check bs = true ↔ Check bs := check_iff.trans checked.symm

theorem image : check bs = true ↔ ∃! s : Expr, Epsilon s ∧ LetterRun.entry s.val = bs :=
  check_iff.trans LetterRun.image

theorem read_iff : read? bs = some w ↔ ∃ s : Expr, s.val = w ∧ Epsilon s ∧ Entry s bs := by
  rw [←accepts_iff]
  change (if check bs then some (restoreY bs) else none) = some w ↔ _
  constructor
  · split
    · next e => intro g;rw [←Option.some.inj g];exact e
    intro g;cases g
  intro a
  obtain ⟨s,rfl,e,f⟩ := accepts_iff.mp a
  rw [if_pos (check_iff.mpr (entry_spec e f).2.2.2),restore_entry e f]

theorem read_leaf : read? bs = some s.val ↔ Leaf bs s := by
  rw [read_iff,leaf_inverse]
  exact ⟨fun ⟨t,y,p⟩ => (show t = s from Subtype.ext y) ▸ p,fun p => ⟨_,rfl,p⟩⟩

theorem read_restore : read? bs = some s.val ↔ Check bs ∧ RestoreY bs s :=
  read_leaf.trans checked_restore.symm

theorem read_none : read? bs = none ↔ ¬Admissible bs := by
  change (if check bs then some (restoreY bs) else none) = none ↔ _
  rw [←check_iff]
  split <;> simp_all

theorem readback_checked (e : Epsilon s) : read? (LetterRun.entry s.val) = some s.val :=
  read_iff.mpr ⟨s,rfl,e,LetterRun.correct e⟩

theorem order (h : Admissible bs) (k : Admissible cs) :
    Before bs cs ↔ restoreY bs < restoreY cs := by
  obtain ⟨_,⟨e,f⟩,_⟩ := entry_image.mp h
  obtain ⟨_,⟨a,b⟩,_⟩ := entry_image.mp k
  rw [restore_entry e f,restore_entry a b]
  exact (entry_order e a f b).symm

end R5Z.YRestore
