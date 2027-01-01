import R5ZYRestoreAnchor
import R5ZSupportY
import R5ZLetterRun
import R5ZCrownThin

/-! 扫描整片弱区、逐块裁剪、等帽跳一枚和回冠。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.YRestore
open OmegaY.Normalization (normal)
open OmegaY.Expansion Dynamics
open Letter Letter.SupportY
variable {s t a : Expr} {d : Word} {bs cs : Blocks}

/-- 取首锚和各整片弱区材料的字典序最大值，再裁剪连续合格的根块。 -/
def support (d : Word) : Word := finish d (best d (anchorY d))

theorem support_eq (h : RunSupport d a) : support d = a.val := by
  obtain ⟨r,p,e⟩ := h
  rw [support,anchor_eq p,e]

theorem member_anchor (h : Admissible bs) (m : d ∈ bs) : anchorY d = a.val ↔ AnchorY d a := by
  obtain ⟨_,⟨⟨r,p,_⟩,_⟩,_⟩ := member_run h m
  exact ⟨fun y => (show r = a from Subtype.ext ((anchor_eq p).symm.trans y)) ▸ p,anchor_eq⟩

theorem member_support (h : Admissible bs) (m : d ∈ bs) :
    support d = a.val ↔ RunSupport d a := by
  obtain ⟨r,⟨p,_⟩,_⟩ := member_run h m
  exact ⟨fun y => (show r = a from Subtype.ext ((support_eq p).symm.trans y)) ▸ p,support_eq⟩

theorem member_trace (h : Admissible bs) (m : d ∈ bs) :
    support d = a.val ↔ Trace d a := (member_support h m).trans (trace_iff (h.1 _ m)).symm

theorem head_level (h : Admissible (d :: bs)) : support d = a.val ↔ Level d a :=
  (member_support h List.mem_cons_self).trans (actual_level h)

theorem head_eq (e : Epsilon s) (f : Entry s (d :: bs)) (g : DirectStrong s t) :
    support d = (headWord t).val := support_eq (actual_head e f g)

def jump (a d : Word) : Bool := decide (a ≠ [1,2]) && decide (LetterRun.capY a = d)

def joinLetters : Blocks → Word
  | [] => [1,2]
  | d :: ds =>
    let a := support d
    a ++ (if jump a d then ds else d :: ds).flatten

theorem jump_iff (h : Admissible (d :: bs)) (r : RunSupport d a) :
    jump a.val d = true ↔ Jump a d := by
  rw [jump,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact and_congr_right fun k => LetterRun.capY_graph (((actual_level h).mp r).1.resolve_left k).1

theorem join_eq (h : Admissible bs) (g : JoinY bs s) : joinLetters bs = s.val := by
  cases bs with
  | nil => exact g.symm
  | cons d ds =>
    obtain ⟨a,r,b⟩ := g
    rw [joinLetters,support_eq r]
    rcases b with ⟨k,y⟩|⟨k,y⟩
    · rw [if_pos ((jump_iff h r).mpr k),y]
    rw [if_neg (mt (jump_iff h r).mp k),y]

theorem join_graph (h : Admissible bs) : joinLetters bs = s.val ↔ JoinY bs s := by
  obtain ⟨t,j,_⟩ := h.2.2
  have p := (join_actual h).mpr j
  exact ⟨fun y => (show t = s from Subtype.ext ((join_eq h p).symm.trans y)) ▸ p,join_eq h⟩

theorem join_entry (e : Epsilon s) (f : Entry s bs) : joinLetters bs = StrongRun.strong s.val := by
  have h := (entry_spec e f).2.2.2
  obtain ⟨t,g,v⟩ := f
  obtain ⟨u,k,_⟩ := (loop_inverse e).mp g
  rw [StrongRun.strong_eq e ((direct_strong e).mp g)]
  exact join_eq h ((join_actual h).mpr (letters_join u k ((direct_letters u).mp v)))

def restoreY (bs : Blocks) : Word := CrownThin.crown (joinLetters bs)

theorem crown_loop (u : Strong t) (k : Relative t) :
    CrownThin.crown t.val = s.val ↔ Loop t s := by
  rw [CrownThin.crownMap (.inr u.toThin) k,CrownThin.block_iff (Thin.Head.block (.inr u)) k]
  exact ⟨fun y => Subtype.ext y.symm,fun y => congrArg Subtype.val y.symm⟩

theorem restore_entry (e : Epsilon s) (f : Entry s bs) : restoreY bs = s.val := by
  rw [restoreY,join_entry e f]
  obtain ⟨t,g,_⟩ := f
  rw [StrongRun.strong_eq e ((direct_strong e).mp g)]
  obtain ⟨u,k,b⟩ := (loop_inverse e).mp g
  exact (crown_loop u k).mpr b

theorem restore_graph (h : Admissible bs) : restoreY bs = s.val ↔ RestoreY bs s := by
  rw [actual_iff h]
  obtain ⟨t,⟨e,f⟩,_⟩ := entry_image.mp h
  exact ⟨fun y => (show t = s from Subtype.ext ((restore_entry e f).symm.trans y)) ▸ And.intro e f,
    fun ⟨k,g⟩ => restore_entry k g⟩

theorem readback (e : Epsilon s) : restoreY (LetterRun.entry s.val) = s.val :=
  restore_entry e (LetterRun.correct e)

theorem writeback (h : Admissible bs) : LetterRun.entry (restoreY bs) = bs := by
  obtain ⟨_,⟨e,f⟩,_⟩ := entry_image.mp h
  rw [restore_entry e f];exact (LetterRun.graph e).mpr f

end R5Z.YRestore
