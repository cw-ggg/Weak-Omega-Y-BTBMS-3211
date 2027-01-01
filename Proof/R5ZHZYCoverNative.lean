import R5ZFullPairRankSpectrum
/-! 固定层 1，严格前驱在原生子树与经核验历史中的坐标。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZHZYCover
open R5WCode R5WReselectReview R5WEqualityWindow R5ZFullPairRank
open R5PointAnchor (code child gen smaller)
open R4Validity (enc lt_iff generated_of_std reachable)
open TBMS.Native TBMSY.BTBMS.NER
open OmegaY.PTO.Gap
noncomputable section

def extra := (R5WReselectSend.check (base 1)).and (R5WSiblings.unitCheck 1)
def decoder := R5WReselectReview.extend extra

theorem linear : decoder.Linear := (extended extra).2.1

theorem safe : decoder.SafeWords 2 := by
  obtain ⟨c,l,v,e⟩ := extended extra
  apply (safe_iff_send c l v).mpr
  intro U V M _ R X
  letI := Thin.Canonical.numOrder M.toHeadData
  exact R5WReselect.Paid.sendProof (base 1) decoder _ e V M R X _

def programs := decoder.link.choose
def guardTest := Classical.choice programs.protect
def full := programs.guard guardTest

theorem valid : AllModels 2 full.dom full.rel :=
  Decoder.models decoder.link.choose_spec guardTest safe

theorem stops : Acc Raw.Step (WeakE.Fn 1) := full.stops valid (total_check 1)

def branch (k b : ℕ) := child (dst k true) b

theorem spelling (k b : ℕ) : (branch k b).val.val = slots k b := special k b

theorem below_one (k b : ℕ) : ExprLt (code (branch k b)) (WeakE.Fn 1) := by
  have f : enc (term 1).val = WeakE.Fn 1 := R4Validity.read_eq _
  rw [← f,code,lt_iff]
  have t := (R5TriProbe.compare _ _).mp ((smaller (live k true).ne b).trans (between k).2.2)
  exact t.trans ((R5TriProbe.children 1 (k+1)).2.trans (R5TriProbe.upper 1))

theorem path (k b : ℕ) : Relation.TransGen Raw.Step (code (branch k b)) (WeakE.Fn 1) :=
  reachable stops (WeakE.generatedFn 1) (gen _) (below_one k b)

theorem subtree (k b : ℕ) (x : BTBMS.Std) : BTBMS.Std.lt x (branch k b).val ↔
    Relation.TransGen Raw.Step (enc x.val) (enc (slots k b)) := by
  rw [← spelling]
  constructor
  · exact fun h => reachable (stops.inv_of_transGen (path k b)) (gen _) (generated_of_std x.property)
      ((lt_iff _ _).mpr h)
  exact fun h => (lt_iff _ _).mp (path_lt h (gen _))

abbrev Earlier (k b : ℕ) := {x : BTBMS.Std // BTBMS.Std.lt x (branch k b).val}

theorem witnessed {k b : ℕ} (x : Earlier k b) :
    ∃ i, 0 < i ∧ R5WCode.read 1 (check 1) i = some (enc x.val.val) := by
  have t := (subtree k b x.val).mp x.property
  rw [← spelling] at t
  have w := t.trans (path k b)
  exact positive_iff.mpr ⟨w,total_check 1 _ w⟩

def history {k b : ℕ} (x : Earlier k b) := Nat.find (witnessed x)

theorem history_spec {k b : ℕ} (x : Earlier k b) :
    0 < history x ∧ R5WCode.read 1 (check 1) (history x) = some (enc x.val.val) :=
  Nat.find_spec (witnessed x)

theorem output {k b : ℕ} (x : Earlier k b) :
    physical 1 (history x) = Encodable.encode (enc x.val.val) := by
  rw [physical,word_eq (history_spec x).2]

theorem compare {k b : ℕ} (x y : Earlier k b) :
    R5WCode.earlier 1 (check 1) (history x) (history y) ↔ pred (branch k b).val x y := by
  rw [R5WCode.earlier,word_eq (history_spec x).2,word_eq (history_spec y).2,lt_iff]
  refine ⟨?_,Or.inl⟩
  rintro (l|⟨e,t⟩)
  · exact l
  have h : x = y := Subtype.ext (Subtype.ext (R4Validity.enc_injective e))
  exact ((congrArg history h).not_lt t).elim

end
end R5ZHZYCover
