import R5ZYFirstChunk
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYFirst
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 所有根块都严格较小。直接锚落败时同样适用。 -/
theorem chunks_lt (b : Internal w) (a : AnchorY w s) (mem : c ∈ chunks s) : c < w := by
  obtain ⟨_,k,t,raw,f⟩ := permitted_data (domain.mpr b) a
  obtain ⟨d₀,u,e,q⟩ := b
  obtain rfl := Subtype.ext (raw.trans e.symm)
  have h := k.resolve_left (by intro g;rw [chunks,g] at mem;contradiction)
  obtain ⟨j,p,z,_⟩ := decompose h
  obtain ⟨v,l,r⟩ := List.append_of_mem mem
  obtain ⟨cs,rfl,_⟩ := p _ mem
  let H := (headWord s).val ++ v.flatten
  have width : 2 ≤ H.length := by simp [H,j]
  have eq : s.val = H ++ 4 :: (cs ++ l.flatten) := by
    rw [z,r,List.flatten_append,List.flatten_cons];simp [H]
  let t' := Dynamics.take s H.length
  have pre : t'.val = H := by change s.val.take _ = _;rw [eq,List.take_left]
  have high : BaseStrong t' := by
    rcases width.eq_or_lt with r'|r'
    · obtain ⟨_,y⟩ := h.start
      left;change s.val.take _ = _;rw [←r',y];rfl
    exact .inr (h.take r' (by rw [len,eq];simp))
  have g := suffix d₀ raw q f h high (l:=cs ++ l.flatten) (by rw [pre];exact eq)
  exact lt_of_le_of_lt (pre_le (show 4 :: cs <+: 4 :: (cs ++ l.flatten) from ⟨l.flatten,rfl⟩)) g

theorem anchor (b : Internal w) : AnchorCheck w := by
  intro s a y
  exact ⟨head_relative (winner_relative b a y),fun c cs e => chunks_lt b a (by rw [e];exact List.mem_cons_self)⟩

theorem first (b : Internal w) (_ : Strict [w]) : AnchorCheck w := anchor b

theorem support_max (p : Permitted w) (h : RunSupport w t) :
    ∃ cs, Code t cs ∧ IsGreatest {v | ActualCut w v} (above w cs) :=
  strict_actual p h (anchor (domain.mp p))

theorem admissible_iff : Admissible (w :: bs) ↔
    (∀ c ∈ w :: bs, Internal c) ∧ Sorted (w :: bs) ∧ Strict (w :: bs) := by
  refine ⟨fun h => ⟨fun _ m => member_internal h m,h.2.1,strict_of_admissible h⟩,?_⟩
  exact fun h => (criterion_of_anchor (anchor (h.1 _ List.mem_cons_self))).mpr h

theorem strict_cnf (b : ∀ w ∈ bs, Internal w) : Strict bs ↔
    ∀ w ∈ bs, ∀ z, CnfLeaf w z → Before (LetterRun.entry z) bs := by
  exact forall_congr' (fun _ => forall_congr' fun h => forall_congr' fun _ =>
    imp_congr (cnf_iff (b _ h)).symm Iff.rfl)

theorem entry_iff : (∃! s, Epsilon s ∧ Entry s (w :: bs)) ↔
    (∀ c ∈ w :: bs, Internal c) ∧ Sorted (w :: bs) ∧
    ∀ c ∈ w :: bs, ∀ z, CnfLeaf c z → Before (LetterRun.entry z) (w :: bs) := by
  rw [←entry_image,admissible_iff]
  exact and_congr_right (fun b => and_congr_right (fun _ => strict_cnf b))

theorem permitted_iff : Admissible (w :: bs) ↔
    (∀ c ∈ w :: bs, Permitted c) ∧ Sorted (w :: bs) ∧ Strict (w :: bs) := by
  simp only [domain,admissible_iff]

theorem start_iff (b : Internal w) (h : RunSupport w t) : Start w t ↔ Strict [w] := by
  rw [←single_iff b h,admissible_iff]
  exact and_iff_right (fun _ h => (List.mem_singleton.mp h).symm ▸ b) |>.trans
    (and_iff_right (List.pairwise_singleton _ _))

end R5ZYFirst
