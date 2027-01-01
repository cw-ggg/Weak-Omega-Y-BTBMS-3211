import R5ZFullPairRankCofinal
import R5ZQueryCutPair
/-! 只比较严格较小的合格字母串。两条嵌入互不要求逆，也不在边界调用。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZFullPairRank
open R5Z.Cantor R5Z.Cantor.Queries
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S : α → Prop} {T : β → Prop} {read : List α → α} {load : List β → β}
variable {x d : α} {y e : β}

def Below (S : α → Prop) (d : α) (a : α) := S a ∧ a < d

def Lower (q : Queries α) (S : α → Prop) (d : α) := {w : List α // q.ValidBlocks S w ∧ w < [d]}

def Fits (q : Queries α) (S : α → Prop) (d : α) (r : Queries β) (T : β → Prop) (e : β) :=
  ∃ f : Lower q S d → Lower r T e, ∀ i j, i.val < j.val → (f i).val < (f j).val

theorem below_iff {w : List α} (h : q.ValidBlocks S w) :
    w < [d] ↔ ∀ a ∈ w, Below S d a := by
  obtain ⟨ne,v,o,_⟩ := h
  cases w with
  | nil => contradiction
  | cons x xs =>
    constructor
    · intro l a m
      have u : x < d := by
        change List.Lex (· < ·) _ _ at l
        cases l with
        | rel h => exact h
        | cons h => cases h
      refine ⟨v _ m,?_⟩
      rcases List.mem_cons.mp m with rfl|i
      · exact u
      exact ((List.pairwise_cons.mp o).1 _ i).trans_lt u
    intro f;exact List.Lex.rel (f _ List.mem_cons_self).2

theorem cut : SupplyCut S (Below S d) :=
  ⟨fun _ h => h.1,fun _ _ a b l => ⟨a,l.trans b.2⟩⟩

variable (a : q.Alphabet N S read) (b : r.Alphabet M T load)
  (u : Fixed N x) (v : Fixed M y) (l : q.blocks x = [d]) (m : r.blocks y = [e])
include a b u v l m

theorem fits_iff : Fits q S d r T e ↔ N.score x ≤ M.score y := by
  have left (i : Lower q S d) : Fixed N (read i.val) ∧ q.blocks (read i.val) = i.val ∧
      N.score (read i.val) < N.score x := by
    obtain ⟨h,g⟩ := a.install i.property.1
    exact ⟨h,g,(a.lt _ _ h u).mpr (by rw [g,l];exact i.property.2)⟩
  constructor
  · rintro ⟨f,h⟩
    have bound (i : Lower q S d) : N.score (read i.val) ≤ M.score (load (f i).val) := by
      induction i using (InvImage.wf (fun i : Lower q S d => N.score (read i.val)) wellFounded_lt).induction with
      | h i ih =>
        have t := left i
        obtain ⟨w,g⟩ := b.install (f i).property.1
        apply le_of_not_gt
        intro p
        obtain ⟨z,eq,_⟩ := N.fixed u
        obtain ⟨j,c⟩ := N.initial z _ ((p.trans t.2.2).le.trans (by rw [←eq,N.read]))
        have e' := (N.read j).trans c
        have j' : Fixed N (N.raw j) := by rw [Fixed,e'];exact w
        let j0 : Lower q S d := ⟨q.blocks (N.raw j),a.valid j',by
          rw [←l];exact (a.lt _ _ j' u).mp (e'.trans_lt (p.trans t.2.2))⟩
        have q0 : N.score (read j0.val) = _ := (congrArg N.score (a.back _ j')).trans e'
        have lt := q0.trans_lt p
        obtain ⟨w',g'⟩ := b.install (f j0).property.1
        have z0 := h j0 i (by rw [← (left j0).2.1,←t.2.1];exact (a.lt _ _ (left j0).1 t.1).mp lt)
        exact (ih j0 lt).not_gt (((b.lt _ _ w' w).mpr (by rw [g',g];exact z0)).trans_eq q0.symm)
    apply le_of_not_gt
    intro p
    obtain ⟨z,eq,_⟩ := N.fixed u
    obtain ⟨j,c⟩ := N.initial z _ (p.le.trans (by rw [←eq,N.read]))
    have e' := (N.read j).trans c
    have j' : Fixed N (N.raw j) := by rw [Fixed,e'];exact v
    let i : Lower q S d := ⟨q.blocks (N.raw j),a.valid j',by
      rw [←l];exact (a.lt _ _ j' u).mp (e'.trans_lt p)⟩
    obtain ⟨w,g⟩ := b.install (f i).property.1
    have h0 := (b.lt _ _ w v).mpr (by rw [m,g];exact (f i).property.2)
    exact (bound i).not_gt (h0.trans_eq ((congrArg N.score (a.back _ j')).trans e').symm)
  intro p
  have exist (i : Lower q S d) : ∃ j : Lower r T e, M.score (load j.val) = N.score (read i.val) := by
    obtain ⟨t,_,lt⟩ := left i
    obtain ⟨z,eq,_⟩ := M.fixed v
    obtain ⟨j,c⟩ := M.initial z _ ((lt.trans_le p).le.trans (by rw [←eq,M.read]))
    have e' := (M.read j).trans c
    have j' : Fixed M (M.raw j) := by rw [Fixed,e'];exact t
    refine ⟨⟨r.blocks (M.raw j),b.valid j',?_⟩,(congrArg M.score (b.back _ j')).trans e'⟩
    rw [←m];exact (b.lt _ _ j' v).mp (e'.trans_lt (lt.trans_le p))
  choose f hf using exist
  refine ⟨f,?_⟩
  intro i j t
  obtain ⟨h,g⟩ := b.install (f i).property.1
  obtain ⟨h',g'⟩ := b.install (f j).property.1
  rw [←g,←g',← b.lt _ _ h h',hf,hf,a.lt _ _ (left i).1 (left j).1,(left i).2.1,(left j).2.1];exact t

/-- 只需在严格下方的供应字母上验证局部保序与支撑条件。 -/
theorem block_bound {g : BlockMap α β}
    (h : q.BlockLaw N (Below S d) r M (Below T e) g) : N.score x ≤ M.score y := by
  apply le_of_not_gt
  intro p
  obtain ⟨z,eq,_⟩ := N.fixed u
  obtain ⟨j,c⟩ := N.initial z _ (p.le.trans (by rw [←eq,N.read]))
  have e' := (N.read j).trans c
  have j' : Fixed N (N.raw j) := by rw [Fixed,e'];exact v
  have w := (below_iff (d:=d) (a.valid j')).mp (by
    rw [←l];exact (a.lt _ _ j' u).mp (e'.trans_lt p))
  obtain ⟨ok,sub⟩ := h.cut_success a b cut cut j' w
  obtain ⟨t,k,f,_⟩ := ok.done
  have z0 := (below_iff (b.valid f)).mpr (sub _ k)
  rw [← m,← b.lt _ _ f v] at z0
  exact (h.cut_dominates a b cut cut j' w _ k).not_gt (z0.trans_eq e'.symm)

omit a b u v l m in
theorem two_sides {w d : Weak.Word} {k : ℕ} {p : Bool} (s : Single w d) :
    R5Translator.EqualRank w (target k p) ↔
    Fits weak R5ZYFirst.Native d ordinary R5ZSupportBT.Supplied (headB k p) ∧
    Fits ordinary R5ZSupportBT.Supplied (headB k p) weak R5ZYFirst.Native d := by
  rw [fits_iff words forests s.fixed (fixedB k p) s.blocks (blocksB k p),
    fits_iff forests words (fixedB k p) s.fixed (blocksB k p) s.blocks,←le_antisymm_iff]
  obtain ⟨z,h,_⟩ := Y.fixed s.fixed
  rw [eq_iff (s:=z) h (raw k p),← h,← raw,Y.read,b_score];rfl
end R5ZFullPairRank
