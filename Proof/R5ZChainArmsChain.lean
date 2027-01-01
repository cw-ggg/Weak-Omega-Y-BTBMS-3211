import R5ZChainArmsInstance

/-! 普通侧只保留固定的短价字。顶价覆盖第 3 列以后全部相邻跳。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WeakE.Cover WeakE.Cover.Search WordPrice
open R5ZChain.HZY
open WeakE (Segment)
open Cap (label)
variable {X Y : Segment} {x c p i j n k : ℕ} {w : List Letter}

abbrev high (p : ℕ) := [label p,label p]
abbrev top := high 2
abbrev guardPrice := [label 3]
abbrev middle := [label 2,label 1]

theorem label_lt : label i < label j ↔ i < j := by
  rw [Cap.label,Cap.label,LetterHeight.atom_lt];simp

theorem high_mono (l : i ≤ j) : high i ≤ high j := by
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  exact (List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr l))).le

theorem top_guard : top < guardPrice := List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr (by decide)))

theorem middle_top : middle < top := List.cons_lt_cons_self.mpr
  (List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr (by decide))))

theorem budget_guard (h : 3 < x) : Budget x top guardPrice := by
  refine ⟨List.pairwise_singleton _ _,by simp,LetterHeight.bot_lt _ _,top_guard,by simp [Desc],?_⟩
  intro z m;simp at m;rw [m];exact Cap.legal (by omega)

theorem budget_top (h : 2 < x) : Budget x middle top := by
  refine ⟨by simp [Desc],by simp,LetterHeight.bot_lt _ _,middle_top,?_,?_⟩
  · exact List.pairwise_cons.mpr ⟨fun z l => by rw [List.mem_singleton.mp l];exact (label_lt.mpr (by decide)).le,
      List.pairwise_singleton _ _⟩
  intro z m;simp at m;rcases m with rfl|rfl <;> exact Cap.legal (by omega)

theorem small_top (l : 2 ≤ j) : Small top j := fun z m => by
  simp at m;rw [m];exact Cap.legal (by omega)

theorem cap_head (e : X.val = Cap.prefixB n) (l : i < n) : Head X (i+1) i (high i) := by
  have a : X.val.columns[i+1]? = some (Cap.pair (i+1) i) := by
    rw [e,Cap.cols,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_eq_getElem (by simp [l]),List.getElem_range];rfl
  have m : Valid (i+1) (label i) := Cap.legal (Nat.lt_succ_self _)
  refine ⟨Nat.lt_succ_self _,_,_,_,_,a,Reads.add .nil (Nat.lt_succ_self _) (fun _ => rfl) m,m,?_,?_⟩
  · rw [LetterBridge.height_eq];exact List.prefix_refl _
  change high i ≤ ν (high i);rw [ν_of_desc (by simp [Desc])]

def Chain (X : Segment) (x : ℕ) := X.val.columns.length = x+1 ∧ Shape X ∧
    ∀ j, 2 ≤ j → j < x → Route X top (j+1) j

theorem straight (h : Chain X x) (l : 2 ≤ j) (s : j < i) (u : i ≤ x) : Route X top i j := by
  induction i,s using Nat.le_induction with
  | base => exact h.2.2 j l u
  | succ i s ih => exact (h.2.2 i (by omega) u).trans (ih (by omega))

theorem start : ∃ X : Segment, X.val = Cap.prefixB 5 ∧ Chain X 5 ∧ Route X guardPrice 5 3 := by
  have e : ExprLt (Cap.prefixB 5) WeakE.E := by
    rw [show Cap.prefixB 5 = (Cap.prefixB 4).snoc _ from Cap.grow 4,Cap.grow 3,Cap.grow 2,Cap.grow 1,Cap.grow 0]
    have u : Cap.prefixB 0 = .snoc .nil .nil := by apply Raw.Scope.cols_inj;rw [Cap.cols];rfl
    rw [u];unfold ExprLt;decide +kernel
  let X : Segment := ⟨Cap.prefixB 5,R5PointAnchor.gen _,.inl e⟩
  have p (i) (l : i < 5) : Route X (high i) (i+1) i := .single (cap_head rfl l)
  refine ⟨X,rfl,⟨Cap.size _,Cap.donors _,fun i l d => weaken (p i d) (high_mono l)⟩,?_⟩
  have v : guardPrice ≤ high 3 := (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le
  exact (weaken (p 4 (by decide)) (v.trans (high_mono (by decide)))).trans (weaken (p 3 (by decide)) v)

/-- 原表 X 的所有相邻跳都付顶价时，低价预算取顶价就能跨过每个新接缝。 -/
theorem chain_step (o : Chain X x) (r : Response X Y x c n top) (u : 2 < c) :
    Chain Y (x+n*(x-c)-1) := by
  have := r.left
  refine ⟨by rw [r.size];omega,r.shape,?_⟩
  intro j l h
  rcases lt_or_ge (j+1) x with f|f
  · exact past (o.2.2 _ l (by omega)) (fun t e => r.keep _ (by omega))
  obtain ⟨k,v,y|⟨i,z,d,y⟩⟩ := R4Splice.position r.left f (by omega : j+1 < x+n*(x-c))
  · have a := r.join v (by simp : top ≠ []) (small_top (by omega : 2 ≤ x-1)) le_rfl
      (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ x)] using o.2.2 (x-1) (by omega) (by omega))
    have b : slide x c k (x-1) = j := by change bump c _ _ = _;rw [bump,if_neg (by omega)];omega
    rw [b,← y,Small.fixed (small_top le_rfl) u] at a;exact a
  have a := r.carry v d (small_top (by omega : 2 ≤ i-1))
    (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using o.2.2 (i-1) (by omega) (by omega))
  have b : slide x c (k+1) (i-1) = j := by
    change j+1 = bump c _ i at y;change bump c _ _ = _
    rw [bump,if_neg (by omega)] at y ⊢;omega
  rw [b,← y,Small.fixed (small_top le_rfl) u] at a;exact a
end R5ZChainArms
