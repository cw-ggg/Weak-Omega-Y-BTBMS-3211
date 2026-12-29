import R5HighSendStock

/-! 历史、可见栈和跨层支付测试。在取模型以前固定同一个比较程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WBranches R5WFreeze R5WHistory R5WCode R5KProgram
open R5WCrossStep (Below depth)
open R5WChanges (Copy lookup used query count Boundary Diff)
open R5WReselectSend (Record Check Bill Scan)
open R5WRender (entire originAt)
open R5WKeys (stored)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {u : Num V → Old V} {L : Old V → Prop} {n : ℕ} {D : Decoder n}
  {x y f h : Old V} {z w s t v i j k r : Num V}

structure Facts (R : RawModel (Tests V)) (H : HeadData V) (D : Decoder n)
    (u : Num V → Old V) (L : Old V → Prop) extends Stock R H u L where
  certTest : BitTest (good n)
  cert : Certified D certTest
  d : Num V → Num V
  t : Num V → Num V
  Q : Extra n
  history : Book R H D (R5WTapes.checks D Q) d t
  old : Admissible H (OldInduction.old H ∘ d)
  fall : ∀ i j, i < j → Earlier R (d j) (d i)
  src : Source R D d
  pool : ∀ i, R5WBlocks.member H R d (u i)
  test : ∀ i, R5WReselectSend.Check R D (d i)

theorem program {b : BitTest (good n)} (c : Certified D b) (lin : D.Linear) (Q : Extra n) :
    ∃ A : Decoder n, Certified A b ∧ A.Linear ∧ A.output = D.output ∧ A.audit = D.audit ∧
      A.compare = D.compare ∧ (∀ j, D.SafeWords j → A.SafeWords j) ∧
      Verified A (R5WTapes.checks A ((R5WReselectSend.check D).and Q)) := by
  obtain ⟨A,p,q,v,o,a,l,s⟩ := R5WTapes.joint c lin ((R5WReselectSend.check D).and Q)
  exact ⟨A,p,q,o,a,l,s,v⟩

theorem facts {B : Decoder n} {b : BitTest (good n)} (c : Certified D b)
    (eq : D.compare = B.compare) {Q : Extra n}
    (v : Verified D (R5WTapes.checks D ((R5WReselectSend.check B).and Q)))
    (S : Stock R H u L) {d : Num V → Num V}
    (old : Admissible H (OldInduction.old H ∘ d)) (ok : ∀ i, Marked R D (d i))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (pool : ∀ i, R5WBlocks.member H R d (u i)) :
    ∃ X : Facts R H D u L, X.d = d ∧ ∀ i, Q.check R (d i) := by
  obtain ⟨t,book⟩ := histories R S.names c v old ok
  obtain ⟨src,_,_,_,_,_,_,check⟩ := R5WTapes.checked S.names book old fall ok
  exact ⟨⟨S,b,c,d,t,_,book,old,fall,src,pool,fun i =>
    (R5WReselectSend.congruent eq _).mp (check i).1⟩,rfl,fun i => (check i).2⟩

variable (X : Facts R H D u L)
open R5WCrossOpen (line gate numAt)
open R5WPool (level)
open R5WBlocks (Walk node)

structure Frame (z s v : Num V) : Prop where
  valid : R5WCrossStep.Valid R z
  src : R.left z = X.d i
  walk : Walk R (R.left z) v (depth R z)
  agree : ∀ j < depth R z, R5WCrossStep.tick R z j = node R v j
  wordEq : word R z = line R v (depth R z)
  baseEq : R5WBranches.base R z = level R v (depth R z)
  listed : Listed R (X.d i) (R5WBranches.base R z) s
  attached : Attached R s (R5WBranches.base R z) (word R z) s
  fl : R5WCrossStep.Follows R s v (depth R z)

variable {X} (a : Frame X (i := i) z s v)
include a

theorem Frame.lines (u : Num V) (l : u = z ∨ Below R u z) : get R s (phys R u) = head R u := by
  rcases l with rfl|l
  · exact a.attached.2.2 _ a.valid.2.1
  exact R5WCrossOpen.rows R a.walk a.agree a.attached a.fl l

theorem Frame.bound : phys R z < len R s := by
  rw [a.attached.1];exact R5WBlocks.shift_strict R _ a.valid.2.1

theorem Frame.bill (b : Frame X (i := j) w t r)
    (down : Below R w z) (l : k < len R (get R s (phys R z))) (p q : Num V) :
    Bill R D s t (phys R z) (phys R w) k p q := by
  let o := R.pair (R.pair (R.pair s t) (R.pair v (depth R z)))
    (R.pair (R.pair (depth R w) (col R z)) (R.pair (R.pair (col R w) k) (R.pair p q)))
  obtain ⟨n,u⟩ := R5WMixedRows.unbounded R X.names X.old X.fall (max o (X.t i))
  have h := X.test n (X.t i) ((R5WBlocks.lt_next R).mpr (max_le_iff.mp u).2)
  rw [show R5WMixedRows.terminal R _ _ = X.d i from (X.history.finish i).2] at h
  have m := h (R5WRebase.nonzero X.src X.fall i) o ((R5WBlocks.lt_next R).mpr (max_le_iff.mp u).1)
  simp only [R5WReselectSend.Scan,o,R.left_pair,R.right_pair] at m
  have loc : (depth R w = depth R z ∧ col R w < col R z ∨
      depth R w < depth R z ∧ col R w ≤ gate R v (depth R w)) ∧
      word R w = line R v (depth R w) ∧ R5WBranches.base R w = level R v (depth R w) := by
    rcases down.2.2.2 with ⟨flat,lt,_⟩|deep
    · rw [flat.1];exact ⟨.inl ⟨rfl,lt⟩,flat.2.2.1.trans a.wordEq,flat.2.2.2.trans a.baseEq⟩
    obtain ⟨lo,u,l⟩ := R5WCrossOpen.prior_site R a.walk a.agree down deep
    exact ⟨.inr ⟨deep.1,lo⟩,u,l⟩
  have q := m (a.src ▸ a.walk) a.fl
  unfold numAt at q
  rw [← a.wordEq,← a.baseEq,← loc.2.1,← loc.2.2] at q
  have seen : Listed R (X.d i) (R5WBranches.base R w) t := by
    rw [← a.src,← down.2.2.1,b.src];exact b.listed
  exact q a.listed a.attached seen b.attached loc.1 a.valid.2.1 l
omit a

variable (X)
theorem frame (pick : L x) (ld : Load R H x z f) : ∃ i s v, Frame X (i := i) z s v := by
  obtain ⟨a,p,eq,h⟩ := X.toStock.anchor pick ld
  obtain ⟨⟨i,o,_⟩,_⟩ := R5WTerminal.rooted X.src X.pool eq
  have val := h.2.1
  have src := h.2.2.1.symm.trans o
  obtain ⟨v,walk,agree,eq,base⟩ := R5WCrossStep.Valid.walk R val
  obtain ⟨s,ls,att,fl⟩ := R5WCrossStep.stack R (src.symm ▸ X.src.inspect i) walk
  rw [← eq,← base] at att
  rw [src,← base] at ls
  exact ⟨_,_,_,val,src,walk,agree,eq,base,ls,att,fl⟩

variable {X} (a : Frame X (i := i) z s v)
include a

theorem Frame.cap : ∀ j < len R (head R z), stored R z j ≤ phys R z := by
  have b := (((X.src.inspect i).layer a.listed).2 _ a.bound (base_le R _ _)).1
  rw [a.lines _ (.inl rfl)] at b
  intro j l
  obtain ⟨_,lt,p,_⟩ := b.2.2 j l
  rw [stored,p.2];exact (R5WBlocks.next R).mpr lt

theorem Frame.residual (pick : L x) (load : Load R H x z f) (lower : R5WFreeze.start R z ≤ k) :
    R5WRender.Valid R H x (entire R s (phys R z) k) ∧
      ∀ j, R5WRender.Layout R z k j (entire R s (phys R z) k) := by
  obtain ⟨_,_,_,_,seen,_⟩ := R5WTapes.checked X.names X.history X.old X.fall X.src.marked
  have q := seen i s z a.listed a.attached a.valid.2.1 k
  have keep : R.zero < k ∨ R.right (get R (head R z) R.zero) ≠ R.zero := by
    by_cases h : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos h] at lower
      exact .inl ((R5WBlocks.next R).mp lower)
    exact .inr h
  refine ⟨?_,fun j => (q j).1⟩
  intro j l h
  obtain ⟨p,_,eq,r⟩ := (q R.zero).2 keep j l h
  rw [R5WRender.BoundAt,originAt,address_eq R load,eq]
  rcases lt_or_ge p (phys R z) with u|u
  · have b := (((X.src.inspect i).layer a.listed).2 _ a.bound (base_le R _ _)).1
    obtain ⟨c,w⟩ := X.toStock.prior X.src X.pool pick load a.lines
      ((X.src.simple i).simple a.listed a.bound) b.2.1 u le_rfl (r u)
    exact .inr ⟨c,p,rfl,w⟩
  exact .inl ((R5WBlocks.lt_next R).mpr u)

theorem Frame.support (pick : L x) (load : Load R H x z f) : R5WLinkPrices.Support R H x := by
  obtain ⟨_,_,laws,sound,_⟩ := R5WTapes.checked X.names X.history X.old X.fall X.src.marked
  obtain ⟨valid,lay⟩ := a.residual pick load le_rfl
  exact R5WLinkPrices.support_of_layout laws sound load valid lay


#print axioms facts
#print axioms Frame.bill
#print axioms Frame.residual
end
end R5HighSend
