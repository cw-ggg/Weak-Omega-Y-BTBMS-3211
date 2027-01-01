import R5ZHZYScanTable
import R5ZHZYCoverBlocks
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYCover.Price.Shape
open R5WChart (Longer)
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {m b : ℕ}

abbrev Core (H : HeadData V) (m : ℕ) :=
  Lex (Sum (WithBot (WithTop (Lex (O H × Bool)))) (Lex (Fin m × Lex (O H × Bool))))
abbrev Time (H : HeadData V) (m b : ℕ) := Lex (Sum (Core H m) (Fin (2*(b+1)+1)))

def front (z : WithBot (WithTop (Lex (O H × Bool)))) : Time H m b := toLex (.inl (toLex (.inl z)))

def endPos (r : Fin (b+1)) (s : Bool) : Fin (2*(b+1)+1) :=
  ⟨2*r.val+s.toNat, by cases s <;> simp; omega⟩

def bill (v : Block m b (O H)) (s : Bool) : Time H m b :=
  match ofLex v with
  | .inl p => toLex (.inl (toLex (.inr (toLex ((ofLex p).1,toLex ((ofLex p).2,s))))))
  | .inr r => toLex (.inr (endPos r s))

theorem bill_lt (v w : Block m b (O H)) (s t : Bool) : bill v s < bill w t ↔
    v < w ∨ v = w ∧ s < t := by
  obtain ⟨p,rfl⟩ := toLex.surjective v
  obtain ⟨q,rfl⟩ := toLex.surjective w
  cases p <;> cases q <;> simp [bill,Prod.Lex.lt_iff]
  · rename_i p q
    rw [← ofLex.injective.eq_iff (a := p) (b := q),Prod.ext_iff]
    tauto
  rename_i p q
  rw [Fin.lt_def]
  cases s <;> cases t <;> simp [endPos,show ¬true < false by decide] <;> omega

def finalTime (H : HeadData V) (m b : ℕ) : Time H m b := toLex (.inr (Fin.last _))

def bareAt (H : HeadData V) (k : Num V) (s : Bool) : Time H m b :=
  front ↑(↑(toLex (HeadClock.cast H k,s)) : WithTop _)

namespace Times
variable (c : X → Block m b (O H))

def used (t : Time H m b) := t = front ⊥ ∨ (∃ k, Longer H k ∧ ∃ s, t = bareAt H k s) ∨
  t = front (↑⊤) ∨ (∃ x s, t = bill (c x) s) ∨ t = finalTime H m b
abbrev Cut := {t // used c t}
def first : Cut c := ⟨front ⊥,.inl rfl⟩
def middle : Cut c := ⟨front (↑⊤),.inr (.inr (.inl rfl))⟩
def last : Cut c := ⟨finalTime H m b,.inr (.inr (.inr (.inr rfl)))⟩
def bare (k) (h : Longer H k) (s : Bool) : Cut c := ⟨_,.inr (.inl ⟨k,h,s,rfl⟩)⟩
def paid (x : X) (s : Bool) : Cut c := ⟨_,.inr (.inr (.inr (.inl ⟨x,s,rfl⟩)))⟩

theorem cases_cut (e : Cut c) : e = first c ∨ (∃ k h s, e = bare c k h s) ∨
    e = middle c ∨ (∃ x s, e = paid c x s) ∨ e = last c := by
  rcases e.property with l|⟨k,h,s,l⟩|l|⟨x,s,l⟩|l
  · exact .inl (Subtype.ext l)
  · exact .inr (.inl ⟨k,h,s,Subtype.ext l⟩)
  · exact .inr (.inr (.inl (Subtype.ext l)))
  · exact .inr (.inr (.inr (.inl ⟨x,s,Subtype.ext l⟩)))
  exact .inr (.inr (.inr (.inr (Subtype.ext l))))

theorem paid_lt (x y) (s t : Bool) : paid c x s < paid c y t ↔
    c x < c y ∨ c x = c y ∧ s < t := bill_lt _ _ _ _

theorem low_bare (k h s) : first c < bare c k h s :=
  Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr (WithBot.bot_lt_coe _))
theorem high_bare (k h s) : bare c k h s < middle c :=
  Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)))
theorem fm : first c < middle c :=
  Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr (WithBot.bot_lt_coe _))
theorem ml : middle c < last c := Sum.Lex.inl_lt_inr _ _

theorem low_paid (x s) : middle c < paid c x s := by
  change front (↑⊤) < bill (c x) s
  unfold bill
  split <;> simp [front]

theorem high_paid (x s) : paid c x s < last c := by
  change bill (c x) s < finalTime H m b
  unfold bill finalTime
  split
  · exact Sum.Lex.inl_lt_inr _ _
  apply Sum.Lex.inr_lt_inr_iff.mpr
  rw [Fin.lt_def,Fin.val_last]
  cases s <;> simp [endPos] <;> omega

theorem bottom (e : Cut c) : first c ≤ e := by
  rcases cases_cut c e with rfl|⟨k,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact le_rfl
  · exact (low_bare c k h s).le
  · exact (fm c).le
  · exact ((fm c).trans (low_paid c x s)).le
  exact ((fm c).trans (ml c)).le

theorem top (e : Cut c) : e ≤ last c := by
  rcases cases_cut c e with rfl|⟨k,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact ((fm c).trans (ml c)).le
  · exact ((high_bare c k h s).trans (ml c)).le
  · exact (ml c).le
  · exact (high_paid c x s).le
  exact le_rfl

theorem bare_lt (k j h g s t) : bare c k h s < bare c j g t ↔
    HeadClock.cast H k < HeadClock.cast H j ∨ HeadClock.cast H k = HeadClock.cast H j ∧ s < t := by
  change (bareAt H k s : Time H m b) < bareAt H j t ↔ _
  exact Sum.Lex.inl_lt_inl_iff.trans (Sum.Lex.inl_lt_inl_iff.trans (WithBot.coe_lt_coe.trans (WithTop.coe_lt_coe.trans Prod.Lex.lt_iff)))

private theorem no_gap {J : Type} [LinearOrder J] {p q : J} {s : Bool}
    (a : p < q ∨ p = q ∧ false < s) (b : q < p ∨ q = p ∧ s < true) : False := by
  rcases a with a|⟨rfl,a⟩ <;> rcases b with b|⟨e,b⟩
  · exact a.asymm b
  · exact a.ne e.symm
  · exact b.false
  cases s <;> contradiction

theorem bare_pair (k h) : Adjacent (bare c k h false) (bare c k h true) := by
  refine ⟨(bare_lt ..).mpr (.inr ⟨rfl,by decide⟩),fun t l => le_of_not_gt fun u => ?_⟩
  rcases cases_cut c t with rfl|⟨j,g,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact u.not_ge (bottom c _)
  · exact no_gap ((bare_lt ..).mp u) ((bare_lt ..).mp l)
  · exact l.asymm (high_bare ..)
  · exact l.asymm ((high_bare ..).trans (low_paid ..))
  exact l.not_ge (top c _)

theorem paid_pair (x) : Adjacent (paid c x false) (paid c x true) := by
  refine ⟨(paid_lt ..).mpr (.inr ⟨rfl,by decide⟩),fun t l => le_of_not_gt fun u => ?_⟩
  rcases cases_cut c t with rfl|⟨j,g,s,rfl⟩|rfl|⟨y,s,rfl⟩|rfl
  · exact u.not_ge (bottom c _)
  · exact u.asymm ((high_bare ..).trans (low_paid ..))
  · exact u.asymm (low_paid ..)
  · exact no_gap ((paid_lt ..).mp u) ((paid_lt ..).mp l)
  exact l.not_ge (top c _)

/-- 只在实际切上求解，空尾位没有状态。 -/
def before (n : ℕ) (e : Cut c) :=
  match ofLex e.val with
  | .inl _ => True
  | .inr r => r.val < n

theorem earlier {n : ℕ} {t e : Cut c} (l : t < e) (p : before c (n+1) e) : before c n t := by
  change t.val < e.val at l
  unfold before at *
  generalize t.val = u at *
  generalize e.val = v at *
  obtain ⟨u,rfl⟩ := toLex.surjective u
  obtain ⟨v,rfl⟩ := toLex.surjective v
  cases u <;> cases v <;> simp at *
  exact lt_of_lt_of_le (Fin.lt_def.mp l) p

theorem grows {n : ℕ} {e : Cut c} (p : before c n e) : before c (n+1) e := by
  unfold before at *
  split at * <;> first | trivial | omega

variable {A : Raw (Tests V)} {K S : Type} [LinearOrder K]

def extend (P : Plan H A (Cut c) K S) (W : Cut c → Row H) (n : ℕ) (e : Cut c) : Row H := by
  classical
  exact if before c n e then W e else P.next W e

theorem finish (P : Plan H A (Cut c) K S) (W : Cut c → Row H)
    (prefixRun : ∀ e, before c 0 e → W e = P.next W e)
    (Q : (Cut c → Row H) → Prop) (init : Q W)
    (step : ∀ n, n < 2*(b+1)+1 → ∀ v, Q v → Q (extend c P v n)) :
    ∃ v, P.Runs v ∧ Q v ∧ ∀ e, before c 0 e → v e = W e := by
  have acc (n : ℕ) (l : n ≤ 2*(b+1)+1) : ∃ v, (∀ e, before c n e → v e = P.next v e) ∧
      Q v ∧ ∀ e, before c 0 e → v e = W e := by
    induction n with
    | zero => exact ⟨W,prefixRun,init,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨v,h,q,r⟩ := ih (Nat.le_of_succ_le l)
      have agree (e) (a : before c n e) : extend c P v n e = v e := if_pos a
      refine ⟨_,?_,step n l v q,fun e z => (agree e ?_).trans (r e z)⟩
      · intro e z
        rw [P.causal _ _ (W' := v) (fun t lt => agree t (earlier c lt z))]
        unfold extend
        split
        · next a => exact h e a
        rfl
      unfold before at *
      split at * <;> trivial
  obtain ⟨v,h,q,r⟩ := acc _ le_rfl
  exact ⟨v,fun e => h e (by unfold before; split; trivial; exact Fin.isLt _),q,r⟩
end Times
end
end R5ZHZYScan
