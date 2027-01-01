import R5ZHZYCutLetters
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
theorem casesKey (h : Key x β) : (∃ i t, i < x ∧ β = d i :: List.replicate t e) ∨
    (∃ t, β = S :: List.replicate t e) ∨ (∃ v, Key x v ∧ β = S :: v) := by
  rcases h with ⟨i,q,r,hq,rfl⟩|⟨m,r,hm,rfl⟩
  · cases i with
    | zero => exact .inl ⟨q,r,hq,rfl⟩
    | succ i => exact .inr (.inr ⟨_,.inl ⟨i,q,r,hq,rfl⟩,by simp [dyn,List.replicate_succ]⟩)
  · cases m with
    | zero => omega
    | succ m =>
      rcases Nat.eq_zero_or_pos m with rfl|h
      · exact .inr (.inl ⟨_,rfl⟩)
      exact .inr (.inr ⟨_,.inr ⟨m,r,h,rfl⟩,by simp [high,List.replicate_succ]⟩)

theorem Key.ne (h : Key x β) : β ≠ [] := by
  rcases casesKey h with ⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩ <;> simp

theorem smallTail (t : ℕ) (h : e < a) : List.replicate t e < [a] := by
  cases t with
  | zero => exact List.nil_lt_cons ..
  | succ => rw [List.replicate_succ]; exact List.cons_lt_cons_iff.mpr (.inl h)

theorem lowFirst (h : Key x β) : [w] < β := by
  have ws := (wd 0).trans (dS 0)
  rcases casesKey h with ⟨i,_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩
  · exact List.cons_lt_cons_iff.mpr (.inl (wd i))
  · exact List.cons_lt_cons_iff.mpr (.inl ws)
  · exact List.cons_lt_cons_iff.mpr (.inl ws)

structure Pad (x : ℕ) (β v : Word) : Prop where
  lt : v < β
  desc : Desc v
  ok : ∀ z ∈ v, Valid x z
  big : [w] ≤ v
  cover : ∀ r, Key x r → r < β → r ≤ v
theorem consLE {a l : Letter} {s q : Word} : a::s ≤ l::q ↔ a < l ∨ a = l ∧ s ≤ q := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, List.cons_lt_cons_iff, List.cons.injEq,
    and_or_left, or_assoc]

theorem nilLE (v : Word) : [] ≤ v := by cases v with
  | nil => exact le_rfl
  | cons => exact (List.nil_lt_cons ..).le

theorem lowerE (r v : Word) (h : r < v ++ [e]) : r ≤ v := by
  induction v generalizing r with
  | nil =>
    cases r with
    | nil => exact le_rfl
    | cons a t =>
      have hl := (List.cons_lt_cons_iff.mp h).resolve_right fun l => List.not_lt_nil _ l.2
      exact (not_lt_bot hl).elim
  | cons a v ih =>
    cases r with
    | nil => exact nilLE _
    | cons b t => exact consLE.mpr ((List.cons_lt_cons_iff.mp h).imp_right
        (fun l => ⟨l.1,ih t l.2⟩))

theorem padSucc (va : Valid x a) (wa : w < a) (t : ℕ) :
    Pad x (a::List.replicate (t+1) e) (a::List.replicate t e) := by
  rw [List.replicate_succ',←List.cons_append]
  refine ⟨?_,?_,?_,consLE.mpr (.inl wa),fun r _ => lowerE r _⟩
  · suffices ∀ v : Word, v < v ++ [e] from this _
    intro v
    induction v with
    | nil => exact List.nil_lt_cons ..
    | cons _ _ ih => exact List.cons_lt_cons_self.mpr ih
  · exact List.pairwise_cons.mpr ⟨fun z h => (List.mem_replicate.mp h).2.symm ▸ bot_le,
      List.pairwise_replicate.mpr (.inr le_rfl)⟩
  · intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact va
    exact (List.mem_replicate.mp h).2.symm ▸ validE _

theorem padLimit (vl : Valid x l) (wl : w ≤ l) (lt : l < a) (ha : a ≤ S)
    (prev : ∀ i < x, d i < a → d i ≤ l) : Pad x [a] [l,l] := by
  refine ⟨List.cons_lt_cons_iff.mpr (.inl lt),by simp [Desc],by simp [vl],
    consLE.mpr (wl.eq_or_lt.symm.imp_right fun h => ⟨h,nilLE _⟩),?_⟩
  intro r key h
  have hh {z : Letter} {t : Word} (ht : z::t < [a]) : z < a :=
    (List.cons_lt_cons_iff.mp ht).resolve_right fun l => List.not_lt_nil _ l.2
  rcases casesKey key with ⟨i,t,hi,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩
  · exact consLE.mpr ((prev i hi (hh h)).eq_or_lt.symm.imp_right
      fun he => ⟨he,(smallTail t (ew.trans_le wl)).le⟩)
  · exact (ha.not_gt (hh h)).elim
  · exact (ha.not_gt (hh h)).elim

theorem padS (h : Pad x β v) : Pad x (S::β) (S::v) := by
  refine ⟨List.cons_lt_cons_self.mpr h.lt,List.pairwise_cons.mpr ⟨fun z hz => (h.ok z hz).1,h.desc⟩,
    ?_,consLE.mpr (.inl ((wd 0).trans (dS 0))),?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact validS _
    exact h.ok _ hz
  intro r key l
  rcases casesKey key with ⟨i,_,_,rfl⟩|⟨t,rfl⟩|⟨z,k,rfl⟩
  · exact consLE.mpr (.inl (dS i))
  · exact List.cons_le_cons _ ((smallTail t ew).le.trans h.big)
  exact List.cons_le_cons _ (h.cover z k (List.cons_lt_cons_self.mp l))

theorem pad {x : ℕ} {β : Word} (hx : 0 < x) (h : Key x β) : ∃ v, Pad x β v := by
  rcases casesKey h with ⟨i,t,hi,rfl⟩|⟨t,rfl⟩|⟨r,k,rfl⟩
  · cases t with
    | succ t => exact ⟨_,padSucc (validD hi) (wd _) t⟩
    | zero =>
      cases i with
      | zero => exact ⟨_,padLimit (validW x) le_rfl (wd 0) (dS _).le (by simp)⟩
      | succ i =>
        refine ⟨_,padLimit (validD (by omega : i < x)) (wd _).le (dd.mpr (Nat.lt_succ_self _)) (dS _).le ?_⟩
        intro j _ l
        exact le_of_not_gt fun g => by rw [dd] at g l; omega
  · cases t with
    | succ t => exact ⟨_,padSucc (validS x) ((wd 0).trans (dS 0)) t⟩
    | zero =>
      refine ⟨_,padLimit (validD (by omega : x-1 < x)) (wd _).le (dS _) le_rfl ?_⟩
      intro j hj _
      exact le_of_not_gt fun g => by rw [dd] at g; omega
  · obtain ⟨_,z⟩ := pad hx k
    exact ⟨_,padS z⟩
termination_by β.length

theorem pay (hx : 0 < x) (h : Key x β) (lo : r < β) (hi : β ≤ push r a) :
    ∃ v, Desc v ∧ (∀ z ∈ v, Valid x z ∧ z < a) ∧ [w] ≤ v.foldl push r ∧
      v.foldl push r < β ∧ ∀ l, Key x l → l < β → l ≤ v.foldl push r := by
  obtain ⟨δ,hd⟩ := pad hx h
  rcases le_or_gt δ r with l|l
  · exact ⟨[],List.Pairwise.nil,by simp,hd.big.trans l,lo,fun _ k t => (hd.cover _ k t).trans l⟩
  obtain ⟨v,_,dv,sv,sm,eq⟩ := exists_tail hd.desc l (hd.lt.trans_le hi)
  exact ⟨v,dv,fun z hz => ⟨hd.ok _ (sv.subset hz),sm _ hz⟩,by rw [eq];exact hd.big,
    eq.trans_lt hd.lt,by rw [eq];exact hd.cover⟩
end R5ZHZYCut
