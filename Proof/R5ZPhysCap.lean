import R5ZPhysWrite

/-! 原生上界。只需核对每列首槽，且后续同胞沿用首个直接孩子的上界。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc code code_order snoc len)
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.OY.Physical (tag Starts Word)
variable {E : Forest} {c v : ColAddr} {S : Stack} {q p i k : ℕ} {R : Row Key}
  {a : Key} {T : List (Token Key)} {fee : ℕ → Addr → Key} {s : Expr} {w : 0 < len s}

def Capped (R : Row Key) : Prop := ∀ ⦃p a T⦄, R = (p,a)::T → ∃ j, a < pureFee j

def Fresh (E : Forest) (c : ColAddr) : Prop :=
  ∀ ⦃q⦄, (parents E c)[0]? = some q → q+1 = c.num 0 → Capped (row E c)

def Caps (S : Stack) := ∀ i < S.length, Capped (PhysBT.read S i)

theorem capped_key (bound : Capped R) (pay : Pays R p [a]) : ∃ j, a < pureFee j := by
  obtain ⟨U,⟨T,rfl⟩,l⟩ := pay
  cases U with
  | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
  | cons b U =>
    obtain ⟨j,k⟩ := bound (p := p) (a := b) (T := bill p U ++ T) rfl
    have le : a ≤ b := (cons_cases l).elim le_of_lt (fun e => e.1.le)
    exact ⟨j,le.trans_lt k⟩

theorem last_key (e : (row E c)[k]? = some (p,a)) : [a] ≤ query E c (k+1) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp e
  have n : Noninc (query E c (k+1)) := cutQuery_noninc _ _
  have mem : a ∈ query E c (k+1) := by
    unfold query cutQuery
    rw [keys,← List.map_take,← List.take_append_getElem lt,eq,List.map_append,List.map_singleton,
      nu_append_singleton]
    simp [nuStep]
  generalize query E c (k+1) = Z at n mem ⊢
  cases Z with
  | nil => contradiction
  | cons b Z =>
    have le : a ≤ b := (List.mem_cons.mp mem).elim (fun e => e.le) ((List.pairwise_cons.mp n).1 _)
    rcases le.eq_or_lt with rfl|t
    · exact List.cons_le_cons _ (nil_le_list _)
    exact le_of_lt (List.Lex.rel t)

theorem native_graded (std : IsStd E) (s : StackAt E c S) (old : Caps S) (fresh : Fresh E c) :
    Graded E c := by
  intro a t
  obtain ⟨⟨p,a⟩,mem,rfl⟩ := List.mem_map.mp t
  obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp mem
  have f : (parents E c)[k]? = some p := by rw [← parent_row,PhysBT.parent,e];rfl
  have l := parent_lt (std_inL std).1 f
  rcases (show p+1 ≤ c.num 0 from l).eq_or_lt with eq|lt
  · have b := nearest_direct (std_inL std) f .refl eq.symm (.inl rfl)
    exact capped_key (fresh b eq) ((pays_direct std b f).weaken (last_key e))
  have y := lt.trans_eq s.len.symm
  obtain ⟨v,r,_⟩ := s.slot _ y
  have z := old _ y
  rw [s.earlier r] at z
  have d := ColAddr.resolve_num r
  have b := nearest_direct (std_inL std) f .refl d (.inr r)
  exact capped_key z ((pays_first std f d b (.inr r)).weaken (last_key e))

theorem Caps.append (s : StackAt E c S) (old : Caps S) (graded : Graded E c) :
    Caps (S ++ [raw E c]) := by
  intro i y
  rcases lt_or_ge i S.length with l|l
  · rw [PhysBT.read,List.getElem?_append_left l];exact old _ l
  rw [List.length_append,List.length_singleton] at y
  have e : i = S.length := by omega
  subst i
  rw [PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,s.len]
  intro p a T t
  exact graded _ (by rw [show row E c = _ from t];exact List.mem_cons_self)

end R5Z.Phys
