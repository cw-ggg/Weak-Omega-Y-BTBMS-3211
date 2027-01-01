import R5ZHistLocalFund
/-! 末笔改价以前，先从上限中删去累计的公共前段。余下首件封闭，足以容纳这次复补。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem fees_credit (w : ℕ) (P T : List Key) :
    fees w 1 (OY.credit P T) = OY.credit (fees w 1 P) (fees w 1 T) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    cases T with
    | nil => rfl
    | cons b T =>
      simp only [OY.credit,fees,List.map_cons,(kappa_strictMono w 1 1).lt_iff_lt] at ih ⊢
      split
      · rfl
      rw [List.map_cons,ih]

theorem debit_parts (P T : List Key) : OY.debit P T ⊆ T := by
  induction P generalizing T with
  | nil => exact List.Subset.refl _
  | cons a P ih =>
    cases T with
    | nil => simp
    | cons b T =>
      rw [OY.debit]
      split
      · exact fun _ m => List.mem_cons_of_mem _ (ih _ m)
      exact List.Subset.refl _

theorem key_step (h : Funded A Q) (P : List Key) {v k : Key}
    (l : OY.credit (fees w 1 P) [v] ≤ fees w 1 Q)
    (f : ∀ a ∈ Q, v ≤ kappa w 1 1 a → k ≤ a) : OY.credit P [k] ≤ Q := by
  have lo : P < Q := (fees_lt _ _ _ _).mp ((OY.credit_pos _ _).trans_le l)
  have eq := OY.credit_debit lo.le h.sorted
  cases d : OY.debit P Q with
  | nil => rw [d,OY.credit_nil] at eq;exact (lo.ne eq).elim
  | cons a T =>
    rw [d] at eq
    have m := debit_parts P Q (show a ∈ OY.debit P Q by rw [d];exact List.mem_cons_self)
    have old := congrArg (fees w 1) eq
    rw [fees_credit] at old
    have z := (OY.credit_strict _).le_iff_le.mp (l.trans_eq old.symm)
    have b := f a m ((cons_cases z).elim le_of_lt (fun g => g.1.le))
    exact ((OY.credit_strict P).monotone (OY.consLe.mpr (b.lt_or_eq.imp_right
      (fun y => ⟨y,nil_le_list _⟩)))).trans_eq eq

theorem old_last (lt : w < A.length) (k : Last w l p J q H c R)
    (f : Finish (A ++ [l ++ [(p,K)]]) J K) (fund : Funded A Q) (P : List Key)
    (h : OY.credit (fees w 1 P) [relKey (A.length+1) H] ≤ fees w 1 Q) :
    OY.credit P [relKey A.length K] ≤ Q := by
  apply key_step fund P h
  intro v m e
  obtain ⟨F,rfl,u⟩ := fund.items _ m _ (List.prefix_refl _) (l ++ [(p,K)])
  apply (Protect.rel_le _ _ _).mpr
  by_cases off : J = Tree.empty
  · have t : K = Tree.empty := f.elim (fun t => t.trans off) (fun t => Protect.close_same (off ▸ t) .empty)
    rw [t];exact empty_le_D3 _
  have y := (last_nonempty k off).2.1
  have a := relKey_shift w 1 1 A.length lt.le F
  rw [one_mul] at a
  rw [← a,Protect.rel_le] at e
  rw [← y] at f
  exact f.safe F u e

theorem each_last {U : Row Key} {v : Key} (P : Row Key) (h :
    ∀ i, PhysBT.parent (P ++ (q,v)::U) i = some x → due (P ++ (q,v)::U) i ≤ Q)
    (eq : q = x) : OY.credit (amount P) [v] ≤ Q := by
  have k := h P.length (by rw [PhysBT.parent,List.getElem?_append_right le_rfl,Nat.sub_self,eq];rfl)
  rw [due,cutQuery,keys_append,← keys_length P,List.take_length_add_append] at k
  exact (Guard.nu_credit _ _).symm.trans_le k

end R5Z.HistLocal
