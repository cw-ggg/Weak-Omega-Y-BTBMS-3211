import R5ZRenameBTCap

/-! 单空根局部试验和一个语法上界等价于相对许可。 -/
set_option maxHeartbeats 1900000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTAdmit
open R5ZPaste
open R5WReselectReview (Cut)
variable {A d E : Forest} {a o c : ColAddr} {k p i : ℕ} {x y : Cut}

open R5WEqualityWindow (term forest earlier cofinal)

noncomputable def anchor (n : ℕ) : Cut := ⟨term n,earlier n⟩

theorem anchor_strong (n : ℕ) : Strong (anchor n).val.val ∧ doubles (anchor n).val.val = [] := by
  change Strong (term n).val ∧ doubles (term n).val = []
  rw [forest,List.replicate_succ]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [R4Validity.columns];rfl
  · simp [R4Validity.columns,Tree.cols];intro e;cases e
  · simp [Tree.cols,lowRoot,Tree.empty]
  rfl

theorem bound (u : Supplied d) : best d < (term (mu d+1)).val := by
  obtain ⟨x,g⟩ := R5ZBTFirst.best_native u
  obtain ⟨n,_,l,b⟩ := cofinal x
  have z := best_size u.1
  rw [g] at z ⊢
  have hn : n ≤ mu d+1 := by omega
  clear z l
  generalize mu d + 1 = j at *
  induction j,hn using Nat.le_induction with
  | base => exact b
  | succ m _ ih => exact ih.trans (R5WEqualityWindow.step m)

def Local (d : Forest) := InL (adjoin rootBT d) ∧ Interior d

def Permit (d : Forest) := Local d ∧ best d < (term (mu d+1)).val

theorem admit_at (s : Strong x.val.val) (t : DoubleBlock d) (l : Local d)
    (ord : ∀ b ∈ doubles x.val.val, d ≤ b) (r : best d < adjoin x.val.val d) :
    Native (adjoin x.val.val d) := by
  have ok := moved_legal s t l.1
  have trial : Interior d := l.2
  by_contra f
  obtain ⟨y,fr,m⟩ := front_miss t s ord r f
  obtain ⟨c,k,p,u,w,no⟩ := missed_cap ok m
  have v : InL (litCap (adjoin x.val.val d) c k p) := by rw [w];exact std_inL y.val.property
  rw [← w] at fr
  apply no
  rcases side x.val.val c with l|⟨a,rfl⟩
  · have h := fr.length_le
    rw [double,Tree.cols,List.length_append,List.length_singleton] at h
    exact (Nat.not_succ_le_self _ (h.trans (left_short l u))).elim
  apply local_success s t ok trial r u v
  intro z e
  subst k
  rw [zero_addr z,first_spot] at u fr
  have b := (litCap_colAt_self u).1
  obtain ⟨ds,g⟩ := fr
  rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,← g,double,Tree.cols,List.append_assoc,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.take_zero,List.nil_append] at b
  simp [doubleRoot,lowRoot] at b

theorem permit_iff (t : DoubleBlock d) : Supplied d ↔ Permit d := by
  refine ⟨fun u => ⟨⟨start_legal u,interior u⟩,bound u⟩,?_⟩
  rintro ⟨l,r⟩
  let z := anchor (mu d+1)
  obtain ⟨s,e⟩ := anchor_strong (mu d+1)
  have k : best d < adjoin z.val.val d :=
    lt_of_lt_of_le (show best d < z.val.val from r) (prefix_le (List.prefix_append _ _))
  have b := admit_at s t l (by rw [e];simp) k
  exact ((install_iff s t).mp b).1

end R5ZRenameBT
