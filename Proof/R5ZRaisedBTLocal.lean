import R5ZRaisedBTHigh
/-! 显式接入点与升层整表的有限检验。 -/
set_option maxHeartbeats 2000000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5WEqualityWindow (term forest earlier cofinal)
open R5WReselectReview (Cut)
open R5ZPaste (check check_iff)
variable {d y : Forest}

def limitAt (n : ℕ) : Forest := .node [[],[(0,.node (List.replicate (n+1) [(1,.empty),(1,.empty)]))]]

theorem bound {x : Cut} {m : ℕ} (h : mu x.val.val ≤ m) : x.val.val < limitAt (m+1) := by
  obtain ⟨n,_,l,b⟩ := cofinal x
  have hn : n ≤ m+1 := by omega
  change x.val.val < (term n).val at b
  rw [limitAt,← forest]
  clear l h
  generalize m+1 = j at *
  induction j,hn using Nat.le_induction with
  | base => exact b
  | succ m _ ih => exact ih.trans (R5WEqualityWindow.step m)

def Local (y : Forest) := InL y ∧ R5ZBTMaterial.Ordered y ∧ y < limitAt (mu y+1)

theorem local_iff : Local y ↔ check y = true := by
  rw [check_iff]
  constructor
  · rintro ⟨h,o,b⟩
    apply R5ZBTMaterial.native_of_order (x:=⟨term (mu y+1),earlier _⟩) h o
    change y ≤ (term _).val;rw [forest];exact b.le
  rintro ⟨x,rfl⟩
  exact ⟨std_inL x.val.property,fun a l p e => (native_cut x.val.property a l p e).le,bound le_rfl⟩

def permit (d : Forest) : Bool := decide (DoubleBlock d) && check (adjoin (limitAt (mu d+1)) d)

theorem permit_iff : permit d = true ↔ Supplied d := by
  rw [permit,Bool.and_eq_true,decide_eq_true_eq,check_iff]
  let a : Cut := ⟨term (mu d+1),earlier _⟩
  have eq : limitAt (mu d+1) = a.val.val := (forest _).symm
  have s : Strong a.val.val ∧ doubles a.val.val = [] := by
    rw [← eq,limitAt,List.replicate_succ]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [R4Validity.columns];rfl
    · simp [R4Validity.columns,Tree.cols];intro e;cases e
    · simp [Tree.cols,lowRoot,Tree.empty]
    rfl
  rw [eq]
  refine ⟨fun t => ((R5ZBTAdmit.install_iff s.1 t.1).mp t.2).1, fun u => ?_⟩
  obtain ⟨x,g⟩ := R5ZBTFirst.best_native u
  have l := best_size u.1
  rw [g] at l
  refine ⟨u.1,(R5ZBTAdmit.install_iff s.1 u.1).mpr ⟨u,by rw [s.2];simp,?_⟩⟩
  have b := bound l;rw [← g,eq] at b
  exact b.trans_le (R5ZPaste.prefix_le (List.prefix_append _ _))

def isHead (d : Forest) := permit d && decide (bare 1 ∉ d.cols.tail ∧ pair 1 ∉ d.cols.tail)

theorem head_iff : isHead d = true ↔ RealHead d := by
  rw [isHead,Bool.and_eq_true,permit_iff,decide_eq_true_eq];rfl
end R5ZRaisedBT
