import R5ZHistRunChain
/-! 从读入段直接传回所有嵌套宿主的累计两裸界。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x w z : ℕ} {A P R : Stack} {b : Column} {D H G V : Forest} {s : List Key} {t : Patch}

theorem paid_project {M : List ℕ} (small : ∀ x ∈ M, w < x ∧ x < A.length) (lt : w < A.length) (v : Formed V) (u : Weak w (A.length+1) V)
    (f : Paid (M.map (shiftVal w 1)) (A.length+1) V) (cl : Closes A (project w V) G) : Paid M A.length G := by
  induction v generalizing M A G with
  | @node X ne ok ih =>
    by_cases empty : G = Tree.empty
    · rw [empty];exact paid_empty _ _
    obtain ⟨P,l,p,J,q,H,c,R,e,k,_⟩ := last_origin (.node ne ok) (.inr cl) empty
    rw [e,k.project] at cl
    rw [e] at u f
    obtain ⟨K,inner,hor⟩ := final_split cl
    obtain ⟨T,rfl,tail⟩ := Ended.split (.inr hor)
    let a := move w 1 l ++ (q,H)::c
    have r : a ∈ X := by rw [Tree.node.inj e];simp [a]
    have m : (q,H) ∈ a := by simp [a]
    have o := (paid_cons.mp (paid_append.mp f).2).1
    rw [List.length_map,show A.length+1+P.length = (A ++ P).length+1 by simp;omega] at o
    have old := o.2 _ m
    have base : w < (A ++ P).length := by simp;omega
    have low : ∀ x ∈ M, w < x ∧ x < (A ++ P).length := by
      intro x y;have h := small _ y;simp;omega
    rw [← show shiftVal w 1 (A ++ P).length = (A ++ P).length+1 by rw [shiftVal,if_pos base.le],← List.map_cons] at old
    rw [show shiftVal w 1 (A ++ P).length = (A ++ P).length+1 by rw [shiftVal,if_pos base.le]] at old
    have finish : Finish (A ++ P ++ [l ++ [(p,K)]]) J K := inner.imp_left And.right
    have len : (A ++ P ++ [l ++ [(p,K)]]).length = (A ++ P).length+1 := by rw [List.length_append,List.length_singleton]
    have good : Paid ((A ++ P).length::M) ((A ++ P).length+1) K := by
      by_cases off : K = Tree.empty
      · rw [off];exact paid_empty _ _
      have t0 : J ≠ Tree.empty := by
        rintro rfl;rcases finish with y|y
        · exact off y
        exact off (Protect.close_same y .empty)
      have y := (last_nonempty k t0).2.1
      have sz : A.length+1+(P.map (move w 1)).length = (A ++ P).length+1 := by simp;omega
      rcases inner with ⟨sk,rfl⟩|g
      · have l0 := u _ _ _ (here _ _ _ _) _ _ m
        rw [sz] at l0
        rw [← List.length_append] at sk
        have eq := skipped (by simp;omega : w < (A ++ P).length) (ok _ r _ m) (by rw [y];exact sk) l0
        rw [y] at eq
        exact (paid_shift (d := 1) (w := w) (by simp;omega)).mp (by rw [← eq];exact old)
      have h := weak_inner (P := P.map (move w 1)) u m
      rw [sz,← len] at h
      rw [← len]
      refine ih _ r _ m ?_ (by rw [len];simp;omega) h (by rw [len];exact old) (by rw [y];exact g)
      intro x u
      rw [len]
      rcases List.mem_cons.mp u with rfl|u
      · exact ⟨base,Nat.lt_succ_self _⟩
      have k := low _ u;omega
    have line := last_ticket base low k o finish good
    rw [paid_append]
    refine ⟨(paid_shift (w := w) (d := 1) lt.le).mp ?_,?_⟩
    · rw [Phys.shift_cols];exact (paid_append.mp f).1
    rw [List.length_append] at line
    rcases tail with rfl|rfl
    · exact paid_cons.mpr ⟨line,paid_empty _ _⟩
    exact min_paid (by simpa using (show ∀ x ∈ M, x < (A ++ P).length from fun x u => (low x u).2)) line

theorem Draw.paid (d : Draw x b s D P R V) (h : Paid [] (x+1) D) : Paid [] (x+1+1) V := by
  have e : D = forest (P ++ crown x b s P :: ((shift (x+1) P.length V).cols ++ bottom (x+1+P.length) s R)) :=
    cols_inj (by rw [d.layout,d.high,divide];rfl)
  rw [e] at h
  have k := (paid_append.mp (paid_cons.mp (paid_append.mp h).2).2).1
  rw [unpack,show x+1+P.length+1=x+1+1+P.length by omega] at k
  exact (paid_shift (M := []) (Nat.le_succ _)).mp k

theorem Write.paid (k : Write A b t) (h : Paid [] (A.length+1) t.before)
    (form : Formed t.before) (weak : Weak A.length (receive A b t.fee).length t.read) :
    Paid [] (A.length+1) t.new ∧ Paid [] (A.length+1) (t.result A.length) := by
  have n : Paid [] (A.length+1) t.new := by
    have v := k.read.paid h
    rw [show (receive A b t.fee).length = (A ++ [b]).length+1 by simp [receive]] at weak
    rw [show A.length+1 = (A ++ [b]).length by simp] at v ⊢
    exact paid_project (by simp) (by simp) (k.read.formed form) weak v k.close
  refine ⟨n,?_⟩
  rw [Patch.result,paid_append,unpack,unpack]
  rw [← unpack t.before,k.tail,paid_append,unpack] at h
  exact ⟨n,(paid_shift (M := []) le_rfl).mpr ((paid_shift (M := []) le_rfl).mp h.2)⟩

end R5Z.HistRun
