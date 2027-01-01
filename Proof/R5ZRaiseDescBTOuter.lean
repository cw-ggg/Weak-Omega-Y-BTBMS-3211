import R5ZRaiseDescBTAlign
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

theorem doubleRow (es : Slots) (z : f 1 = 0) (u : ∀ e ∈ es, e.2.1.cols = [] → e.2.2.cols = [])
    (eq : src es = twice 1) : dst f es = doubleRoot := by
  rcases es with _|⟨⟨i,x,y⟩,_|⟨⟨j,v,w⟩,_|⟨a,es⟩⟩⟩ <;> simp [src,twice] at eq
  obtain ⟨⟨a1,a2⟩,b1,b2⟩ := eq;subst i x j v
  have a := u _ (.head _) rfl;have b := u _ (.tail _ (.head _)) rfl
  change y.cols = [] at a;change w.cols = [] at b
  cases y;cases w;rw [Tree.cols] at a b;subst_vars
  simp [dst,z,doubleRoot,lowRoot];rfl

theorem doubleKept (a : Align (Charged b) s t f n cs ds) (l : Link s t f)
    (live : Live s 1) (z : f 1 = 0) (o : Outer cs) (m : twice 1 ∈ cs) : doubleRoot ∈ ds := by
  induction a with
  | nil => contradiction
  | @keep s t f n cs ds es _ _ _ k _ _ ih =>
    rcases List.mem_cons.mp m with eq|m
    · rw [doubleRow es z (fun e j => (k e j).same.empty.mpr) eq.symm];exact .head _
    exact .tail _ (ih (l.push _) (live.append _) (by rw [extend,if_pos live.lt,z])
      (fun _ h => o _ (.tail _ h)) m)
  | @gap s t f n cs ds p c xs ys w g k inv charge _ _ _ ih =>
    have ne : p ≠ 1 := by rintro rfl;exact (o _ (.head _)).2 k
    have v : 1 < p := lt_of_not_ge fun r => (l.lt _ _ g live (lt_of_le_of_ne r ne)).not_ge (by omega)
    have bl := charge.ready.shape.blocks;rw [charge.ready.back] at bl
    have hi := R5ZTreeBT.put_high g.lt bl;rw [inv] at hi
    rw [← List.cons_append] at m
    rcases List.mem_append.mp m with j|j
    · exact (v.not_ge (of_decide_eq_true (hi _ j))).elim
    exact .tail _ (List.mem_append_right _ (ih (l.skip _ _) (live.append _) z
      (fun _ h => o _ (.tail _ (List.mem_append_right _ h))) j))

end R5ZRaiseDescBT
