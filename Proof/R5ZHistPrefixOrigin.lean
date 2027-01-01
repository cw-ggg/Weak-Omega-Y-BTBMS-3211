import R5ZHistPrefixPending
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

/-- 下一完整冠若不是末路本身，它的整个后缀仍是上一步读入后缀的投影补全。 -/
theorem afterCrown (base : A.length = w+1) (form : Formed V)
    (fin : Closes A (project w V) G) (eq : G.cols = P ++ c::U) (pay : paysFirst c w) :
    (U = [] ∨ U = closeLevel (w+1+P.length) c) ∨
    ∃ R, V.cols = P.map (move w 1) ++ move w 1 c :: R ∧
      Finish (A ++ (P ++ [c])) (project w (forest R)) (forest U) := by
  have ne : G ≠ Tree.empty := by rintro rfl;simp [Tree.empty,Tree.cols] at eq
  obtain ⟨B,l,r,J,q,H,a,R,rfl,k,u⟩ := last_origin form (.inr fin) ne
  obtain ⟨K,_,_,end0⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := end0.split
  rcases locate eq with ⟨W,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,y⟩
  · right
    refine ⟨W.map (move w 1) ++ (move w 1 l ++ (q,H)::a)::R,by simp [original,forest,Tree.cols],?_⟩
    have step := remove_pre (B := P ++ [c]) (P := W) (by
      simpa only [List.append_assoc,List.singleton_append] using u :
      Finish A (lastBit ((P ++ [c]) ++ W) l r J)
        (forest (((P ++ [c]) ++ W) ++ (l ++ [(r,K)])::T)))
    rw [← k.project W] at step;exact step
  · rw [base] at tail;exact .inl tail
  rcases tail with rfl|rfl
  · simp at y
  have m : (closeLevel (A.length+B.length) (l ++ [(r,K)]))[W.length]? = some c := by
    rw [y,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  obtain ⟨_,f⟩ := chain_step m
  have e := Option.some.inj (pay.symm.trans (next_first f))
  omega
end R5Z.HistPrefix
