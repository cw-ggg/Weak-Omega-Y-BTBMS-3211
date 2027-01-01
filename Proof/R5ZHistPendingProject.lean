import R5ZHistPendingRead
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- 投影补全后任一列的后体，或止于最低链，或从完整原列之后投影得来。 -/
theorem origin (form : Formed V) (fin : Closes A (project w V) G) (eq : G.cols = P ++ c::U) :
    (U = [] ∨ U = closeLevel (A.length+P.length) c) ∨
    ∃ R, V.cols = P.map (move w 1) ++ move w 1 c :: R ∧
      Finish (A ++ (P ++ [c])) (project w (forest R)) (forest U) := by
  have ne : G ≠ Tree.empty := by rintro rfl;change [] = P ++ c::U at eq;simp at eq
  obtain ⟨B,l,r,J,q,H,a,R,rfl,k,u⟩ := last_origin form (.inr fin) ne
  obtain ⟨K,_,_,end0⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := end0.split
  rcases locate eq with ⟨W,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,y⟩
  · right
    refine ⟨W.map (move w 1) ++ (move w 1 l ++ (q,H)::a)::R,?_,?_⟩
    · change (P ++ c::W).map (move w 1) ++ _ = _
      rw [List.map_append,List.map_cons,List.append_assoc,List.cons_append]
    have step := remove_pre (B := P ++ [c]) (P := W) (by
      simpa only [List.append_assoc,List.singleton_append] using u :
      Finish A (lastBit ((P ++ [c]) ++ W) l r J)
        (forest (((P ++ [c]) ++ W) ++ (l ++ [(r,K)])::T)))
    rw [← k.project W] at step;exact step
  · exact .inl tail
  rcases tail with rfl|rfl
  · simp at y
  exact .inl (.inr (by rw [chain_tail y];congr 1;simp;omega))

theorem Law.projected (gap : Gap w 1 A B) (lt : w < A.length) (er : Early w s)
    (form : Formed V) (se : Sealed B V) (old : Law B V s) (fin : Closes A (project w V) G) : Law A G s := by
  intro U x P c R pos e
  rw [← List.append_assoc] at e
  have l := pos
  rw [List.length_append] at l
  rcases origin form fin e with terminal|⟨T,t,y⟩
  · intro _ _ _ _ _ _ m hi
    apply False.elim (hi.not_ge _)
    rcases terminal with rfl|rfl
    · exact empty_le_D3 _
    rw [List.length_append,show A.length+(U.length+P.length)=x+1+P.length by omega];exact m
  have v : V = forest ((U ++ (P ++ [c])).map (move w 1) ++ T) := by
    apply cols_inj
    change V.cols = (U ++ (P ++ [c])).map (move w 1) ++ T
    simpa using t
  have f := shorter_formed (F := forest T) form (by rw [v];exact fun _ m => List.mem_append.mpr (.inr m))
  rw [v] at se
  have a := seal_drop se
  rw [List.map_append,← List.append_assoc] at a
  rw [List.append_assoc U,← List.append_assoc A U] at y
  apply LocalTest.projected (gap.append U) (by omega) er _ f a y
  apply old
  · rw [List.length_append,List.length_map,gap.len];omega
  rw [List.map_append,List.append_assoc] at t;exact t

end R5Z.HistPending
