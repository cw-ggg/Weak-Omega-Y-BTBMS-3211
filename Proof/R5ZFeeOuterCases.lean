import R5ZFeeOuterNames
/-! graded_provisional_cases.md (1) 的星号型。只核数字、自返字面条件和该次提价。 -/
set_option autoImplicit false
namespace R5Z.Outer.Y.Names
variable {a : ℕ}

def high (a j : ℕ) : Word := a :: block a j

def ending (a : ℕ) : Word := [8,13,a+12,a+17]

def target (a j : ℕ) := high a j ++ ending a

theorem no_weak (a j : ℕ) (l : 8 < a) :
    packet a (block a j ++ ending a) = block a j := by
  unfold packet
  rw [List.takeWhile_append_of_pos]
  · simp [ending,l.not_gt]
  intro x t
  simp [block] at t
  simp;omega

/-- 普通片内部不会再次开出可见的差二、差三。 -/
theorem run {c : State} (e : c.weak = a) (n : ℕ) {v : Word} {j : ℕ}
    (t : ∀ d : State, d.weak = a → owner 8 d.rev = owner 8 c.rev →
      good d v ∧ old (book j) d v) (l : 8 < a) :
    good c (List.replicate n (a+3) ++ v) ∧ old (book j) c (List.replicate n (a+3) ++ v) := by
  induction n generalizing c with
  | zero => exact t _ e rfl
  | succ n ih =>
    have h : hidden c (a+3) := ⟨by omega,by omega⟩
    have y : delta c (a+3) = 0 := if_pos h
    have z : (advance c (a+3)).weak = a := by simp [advance,h,e]
    have w : owner 8 (advance c (a+3)).rev = owner 8 c.rev := by
      change owner 8 ((a+3)::c.rev) = _
      rw [owner_cons,if_neg (by omega)]
    obtain ⟨s,b⟩ := ih z (fun d p q => t d p (q.trans w))
    rw [List.replicate_succ,List.cons_append,good,old]
    exact ⟨⟨by omega,by omega,by omega,s⟩,⟨fun r => (by omega),b⟩⟩

theorem shapes (j : ℕ) (l : 8 < a) {v : Word} (t : v = ending a ∨ v = []) :
    Candidate (high a j ++ v) ∧ old (book j) initial (high a j ++ v) := by
  let c := advance initial a
  let d := advance c (a+1)
  have x : delta initial a = a-4 := by simp [delta,hidden,initial,owner_cons,show 4 < a by omega]
  have e : c.weak = 0 := by simp [c,advance,show ¬hidden initial a by simp [initial,hidden],x,show a-4 ≠ 1 by omega]
  have y : delta c (a+1) = 1 := by
    simp [delta,hidden,e,show c.rev = a::initial.rev by rfl,owner_cons]
  have f : d.weak = a := by simp [d,advance,hidden,e,y]
  have r : owner 8 d.rev = 4 := by
    change owner 8 ((a+1)::a::[4,2,1]) = 4
    simp [owner_cons,show ¬a+1 < 8 by omega,l.not_gt]
  have b : packet a (block a j ++ v) = block a j := by
    rcases t with rfl|rfl
    · exact no_weak _ _ l
    rw [List.append_nil,all_packet]
  have k : ∀ g : State, g.weak = a → owner 8 g.rev = owner 8 d.rev →
      good g v ∧ old (book j) g v := by
    intro g q w
    rcases t with rfl|rfl
    · rw [r] at w
      simp [ending,good,old,delta,hidden,advance,w,q,l.not_gt,owner_cons,show 13 < a+12 by omega,show a ≠ 2 by omega,show a ≠ 3 by omega]
    exact ⟨trivial,trivial⟩
  obtain ⟨s,z⟩ := run f (j+1) k l
  refine ⟨⟨by simp [high],?_⟩,?_⟩
  · exact ⟨by omega,by omega,by omega,by omega,show delta c (a+1) ≠ 2 by omega,fun _ => show delta c (a+1) ≠ 3 by omega,s⟩
  exact ⟨fun _ => by omega,fun _ => ⟨[()],by
    change value j a (packet a (block a j ++ v)) = some (eps j)
    rw [b,value,if_pos rfl]⟩,z⟩

theorem take_all {p : ℕ → Bool} {v : Word} (b : ∀ x ∈ v, p x = true) : v.takeWhile p = v := by
  simpa using List.takeWhile_append_of_pos (l₂:=[]) b

theorem returned (j : ℕ) (l : 8 < a) : first (high a j) [] = some (high a j) := by
  have c : Candidate (high a j) := by
    simpa using (shapes j l (v:=[]) (.inr rfl)).1
  have g : ∀ x ∈ high a j, 7 < x := by
    intro x m; simp [high,block] at m;omega
  have w : (high a j).takeWhile (· != 7) = high a j :=
    take_all (fun x m => by simp [(g x m).ne'])
  have u : (high a j).takeWhile (· > 6) = high a j :=
    take_all (fun x m => by have := g x m;simp;omega)
  unfold first encode
  simp only [w,if_neg c.1,(no_star c.2).2,List.head?_cons,Option.map_some,u]

theorem sharp (j : ℕ) (l : 8 < a) :
    Candidate (target a j) ∧ Route Unit (target a j) [a,a+2] (some (high a (j+1))) ∧
    first (high a 0) [] = some (high a 0) ∧ high a 0 < target a j ∧
    target a j < high a (j+1) ∧ target a j < [a,a+2] := by
  obtain ⟨s,b⟩ := shapes j l (v:=ending a) (.inl rfl)
  refine ⟨s,Route.next (change a j l) b (returned _ l) (.stop _),returned _ l,?_,?_,?_⟩
  · change [a,a+1,a+3] < a :: (a+1) :: (List.replicate (j+1) (a+3) ++ ending a)
    rw [List.replicate_succ,List.cons_append]
    apply append_lt [a,a+1,a+3] (u:=[]) (v:=List.replicate j (a+3) ++ ending a)
    exact lt_of_le_of_ne (le_of_not_gt (List.not_lt_nil _)) (by simp [ending])
  · have e : high a (j+1) = high a j ++ [a+3] := by
      unfold high block;rw [List.replicate_succ'];rfl
    rw [e];exact append_lt _ (List.cons_lt_cons_iff.mpr (.inl (by omega)))
  · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,List.cons_lt_cons_iff.mpr (.inl (by omega))⟩)

end R5Z.Outer.Y.Names
