import R5ZFullTermBudget

namespace R5ZFullTerm
open R5Z.Cantor R5Z.Cantor.Queries
set_option maxHeartbeats 2300000
variable {X Z : Type} [LinearOrder X] {A : Site X} {F : Face X} {G : Face Z}
  {D : Site Z} {f g : X → Option Z} {N : Names X} {S : X → Prop} {read : List X → X}

/-- 收集一棵字母树中每个头实际交给头函数的压紧代表。 -/
def atLetter (A : Site X) (F : Face X) (d : X) :=
  (Named.scanAt (A.size d) (A.tree d)).1.filterMap F.dense

def atQuery (A : Site X) (F : Face X) : ℕ → X → List X :=
  Nat.rec (motive := fun _ => X → List X) (fun _ => []) (fun _ prev x =>
    (A.q.calls x).flatMap prev ++ (A.q.blocks x).flatMap (atLetter A F))

def requests (A : Site X) (F : Face X) (x : X) :=
  let u := A.c.read x
  (Table.collect u.budget u.term).flatMap fun t => atQuery A F (A.q.width t + 1) t

variable (a : A.Source N S F.real) (b : A.q.Alphabet N S read) (u : F.Model N)
include a u in
theorem letter_fin {d z : X} (s : S d) (i : z ∈ atLetter A F d) : F.Fin z := by
  obtain ⟨h,j,e⟩ := List.mem_filterMap.mp i
  rw [Named.scan (a.height_le s)] at j
  have r := a.real d s h j
  obtain ⟨_,k,v,t,_⟩ := u.law.numbered u.ready.toCorrect r (u.law.valid _ r) (List.Subset.refl _)
  obtain rfl := Option.some.inj (e.symm.trans k)
  exact ⟨v,t⟩

include a b u in
theorem query_fin {x z : X} {n : ℕ} (s : Fixed N x) (i : z ∈ atQuery A F n x) : F.Fin z := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_append.mp i with j|j
    · obtain ⟨y,k,l⟩ := List.mem_flatMap.mp j
      exact ih (b.step.descend s k).1 l
    obtain ⟨d,k,l⟩ := List.mem_flatMap.mp j
    exact letter_fin a u ((b.valid s).2.1 d k) l

include a b u in
theorem requests_fin (p : N.point) : ∀ z ∈ requests A F (N.raw p), F.Fin z := by
  intro z i
  obtain ⟨x,k,l⟩ := List.mem_flatMap.mp i
  rw [Table.collect_eq (A.c.read (N.raw p)).bound] at k
  exact query_fin a b u (supported (a.ready.read p).1 _ k).1 l

theorem same_letter {d : X} (e : R5ZTipDepth.Agree f g (atLetter A F d)) (ys : List Z) :
    A.letter D (F.alphabet G f) d ys = A.letter D (F.alphabet G g) d ys := by
  let lookup := fun x => ((A.q.support d).zip ys).lookup x
  have eq (l : (A.tree d).height ≤ A.size d) :
      A.direct D (F.alphabet G f) lookup (A.size d) (A.tree d) =
      A.direct D (F.alphabet G g) lookup (A.size d) (A.tree d) := by
    apply LiftRun.same
    intro h j
    unfold applyBlock Face.alphabet
    cases r : F.dense h with
    | none => rfl
    | some z =>
      have p : z ∈ atLetter A F d := List.mem_filterMap.mpr ⟨h,by rw [Named.scan l]; exact j,r⟩
      simp only [Option.bind_some,e _ p]
  by_cases l : (A.tree d).height ≤ A.size d
  · exact congrArg (Option.map (D.pack (A.size d))) (eq l)
  have fail (k : X → Option Z) : A.direct D (F.alphabet G k) lookup (A.size d) (A.tree d) = none := by
    cases r : A.direct D (F.alphabet G k) lookup (A.size d) (A.tree d) with
    | none => rfl
    | some t => exact (l (R5ZTipDepth.mapped r)).elim
  exact congrArg (Option.map (D.pack (A.size d))) ((fail f).trans (fail g).symm)

theorem same_query {x : X} {n : ℕ} (e : R5ZTipDepth.Agree f g (atQuery A F n x))
    (load : List Z → Z) :
    A.q.run (A.q.writer (A.letter D (F.alphabet G f)) load) n x =
    A.q.run (A.q.writer (A.letter D (F.alphabet G g)) load) n x := by
  let w := fun k => A.q.writer (A.letter D (F.alphabet G k)) load
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have s : (A.q.calls x).mapM (A.q.run (w f) n) = (A.q.calls x).mapM (A.q.run (w g) n) := by
      apply Table.map_same
      intro y j
      exact ih fun z i => e _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,j,i⟩))
    have t : w f x = w g x := by
      funext ys
      apply congrArg (Option.map load)
      apply Table.map_same
      intro d j
      have h := funext (same_letter (D:=D) (G:=G) (d:=d) (A:=A) (F:=F) (f:=f) (g:=g)
        (fun z i => e _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,j,i⟩))))
      unfold applyBlock
      rw [h]
    exact congrArg₂ Option.bind s t

theorem same_value {x : X} (e : R5ZTipDepth.Agree f g (requests A F x)) (load : List Z → Z) :
    A.q.value A.c D.c (A.letter D (F.alphabet G f)) load x =
    A.q.value A.c D.c (A.letter D (F.alphabet G g)) load x := by
  apply Site.restricted
  intro t j
  unfold convert resolve
  apply same_query
  intro z i
  apply e
  exact List.mem_flatMap.mpr ⟨t,by rw [Table.collect_eq (A.c.read x).bound]; exact j,i⟩
end R5ZFullTerm
