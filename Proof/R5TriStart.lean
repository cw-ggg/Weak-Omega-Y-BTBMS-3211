import R5TriStartGrowth

namespace R5TriStart
open IBLP IBLP.Shift IBLP.WF030 YNext YNext.Band
noncomputable section
variable {K i m x : ℕ} {X Y : Diagram} {f g : ℕ → ℕ}

theorem BaseRows.transfer (b : BaseRows K X f) (w : Track X f 16)
    (e : ∀ v, 0 < v → v ≤ f 14 → line Y v = line X v) : BaseRows K Y f := by
  have same : ∀ j, 0 < j → j ≤ 14 → line Y (f j) = line X (f j) :=
    fun j p l => e _ (w.pos p (by omega)) (w.le l (by decide))
  refine ⟨b.zero,?_,?_,?_,b.room,?_⟩
  · intro j h; rw [same _ (by omega) (by omega)];exact b.quiet j h
  · rw [same _ (by decide) (by decide)];exact b.bottom
  · intro j h; rw [same _ (by omega) (by omega)];exact b.blue j h
  intro j h t p q
  have r := b.room j h
  have z := w.le (by omega : 2*j+5 ≤ 14) (by decide)
  rw [e _ (by omega) (by omega)];exact b.twigs j h t p q

namespace StartRows
variable (s : StartRows K X f g)
include s

theorem retained : f 16 ≤ X.dropLast.length := by
  rw [s.joint,List.length_dropLast]
  have := (s.high (i:=0) (by decide)).2
  omega

theorem fullTrack (h : x≤21) : Track (expand X 21) (col X f x) 16 := by
  cases x with
  | zero =>
    have prior := s.sub (Nat.zero_le 21)
    rw [expand_zero] at prior
    exact (s.front.trim (List.dropLast_prefix _) s.retained).extend prior
  | succ x => exact (s.source (s.track x)).extend (s.sub h)

theorem chain (h : x<23) : Track (expand X 21) (col X f x) 14 := by
  rcases (show x≤21 ∨ x=22 by omega) with l|rfl
  · exact (s.fullTrack l).slice (by decide)
  exact (s.track 21).switch (fun _ u => s.mark _ u)

theorem jointCol (x : ℕ) : col X f x 16 = col X f (x+1) 0 := by
  rw [s.mark x (by decide)]
  exact congrArg (site X x) s.joint

theorem bound (h : x<23) : col X f x 14 ≤ col X f 22 14 := by
  have aux : ∀ j, x ≤ j → j ≤ 22 → col X f x 14 ≤ col X f j 14 := by
    intro j
    induction j with
    | zero => intro l _; rw [show x=0 by omega]
    | succ j ih =>
      intro l q
      rcases l.eq_or_lt with rfl|u
      · exact le_rfl
      have z := (s.fullTrack (x:=j) (by omega)).le (by decide : 14≤16) le_rfl
      rw [s.jointCol] at z
      exact (ih (by omega) (by omega)).trans
        (z.trans ((s.chain (x:=j+1) (by omega)).le (Nat.zero_le _) le_rfl))
  exact aux 22 (by omega) le_rfl

theorem rows (h : x<22) (p : 0 < i) (l : i≤14) :
    Vertical (expand X 21) (col X f x) (col X f (x+1)) i := by
  have e : Vertical (expand X x) (col X f x) (col X g x) i := by
    cases x with
    | zero =>
      have z := s.fit 0
      rw [expand_zero] at z ⊢
      exact (s.faces i p (by omega)).trim (List.dropLast_prefix _)
        (s.side.pos p (by omega)) ((s.side.le l (by decide)).trans z)
    | succ x => exact s.copied x p l
  have q := e.extend (s.sub (by omega : x≤21)) ((s.track x).pos p l)
    (((s.track x).le l le_rfl).trans (s.fit x))
  exact Vertical.congr q (fun _ _ => rfl) (fun _ u => s.mark x (u.trans l))

theorem grow : ∃ Y c, Path X Y ∧ Seed K Y c := by
  let c := col X f
  let Z := expand X 21
  let Y := Z.take (c 22 14)
  have sub : Y <+: Z := List.take_prefix _ _
  have last : c 22 14 = Y.length := by
    unfold Y
    rw [List.length_take,Nat.min_eq_left ((s.chain (x:=22) (by decide)).edge 13 (by decide)).bound]
  have lim (x : ℕ) (h : x<23) : c x 14 ≤ Y.length := (s.bound h).trans_eq last
  have p : Path X Z := (s.block 20).reaches
  have r : Path X Y := p.trans (Path.ofPrefix sub)
  refine ⟨Y,c,r,s.valid.trans r,?_,?_,?_,?_,last⟩
  · apply s.base.transfer s.front
    intro v a l
    have prior := s.sub (Nat.zero_le 21)
    rw [expand_zero] at prior
    have bound := (l.trans (s.front.le (by decide : 14≤16) le_rfl)).trans s.retained
    rw [←lineInitial sub (l.trans (lim 0 (by decide))) a,lineInitial prior bound a,
      lineInitial (List.dropLast_prefix _) bound a]
  · intro x h;exact (s.chain h).trim sub (lim x h)
  · intro x h
    have w := s.fullTrack (x:=x) (by omega)
    have u := w.between (by decide : 14≤16) le_rfl
    have v := w.strict (by decide : 14<16) le_rfl
    rw [s.jointCol] at u v
    have q := s.chain (x:=x+1) (by omega)
    exact ⟨u.trim sub ((q.le (Nat.zero_le _) le_rfl).trans (lim _ (by omega))),v⟩
  intro x h i a b
  have q := s.chain (x:=x+1) (by omega)
  exact (s.rows h a b).trim sub (q.pos a b) ((q.le b le_rfl).trans (lim _ (by omega)))

end StartRows

theorem seed (K : ℕ) (p : 0 < K) : ∃ X c, Path (op (F K) 8) X ∧ Seed K X c := by
  obtain ⟨Y,f,g,h,s⟩ := Tiles.read K p
  obtain ⟨X,c,r,w⟩ := s.grow
  exact ⟨X,c,h.trans r,w⟩

#print axioms StartRows.grow
#print axioms seed
end
end R5TriStart
