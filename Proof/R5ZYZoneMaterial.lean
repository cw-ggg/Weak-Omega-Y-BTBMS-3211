import R5ZYZoneSupport
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
open R5Z.Cantor
open R5Z.Thin (Piece pack)
open Ordinal hiding zero
open scoped Ordinal
variable {w z l c : Word} {bs cs : Blocks}

theorem take_mono {α : Type} [LinearOrder α] {us vs : List α}
    (h : us ≤ vs) (p : α → Bool) (hp : ∀ i j, p i = true → i ≤ j → p j = true) :
    us.takeWhile p ≤ vs.takeWhile p := by
  induction us generalizing vs with
  | nil => change [] ≤ vs.takeWhile p;cases vs.takeWhile p with
    | nil => exact le_rfl
    | cons => exact le_of_lt List.Lex.nil
  | cons i us ih =>
    cases vs with
    | nil => exact (h.not_gt (show [] < i :: us from List.Lex.nil)).elim
    | cons j vs =>
      rw [List.takeWhile_cons,List.takeWhile_cons]
      split
      next pi =>
        rcases lt_trichotomy i j with a|rfl|a
        · rw [if_pos (hp _ _ pi a.le)];exact le_of_lt (List.Lex.rel a)
        · rw [if_pos pi]
          exact List.cons_le_cons _ (ih (le_of_not_gt (fun g => h.not_gt (List.Lex.cons g))))
        exact (h.not_gt (List.Lex.rel a)).elim
      split
      · exact le_of_lt List.Lex.nil
      exact le_rfl

theorem above_mono (h : bs ≤ cs) (w : Word) : above w bs ≤ above w cs :=
  take_mono h _ (by simp only [decide_eq_true_eq];exact fun _ _ a b => a.trans_le b)

theorem occurs_le (h : R5Z.Thin.Shape s) (q : Relative s) (o : Weak.Occurs t s) : t.val ≤ s.val := by
  obtain ⟨k,r,_⟩ := o.bound
  have y := (Weak.occurrence CrownThin.primitive_ok h q).mpr ⟨_,o,CrownThin.primitive_ok k r⟩
  have f := (supported (Weak.read_log CrownThin.primitive_ok h q).1 _ y).2
  rw [(y_score ⟨_,(spec t).1⟩),position,(Weak.read_log CrownThin.primitive_ok h q).2] at f
  have v : R5Z.Thin.Shape t := .inr k.toThin
  have e : Thin.expo t = rank t := (isNormal_opow one_lt_omega0).strictMono.injective (v.power.symm.trans k.fixed.symm)
  exact (v.compare r h q).mp (e.trans_le f)

theorem high_take (p : Permitted w) (a : (m,l) ∈ SupportY.scan w)
    (r : s.val = 1 :: 2 :: unbias m l) (o : Weak.Occurs t s) : t.val ≤ material (m,l) := by
  obtain ⟨_,b,k⟩ := p
  have f := occurs_le (shape a r) (relative b k a r) o
  obtain ⟨x,e,y⟩ := high_base (.inr o.bound.1)
  rw [e,r] at f
  have g : x ≤ unbias m l := le_of_not_gt fun h => f.not_gt (List.Lex.cons (List.Lex.cons h))
  have z := take_mono g (fun i => decide (4 ≤ i)) (by simp only [decide_eq_true_eq];exact fun _ _ a b => a.trans b)
  have u : x.takeWhile (· ≥ 4) = x := by
    simpa using List.takeWhile_append_of_pos (l₁:=x) (l₂:=[]) (p:=(· ≥ 4)) (by simpa using y)
  rw [u] at z
  rw [e];exact List.cons_le_cons _ (List.cons_le_cons _ z)

theorem stopped (p : Piece) (xs : List Piece) :
    (p.rest.val.tail.map (· + 1) ++ xs.flatMap Piece.raw).takeWhile (· ≥ 4) = [] := by
  rcases p.thin with f|f
  · rw [f];simp only [List.tail_cons,List.map_nil,List.nil_append]
    cases xs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨_,k⟩ := x.strong.block.start
      rw [List.flatMap_cons,Piece.raw,k];rfl
  obtain ⟨_,k⟩ := f.start
  rw [k];rfl

theorem attained (p : Permitted w) (a : (m,l) ∈ SupportY.scan w) :
    material (m,l) = [1,2] ∨ ∃ t, InZone w t ∧ t.val = material (m,l) := by
  obtain ⟨s,e,q⟩ := restore p a
  obtain ⟨xs,⟨f,_⟩,_⟩ := R5Z.Thin.read (shape a e) q
  cases xs with
  | nil => simp [e,pack] at f
  | cons x xs =>
    obtain ⟨u,h⟩ := x.strong.block.start
    have k : ∀ i ∈ u, 4 ≤ i := by
      intro i v;exact x.strong.high i (by rw [h];exact v)
    have orig := f
    rw [e,pack,List.flatMap_cons,Piece.raw,h,List.tail_cons,List.cons_append,List.cons_append,List.append_assoc] at f
    have g := (List.cons.inj (List.cons.inj f).2).2
    have y : material (m,l) = x.head.val := by
      simp only [material,g,List.takeWhile_append_of_pos (p:=(· ≥ 4)) (by simpa using k : ∀ i ∈ u, decide (i ≥ 4) = true),stopped,List.append_nil,h]
    rcases x.strong with z|z
    · exact .inl (y.trans z)
    exact .inr ⟨_,⟨_,_,a,s,e,.first orig List.mem_cons_self z rfl⟩,y.symm⟩

theorem fold_max (xs : List Word) (w : Word) : IsGreatest {z | z = w ∨ z ∈ xs} (xs.foldl max w) := by
  induction xs generalizing w with
  | nil => exact ⟨.inl rfl,by rintro _ (rfl|m);exact le_rfl;contradiction⟩
  | cons a xs ih =>
    rw [List.foldl_cons]
    obtain ⟨h,f⟩ := ih (max w a)
    refine ⟨?_,?_⟩
    · rcases h with k|k
      · rw [k];rcases max_choice w a with e|e
        · exact .inl e
        exact .inr (List.mem_cons.mpr (.inl e))
      exact .inr (List.mem_cons_of_mem _ k)
    rintro t (rfl|k)
    · exact (le_max_left _ _).trans (f (.inl rfl))
    rcases List.mem_cons.mp k with rfl|k
    · exact (le_max_right _ _).trans (f (.inl rfl))
    exact f (.inr k)

theorem material_max (p : Permitted w) :
    IsGreatest {z | z = [1,2] ∨ ∃ t, InZone w t ∧ t.val = z} (best w [1,2]) := by
  obtain ⟨h,f⟩ := fold_max ((SupportY.scan w).map material) [1,2]
  refine ⟨?_,?_⟩
  · rcases h with k|k
    · exact .inl k
    obtain ⟨⟨m,l⟩,a,k⟩ := List.mem_map.mp k
    unfold best;rw [←k];exact attained p a
  rintro _ (rfl|⟨t,⟨m,l,a,s,g,o⟩,rfl⟩)
  · exact f (.inl rfl)
  exact (high_take p a g o).trans (f (.inr (List.mem_map_of_mem a)))

end R5ZYZone
