import R5WLimitsBound

/-! A limit in the finite lexicographic chart has a genuinely varying
digit on the final row. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChart
variable {U E K S X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} {F : Source H n X} {t : Event F}

/-- Extend a monotone digit from one tail by zero. -/
theorem digit_def (D : Five H (n+2)) (B : Events V (Set.Iio t))
    (same : B.code = fun u => (events F D).code u.val)
    (i : Set.Iio t) (j : Fin (n+1)) : Eval V {B.code} mark
      (fun e => if i ≤ e then key F e.val j else zero H) := by
  have r : Eval V {B.code} mark (fun e => key F e.val j) := by
    apply Eval.comp (key_eval F D j) Subtype.val
    rintro _ rfl
    exact .inl (by rw [same]; rfl)
  have z : Eval V {B.code} mark (fun _ => zero H) := Eval.of_term mark_inj (Term.const _)
  have a := (B.le (Γ := {B.code}) (g := fun _ => i) (h := id) (Term.const _) (.inl rfl)).fst (mark (H := H))
  apply ((a.and r).or (a.neg.and z)).congr
  rintro ⟨e,x⟩
  by_cases h : i ≤ e <;> simp [h]

theorem varying (D : Five H (n+2)) (B : Events V (Set.Iio t))
    (same : B.code = fun u => (events F D).code u.val)
    (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t) :
    ∃ c : Set.Iio t → O H, Eval V {B.code} mark c ∧ Monotone c ∧ ∀ x, ∃ y, c x < c y := by
  let r : Set.Iio t → Fin 5 := fun u => row F u.val
  obtain ⟨_,⟨⟨i,rfl⟩,big⟩⟩ := (Set.toFinite (Set.range r)).exists_maximalFor id _
    ⟨_,Classical.choice ne,rfl⟩
  have sameRow (e : Set.Iio t) (l : i ≤ e) : r i = r e := by
    have le : r i ≤ r e := le_of_not_gt fun a => l.not_gt (by_row F a)
    exact le_antisymm le (big ⟨e,rfl⟩ le)
  let k := fun e : Set.Iio t => key F e.val
  have next (j : Set.Iio t) : ∃ u : Set.Iio t, j < u := by
    obtain ⟨u,h,q⟩ := many j.val j.property
    exact ⟨⟨u,q⟩,h⟩
  by_contra no
  have fix (m : ℕ) : ∃ u : Set.Iio t, i ≤ u ∧
      ∀ y, u ≤ y → ∀ j : Fin (n+1), j.val < m → k u j = k y j := by
    induction m with
    | zero => exact ⟨i,le_rfl,fun _ _ j l => (Nat.not_lt_zero j.val l).elim⟩
    | succ m ih =>
      obtain ⟨u,iu,p⟩ := ih
      by_cases high : m < n+1
      swap
      · exact ⟨u,iu,fun y l j _ => p y l j (j.isLt.trans_le (le_of_not_gt high))⟩
      let j : Fin (n+1) := ⟨m,high⟩
      let c := fun x : Set.Iio t => if u ≤ x then k x j else zero H
      have mono : Monotone c := by
        intro x y le
        by_cases l : u ≤ x
        swap
        · exact (show c x = zero H from if_neg l) ▸ HeadClock.zero_le H (c y)
        have g := l.trans le
        simp only [c,if_pos l,if_pos g]
        rcases le.eq_or_lt with rfl|lt
        · exact le_rfl
        have rowEq : row F x.val = row F y.val :=
          (sameRow _ (iu.trans l)).symm.trans (sameRow _ (iu.trans g))
        rcases (R5WChart.lt_iff F x.val y.val).mp lt with bad|⟨_,r⟩
        · exact (bad.ne rowEq).elim
        rcases r with ⟨s,b,v⟩|⟨eq,_⟩
        · rcases lt_trichotomy s j with t|rfl|t
          · exact (v.ne ((p _ l s t).symm.trans (p _ g s t))).elim
          · exact v.le
          exact (b j t).le
        exact (congrArg (fun z : R5WClock.Key H n => z j) eq).le
      have stable : ¬∀ x, ∃ y, c x < c y := fun a => no ⟨c,digit_def D B same u j,mono,a⟩
      push Not at stable
      obtain ⟨v,hv⟩ := stable
      let z := max u v
      have uz : u ≤ z := le_max_left ..
      refine ⟨z,iu.trans uz,fun y l s sl => ?_⟩
      rcases (Nat.le_of_lt_succ sl).eq_or_lt with e|t
      · obtain rfl : s = j := Fin.ext e
        have eq := le_antisymm (mono l) ((hv y).trans (mono (le_max_right ..)))
        simpa only [c,if_pos uz,if_pos (uz.trans l)] using eq
      exact (p _ uz s t).symm.trans (p _ (uz.trans l) s t)
  obtain ⟨u,iu,p⟩ := fix (n+1)
  have sign (x y : Set.Iio t) (l : u ≤ x) (lt : x < y) : side F x.val < side F y.val := by
    have r : row F x.val = row F y.val :=
      (sameRow _ (iu.trans l)).symm.trans (sameRow _ (iu.trans (l.trans lt.le)))
    have kEq : key F x.val = key F y.val := by
      apply ofLex.injective
      funext j
      exact (p _ l j j.isLt).symm.trans (p _ (l.trans lt.le) j j.isLt)
    rcases (R5WChart.lt_iff F x.val y.val).mp lt with a|⟨_,b|⟨_,s⟩⟩
    · exact (a.ne r).elim
    · exact (b.ne kEq).elim
    exact s
  obtain ⟨v,l⟩ := next u
  obtain ⟨w,m⟩ := next v
  have a := sign u v le_rfl l
  have b := sign v w l.le m
  cases h : side F v.val <;> simp [h] at a b
  · cases e : side F u.val <;> simp [e] at a
    exact (by decide : ¬true < false) a
  cases e : side F w.val <;> simp [e] at b
  exact (by decide : ¬true < false) b

variable {Z : Source M.toHeadData n X} {s : Event Z}

/-- The alternative covers the actual sparse event subset, including an
empty positive grade. It does not presume that a sample graph is old. -/
theorem cofinality (D : Five M.toHeadData (n+2)) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (ne : Nonempty (Set.Iio s)) (many : ∀ i, i < s → ∃ j, i < j ∧ j < s) :
    Wide M.toHeadData (events Z D) s ∨ ∃ p : Num V → Set.Iio s,
      (letI := numOrder M.toHeadData; Monotone p) ∧
      Eval V {nat} (fun e : Set.Iio s => (events Z D).code e.val) p ∧ Cofinal M.toHeadData p := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨B,e⟩ := (stamped Z D).before H s
  obtain ⟨c,read,mono,vary⟩ := varying D B e ne many
  by_cases high : ∀ a, ∃ x, a < c x
  · exact .inl ⟨B,e,⟨c,read,mono,high⟩⟩
  push Not at high
  have m : Stamped B := by
    intro i j
    rw [e]
    exact stamped Z D i.val j.val
  obtain ⟨p,r,l,q⟩ := bounded_sample m names h c read mono vary high
  rw [e] at r
  exact .inr ⟨p,l,r,fun u l => q ⟨u,l⟩⟩
end R5WLimits
