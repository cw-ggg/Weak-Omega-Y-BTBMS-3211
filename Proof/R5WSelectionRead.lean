import R5WSelectionCut

/-! 同一价的任一出现给出相同游标。每个固定事件有受控读法，
整张事件表另有随事件变化的有界读法。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WSelection
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef R5WRegister R5WDescent R5WChoose R5WLogic Classical
open R5WChart
open R5WFreeze (clear)
open R5WInternal R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : ℕ} (D : R5WCode.Decoder n) (names : BareRun.Named H)
  [LinearOrder A] [LinearOrder C] (P : R5WKeys.Parts H A C)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder H (G i)}
  {B : Rows H} (W : Groups B L) (F : Five H (n+2)) (p : ∀ i, Prices (L i))
  {z : A} (a : R5WPrices.Paid R W z)
  (eq : ∀ y, a.full y = text R D P y.val.1 y.val.2)

/- All parameters of the threshold come from one occurrence ticket. -/
def cut (e : Event (W.source p)) (x : Old V) :=
  if e ≤ middle _ then (W.scan F p).cut e x else
    if h : ∃ y, paid (W.source p) y (side _ e) = e then
      cursor R D names P x h.choose.val.1 h.choose.val.2 (side _ e)
    else (R5WFreeze.rows R names).len x

theorem early {e : Event (W.source p)} (l : e ≤ middle _) :
    cut R D names P W F p e = (W.scan F p).cut e := funext fun _ => if_pos l

theorem finish : cut R D names P W F p (last _) = (R5WFreeze.rows R names).len := by
  have l : middle (W.source p) < last _ := by_row _ (by simp [row,middle,last,R5WChart.single,R5WChart.site])
  have no : ¬∃ y, paid (W.source p) y (side (W.source p) (last _)) = last _ := by
    rintro ⟨y,q⟩
    exact (by_row _ (u := paid (W.source p) y (side (W.source p) (last _))) (e := last _)
      (by simp [row,paid,last,R5WChart.single,R5WChart.site])).ne q
  funext x
  rw [cut,if_neg l.not_ge,dif_neg no]

include eq in
theorem late (y : B.Occ) (b : Bool) (x : Old V) :
    cut R D names P W F p (paid _ y b) x = cursor R D names P x y.val.1 y.val.2 b := by
  let e := paid (W.source p) y b
  have l : middle _ < e := by_row _ (by simp [e,row,middle,paid,R5WChart.single,R5WChart.site])
  have h : ∃ u, paid (W.source p) u b = e := ⟨y,rfl⟩
  have s := (a.right p h.choose b).symm.trans ((congrArg (a.threshold p) h.choose_spec).trans (a.right p y b))
  rw [eq,eq] at s
  rw [cut,if_neg l.not_ge,show side _ (paid (W.source p) y b) = b from rfl,dif_pos h]
  exact ((cursor_iff R D names P x y.val.1 _ y.val.2 b).mp
    (s ▸ (stop_exists R D names P x h.choose.val.1 h.choose.val.2 b).choose_spec)).symm

include eq in
theorem local_read (c : B.clear = clear R names) (e : Event (W.source p)) :
    Bare.Endpoint.Local.Calc H {old} (cut R D names P W F p e) := by
  have start {t : Event (W.source p)} (l : t ≤ middle _) :
      Bare.Endpoint.Local.Calc H {old} (cut R D names P W F p t) := by
    rw [early R D names P W F p l]
    exact R5WFreeze.Safe.early W F p (c.symm ▸ R5WFreeze.Safe.clear_read R names) l
  rcases cases_event _ e with rfl|⟨k,h,b,rfl⟩|rfl|⟨y,b,rfl⟩|rfl
  · exact start (bottom _ _)
  · exact start (by_row _ (by simp [row,empty,middle,R5WChart.single,R5WChart.site])).le
  · exact start le_rfl
  · rw [show cut R D names P W F p (paid _ y b) = _ from funext (late R D names P W F p a eq y b)]
    exact cursor_def R D names P (Γ := {old}) (x := id) (y := fun _ => y.val.1) (j := fun _ => y.val.2)
      (.inl rfl) (.const _ (.old y.val.1.property)) (.const _ (.old (OldInduction.old H y.val.2).property)) b
  rw [finish]
  exact R5WFreeze.Safe.column_read R names (len_pr (get_pr R5WPool.loc_pr.left.left R5WPool.loc_pr.right))

variable {x y : X → Old V} {i j : X → Num V}

theorem cursor_outer (t : Term Γ (old ∘ x)) (u : Term Γ (old ∘ y))
    (v : Term Γ (nat ∘ j)) (w : Term Γ (nat ∘ i)) (b : Bool) :
    Def V Γ (fun z => cursor R D names P (x z) (y z) (j z) b = i z) := by
  let Δ := up (up {old (V := V)} (old (V := V))) (nat (V := V))
  have c : Bare.Endpoint.Local.Calc H Δ (fun z => cursor R D names P z.1.1 z.1.2 z.2 b) :=
      cursor_def R D names P (Γ := Δ) (x := fun z => z.1.1) (y := fun z => z.1.2) (j := Prod.snd)
        (((show Bare.Endpoint.Local.Term H {old} (old (V := V)) from .inl rfl).fst _).fst _)
        ((Bare.Endpoint.Local.Term.snd H _ _).fst _) (Bare.Endpoint.Local.Term.snd H _ _) b
  apply c.forget.comp (fun z => (((x z,y z),j z),i z))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨l,h⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact w
  · exact v
  · exact u
  obtain rfl : l = old := h
  exact t

theorem ticket_read {u : X → B.Occ} (d : Term Γ ((W.source p).code ∘ u))
    (t : Term Γ (old ∘ x)) (v : Term Γ (nat ∘ i)) (b : Bool) :
    Def V Γ (fun z => cursor R D names P (x z) (u z).val.1 (u z).val.2 b = i z) := by
  let Q := fun z (y : Old V) j => HeadClock.NameCode.pair H y (OldInduction.old H j) = B.ticket (u z) ∧
    cursor R D names P (x z) y j b = i z
  have r : Def V Γ (fun z => ∃ y j, Q z y j) := by
    refine HullTriangle.exOld H ?_
    intro Y Δ π m y a
    refine Def.ex (S := fun z : Y × Num V => Q (π z.1) (y z.1) z.2) ?_ (numbers H)
    refine (Rows.pair_def (r := y ∘ Prod.fst) (i := Prod.snd) (z := fun z => B.ticket (u (π z.1)))
      ((m.term d).fst nat) (a.fst nat) (Term.snd _ _)).and ?_
    exact cursor_outer R D names P (x := x ∘ π ∘ Prod.fst) (y := y ∘ Prod.fst)
      (i := i ∘ π ∘ Prod.fst) (j := Prod.snd) ((m.term t).fst nat) (a.fst nat) (Term.snd _ _) ((m.term v).fst nat) b
  refine r.congr fun z => ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨y,j,e,r⟩
  obtain ⟨eq,eq'⟩ := HeadClock.NameCode.pair_inj e
  rw [eq,OldInduction.old_inj H eq'] at r
  exact r

theorem paid_test {e : X → Event (W.source p)} (s : Term Γ ((events (W.source p) F).code ∘ e))
    (t : Term Γ (old ∘ x)) (v : Term Γ (nat ∘ i)) :
    Def V Γ (fun z => ∃ b y, paid (W.source p) y b = e z ∧
      cursor R D names P (x z) y.val.1 y.val.2 b = i z) := by
  let Q := W.source p
  refine Def.any (p := fun b z => ∃ y, paid Q y b = e z ∧
    cursor R D names P (x z) y.val.1 y.val.2 b = i z) H.height ?_
  intro b
  have m := stamp_def F 3 b (Γ := up Γ Q.code) (fun z => Q.key z.2)
    (fun k => (Q.read k).comp Prod.snd (by rintro _ rfl;exact Term.snd _ _)) (s.fst Q.code)
  have f : Def V (up Γ Q.code) (fun z => paid Q z.2 b = e z.1) :=
    m.congr fun z => (stamp_inj F).eq_iff.trans (Subtype.val_injective.eq_iff (a := paid Q z.2 b) (b := e z.1))
  exact (f.and (ticket_read R D names P W p (u := Prod.snd) (x := x ∘ Prod.fst) (i := i ∘ Prod.fst)
    (Term.snd _ _) (t.fst _) (v.fst _) b)).ex Q.cover

include eq in
theorem read : Calc H (up {(events (W.source p) F).code} old) (fun z => cut R D names P W F p z.1 z.2) := by
  let Q := W.source p
  let J := events Q F
  have t : Term {J.code} J.code := .inl rfl
  have e : Def V {J.code} (fun z => z ≤ middle Q) :=
    J.le (g := id) (h := fun _ => middle Q) t (Term.const _)
  have f : Def V {J.code} (fun z => z = last Q) :=
    (Def.eq t (Term.const (J.code (last Q)))).congr fun z =>
      (stamp_inj F).eq_iff.trans (Subtype.val_injective.eq_iff (a := z) (b := last Q))
  have l : Calc H (up {J.code} old) (fun z => (R5WFreeze.rows R names).len z.2) :=
    (R5WFreeze.rows R names).lengths.comp Prod.snd (by rintro _ rfl;exact Term.snd _ _)
  have q := paid_test (Γ := up (up {J.code} (old (V := V))) nat) R D names P W F p (e := fun z => z.1.1) (x := fun z => z.1.2) (i := Prod.snd)
    ((t.fst old).fst nat) ((Term.snd _ _).fst _) (Term.snd _ _)
  refine ((((e.fst old).fst nat).and (W.scan F p).read).or
    ((((f.fst old).fst nat).and l).or q)).congr ?_
  rintro ⟨⟨u,x⟩,i⟩
  dsimp only
  constructor
  · rintro (⟨r,h⟩|⟨rfl,h⟩|⟨b,y,rfl,h⟩)
    · rw [early R D names P W F p r];exact h
    · rw [finish];exact h
    rw [late R D names P W F p a eq];exact h
  intro h
  rcases cases_event _ u with rfl|⟨j,m,b,rfl⟩|rfl|⟨y,b,rfl⟩|rfl
  · rw [early R D names P W F p (bottom _ _)] at h
    exact .inl ⟨bottom _ _,h⟩
  · have r : empty Q j m b ≤ middle _ := (by_row _ (by simp [row,empty,middle,R5WChart.single,R5WChart.site])).le
    rw [early R D names P W F p r] at h
    exact .inl ⟨r,h⟩
  · rw [early R D names P W F p le_rfl] at h
    exact .inl ⟨le_rfl,h⟩
  · rw [late R D names P W F p a eq] at h
    exact .inr (.inr ⟨b,y,rfl,h⟩)
  rw [finish] at h
  exact .inr (.inl ⟨rfl,h⟩)

include eq in
theorem exact_cut (c : B.clear = clear R names) (e : Event (W.source p)) (x : Old V)
    (survives : middle _ < e → B.len x = (R5WFreeze.rows R names).len x) :
    cut R D names P W F p e x = (W.scan F p).cut e x := by
  by_cases l : e ≤ middle _
  · rw [early R D names P W F p l]
  have s := survives (not_le.mp l)
  rcases cases_event _ e with rfl|⟨i,h,b,rfl⟩|rfl|⟨y,b,rfl⟩|rfl
  · exact (l (bottom _ _)).elim
  · exact (l (by_row _ (by simp [row,empty,middle,R5WChart.single,R5WChart.site])).le).elim
  · exact (l le_rfl).elim
  swap
  · rw [finish,Scan.finish];exact s.symm
  rw [late R D names P W F p a eq]
  let O := R5WFreeze.rows R names
  let test := fun i => pass R D names P x i (text R D P y.val.1 y.val.2) b
  let u := paid (W.source p) y b
  have active (i) : O.active x i ↔ B.active x i := by
    unfold Rows.active
    rw [s,c];rfl
  have pos {i} (h : O.active x i) := (W.positive F p ⟨(x,i),(active i).mp h⟩ y b).trans
      (or_congr (a.compare ..) (and_congr_left' (a.same ..)))
  apply (cursor_iff R D names P _ _ _ _ _).mp
  letI := numOrder H
  have q (i) : test i ↔ i < (W.scan F p).cut u x := by
    have v : i < O.clear x → i < (W.scan F p).cut u x := by
      have m := (W.scan F p).mono x (not_le.mp l).le
      rw [W.middle_cut,c] at m
      exact fun r => r.trans_le m
    constructor
    · rintro (t|⟨h,f⟩)
      · exact v t
      apply (pos h).mpr
      rw [eq,eq];exact f
    intro r
    apply or_iff_not_imp_left.mpr
    intro m
    have h : O.active x i := ⟨le_of_not_gt m,s ▸ ((W.scan F p).slot _ _ _ |>.mp r).1⟩
    have t := (pos h).mp r
    rw [eq,eq] at t
    exact ⟨h,t⟩
  exact ⟨fun h => ((q _).mp h).false,fun i j => (q i).mpr j⟩
end
end R5WSelection
