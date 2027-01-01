import R5ZStableManyBTGate
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

theorem fourth_retained (gap : Gap w 1 A R) (old : Fourth R (move w 1 a) V)
    (done : Finish (A ++ [a]) (project w V) G) (ch : Limits (A ++ [a]).length G)
    (v : Place (A ++ [a]).length G B c H) (f : Aligned w B U) (y : Tied w (A ++ [a]).length B U c H)
    (z : Place ((A ++ [a]).length+1) V U (move w 1 c) J) (e : ReturnAt A.length a (A ++ [a] ++ B) c i)
    (k0 : Ordinary A.length a (due (priceRow (A ++ [a] ++ B).length c) i)) :
    J ≤ shift w 1 (shift A.length ((A ++ [a] ++ B).length-A.length) G) := by
  let T := R ++ [move w 1 a]
  have len : T.length = (A ++ [a]).length+1 := by simp [T,gap.len]
  have r := aligned_compatible T f
  have m := shield_light (i := i) ch v y (show w ≤ (A ++ [a]).length by have := gap.start;simp;omega) len
  have k := stack_return gap.start gap.len e
  have h : PhysBT.read (T ++ B.map (move w 1)) R.length = PhysBT.read (T ++ U) R.length := by
    rw [PhysBT.read,PhysBT.read,List.getElem?_append_left (by simp [T] : R.length < T.length),
      List.getElem?_append_left (by simp [T] : R.length < T.length)]
  have u := shield_exit r m h k.1
  have t : ReturnAt R.length (move w 1 a) (T ++ U) (move w 1 c) i :=
    ⟨u,by rw [← r.1];exact k.2⟩
  rw [← len] at z
  have upper := old _ _ _ i z t
  have mv := moved_inner 1 (show w ≤ (A ++ [a] ++ B).length by have := gap.start;simp;omega) c
  unfold PhysBT.row at mv
  rw [show (T ++ U).length = (A ++ [a] ++ B).length+1 by simp [T,gap.len,f.length_eq];omega,
    mv,moved_due,gap.len,move_ordinary gap.start] at upper
  specialize upper k0
  rw [Nat.add_sub_add_right] at upper
  have g : V ≤ shift w 1 G := (project_le _ _ _).mp (done.elim Eq.ge Closes.ext)
  rw [← shift_square gap.start]
  exact upper.trans (shift_le_shift_D3 _ _ g)

theorem fourth_origin (gap : Gap w 1 A R) (old : Fourth R (move w 1 a) V)
    (done : Finish (A ++ [a]) (project w V) G) (ch : Limits (A ++ [a]).length G)
    (base : Host A a) (lo : forest (closeLevel A.length a) ≤ G) (se : Sealed (A ++ [a]) G)
    (cost : Front A.length G) (n : Rows (A ++ [a]).length G)
    (v : Place (A ++ [a]).length G B c H) (org : Origin w (A ++ [a]) V B c H)
    (e : ReturnAt A.length a (A ++ [a] ++ B) c i)
    (k0 : Ordinary A.length a (due (priceRow (A ++ [a] ++ B).length c) i)) :
    H ≤ shift A.length ((A ++ [a] ++ B).length-A.length) G := by
  induction org with
  | terminal y => exact clear_terminal base.ear lo cost n v e y
  | @retained B U c F J r y z u =>
    have p := (List.prefix_append A [a]).trans (List.prefix_append _ B)
    exact u _ (sealed_upper base.active se p c) (fourth_retained gap old done ch v r y z e k0)
  | @copied P U a' c b F j made link _ ih =>
    let X := A ++ [a]
    have p : X ++ P ++ [a'] <+: X ++ (P ++ [a'] ++ U) ++ [c] := ⟨U ++ [c],by simp⟩
    have z := revisit_copy P X _ link v
    have sum := sound_prefix (column_sound base.sound n z) p
    have len := (List.getElem?_eq_some_iff.mp made).1
    have u := filled_copies U sum len
    have gt : A.length ≤ (X ++ P).length := by simp [X]
    have prior := ih z
    rw [← List.append_assoc (A ++ [a]),← List.append_assoc (A ++ [a]),← List.append_assoc (A ++ [a])] at e k0 ⊢
    rw [← List.append_assoc (A ++ [a]),← List.append_assoc (A ++ [a])] at prior
    have k := prior (return_copy u gt e)
    have mv := moved_inner (j+1) u.size.le c
    unfold PhysBT.row at mv
    change Ordinary A.length a (due (priceRow (filled (X ++ P) a' (j+1) U).length (move (X ++ P).length (j+1) c)) i) at k0
    rw [u.len,mv,moved_due] at k0
    specialize k (fun er => by
      have eq : fees (X ++ P).length (j+1) (due (priceRow (X ++ P ++ [a'] ++ U).length c) i) = _ := early_fixed (j+1) gt er
      rw [eq] at k0;exact k0 er)
    change _ ≤ shift A.length ((filled (X ++ P) a' (j+1) U).length-A.length) G
    rw [u.len,← gap_comp _ gt u.size.le]
    exact shift_le_shift_D3 _ _ k

theorem project_fourth (gap : Gap w 1 A R) (old : Fourth R (move w 1 a) V) (form : Formed V)
    (done : Finish (A ++ [a]) (project w V) G) (ch : Limits (A ++ [a]).length G)
    (base : Host A a) (se : Sealed A (forest (a::G.cols))) (cost : Front A.length G)
    (n : Rows (A ++ [a]).length G) : Fourth A a G := by
  have s := (seal_cons.mp se).2.2
  rw [unpack] at s
  have lo : forest (closeLevel A.length a) ≤ G := by
    cases se with
    | node l _ =>
      have y := (Agree.refl _).public_tail (by simp : A.length < (A ++ [a]).length) base.active G.cols
      rw [List.append_assoc] at y
      exact (closed_here l y).trans_eq (unpack _)
  intro B c H i v e k0
  have hi := gap.start
  exact fourth_origin gap old done ch base lo s cost n v (survey (by simp;omega) form done _ _ _ v) e k0

theorem lift_fourths (g : Gap w 1 A B) (base : Sound A) (k : Last w l p J q H c R)
    (f : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (old : FourthRows B (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R))
    (form : Formed (original w P l q H c R))
    (s : Sealed A (forest (P ++ (l ++ [(p,K)])::T)))
    (n : Fit A.length (forest (P ++ (l ++ [(p,K)])::T)))
    (paid : Paid [] A.length (forest (P ++ (l ++ [(p,K)])::T)))
    (cost : Ledger A (P ++ (l ++ [(p,K)])::T))
    (tail : T = [] ∨ T = closeLevel (A.length+P.length) (l ++ [(p,K)])) :
    FourthRows A (P ++ (l ++ [(p,K)])::T) := by
  induction P generalizing A B with
  | nil =>
    rcases tail with rfl|rfl
    · rw [List.nil_append,fourths_cons]
      exact ⟨fun _ _ _ _ _ v => (empty_no_place v).elim,by simp [FourthRows]⟩
    intro U a T eq pub B c F i v e _
    exact minimum_margins base n paid U a T eq pub B c F i v e
  | cons a P ih =>
    have r := remove_pre (B := [a]) (P := P) f
    obtain ⟨u,t⟩ := fourths_cons.mp old
    obtain ⟨sl,_,y⟩ := seal_cons.mp s
    obtain ⟨o,v⟩ := fit_cons.mp n
    obtain ⟨l0,l1⟩ := ledger_cons.mp cost
    have m : Formed (original w P l q H c R) :=
      Protect.shorter_formed form (fun _ h => List.mem_cons_of_mem _ h)
    have sound := sound_head base (fit_cons.mpr ⟨o,v⟩)
    have z := (paid_cons.mp paid).2
    have eq : (A ++ [a]).length+P.length=A.length+(a::P).length := by simp;omega
    refine fourths_cons.mpr ⟨?_,ih (g.append [a]) sound r t m y (by simpa using v) (by simpa using z) l1
      (by rw [eq];exact tail)⟩
    intro pub
    have pub' : Public (B ++ [move w 1 a]) B.length := by
      simpa [Active] using (g.active [] a).mp (by simpa [Active] using pub)
    refine project_fourth (V := original w P l q H c R) g (u pub') m ?_ (paid_limits (by simpa using z)) ⟨sound,o.ord,pub,sl⟩ s
      (l0 pub) (by simpa using v.2)
    rw [k.project];exact r

theorem project_fourths (g : Gap w 1 A B) (base : Sound A) (v : Formed V)
    (old : FourthRows B V.cols) (f : Closes A (project w V) G) (s : Sealed A G) (n : Fit A.length G)
    (paid : Paid [] A.length G) (cost : Ledger A G.cols) : FourthRows A G.cols := by
  by_cases off : G = Tree.empty
  · rw [off];simp [Tree.empty,Tree.cols,FourthRows]
  obtain ⟨P,l,p,J,q,H,c,R,rfl,k,u⟩ := last_origin v (.inr f) off
  obtain ⟨K,_,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := fin.split
  exact lift_fourths g base k u old v s n paid cost tail

theorem write_fourths (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (n : Fit (A.length+1) t.new) (c : Check A b t)
    (sel : Selection A b t.fee t.kept t.read D) (old : FourthRows (A ++ [b]) D.cols)
    (ch : Limits (A.length+1) t.new) (st : Store A b t.new) :
    Fourth (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read ∧ FourthRows (A ++ [b]) t.new.cols := by
  obtain ⟨r,l⟩ := fourths_cons.mp (read_fourths h sel w.key.1 old)
  have f := w.read.formed o.fit.1
  have s := w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 c.weak w.close
  have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have d := r (crown_public h w.key.1 w.key.2.1 w.key.2.2)
  rw [unpack] at d
  exact ⟨d,project_fourths ⟨g.size.le,g.len,g.active⟩ h.sound f l w.close s (by simpa using n)
    (pay_iff.mpr (by simpa using ch)) st.later⟩

theorem all_fourths (h : Host A b) (p : Physical A b D L) (e : execute A b D = some L)
    (old : FourthRows (A ++ [b]) D.cols) : ∀ t ∈ L,
    Fourth (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read ∧ FourthRows (A ++ [b]) t.new.cols := by
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) e)
  intro t m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  induction i with
  | zero =>
    obtain ⟨w,o,n,_⟩ := p.finished.trace.each _ m
    have d : L[0].before = D := by
      cases L with
      | nil => contradiction
      | cons a L => exact first e
    have z := w.read.selection
    rw [d] at z
    exact write_fourths h w o n (p.each _ m).1 z old (p.finished.limits _ m) (p.each _ m).2.1
  | succ i ih =>
    have a := Nat.lt_of_succ_lt k
    have b := List.getElem_mem a
    obtain ⟨w,o,n,_⟩ := p.finished.trace.each _ m
    have z := ord i k
    exact write_fourths h w o n (p.each _ m).1 (selection_previous w z.1 z.2 (p.each _ b).2.2.2.1)
      (ih a b).2 (p.finished.limits _ m) (p.each _ m).2.1

end R5ZStableManyBT
