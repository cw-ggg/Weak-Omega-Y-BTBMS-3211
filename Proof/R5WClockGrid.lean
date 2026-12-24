import R5WClock

/-! An entire finite sequence of rows in one actual history. -/
set_option autoImplicit false
namespace R5WClock
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OmegaY.PTO.Gap.Thin.Canonical HeadClock
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k n r : ℕ}
  {N : Num V} {P : Finset U}

abbrev Pos (H : HeadData V) (k r : ℕ) := Lex (Fin r × Lex (Fin k → Axis H))

def word (p : Pos H k r) := RowRec.pack H k (fun i => (ofLex p).2 i)

theorem packed_lt {x y : Lex (Fin k → Axis H)} (l : x < y) :
    GridFormula.Earlier V k (RowRec.pack H k (fun i => x i))
      (RowRec.pack H k (fun i => y i)) := by
  induction k with
  | zero => exact Fin.elim0 l.choose
  | succ k ih =>
    obtain ⟨i,e,h⟩ := l
    rw [RowRec.pack,RowRec.pack]
    apply RowRec.prior
    cases i using Fin.cases with
    | zero => exact .inl h
    | succ i =>
      exact .inr ⟨e _ (Fin.succ_pos _),ih (x := toLex fun j => x j.succ)
        (y := toLex fun j => y j.succ) ⟨i,fun j a => e _ (Fin.succ_lt_succ_iff.mpr a),h⟩⟩

structure Schedule (D : PacketTower.Data H k N) (P : Finset U) (r : ℕ) where
  row : Fin r → Num V
  index : Pos H k r → U
  stop : U
  last : Mem V stop D.d
  within : ∀ p, Mem V (index p) stop
  entry : ∀ p, ∃ x, Graph.Pair V x (row (ofLex p).1).val (word p) ∧ Graph.Entry V D.f x (index p)
  strict : ∀ {p q}, p < q → Mem V (index p) (index q)
  params : ∀ p, ∀ x ∈ P, Mem V x (D.L (D.start (index p)))

/-- An internal tail of arbitrary externally fixed length. -/
theorem fresh (M : Universe Truth.checks k true V) (P : Finset U) (r : ℕ) :
    ∃ (N : Num V) (D : PacketTower.Data M.toHeadData k N), Nonempty (Schedule D P r) := by
  let H := M.toHeadData
  obtain ⟨s,absorb⟩ := PacketTower.packet_set H P
  obtain ⟨J,E,b,⟨pw,x,y,m,l,hx,hy,p,q,t⟩,h⟩ := PacketTower.covered M s
  have hm := PacketTower.finite_op H p (PacketTower.numeral H hx) ((H.numbers _).mp J.property)
  have hl := PacketTower.finite_op H q hm (PacketTower.numeral H hy)
  let v : ℕ → Num V := Nat.rec ⟨l,(H.numbers _).mpr hl⟩ (fun _ => bump H)
  have inc : StrictMono (fun j => HeadClock.cast H (v j)) :=
    strictMono_nat_of_lt_succ fun j => bump_gt H (v j)
  let N := v (r+1)
  let row := fun i : Fin r => v (i.val+1)
  have small (i : Fin r) : Mem V (row i).val N.val := inc (Nat.succ_lt_succ i.isLt)
  obtain ⟨D,d⟩ := PacketTower.all M N
  obtain ⟨o,mo,c,after⟩ := PacketTower.before_tail D pw t (show Mem V l N.val from
    inc (Nat.succ_pos r))
  have cover := D.include_last E mo (fun z mz => d o mo _ (c z mz))
  have first := absorb _ (D.trans _ (.inl (D.stage _ mo).2)) (cover _ h)
  obtain ⟨w,hw⟩ := PacketTower.word_exists H k
  obtain ⟨z,j,mj,pz,ej⟩ := D.rank N.val (.inr rfl) hw
  have point (u : Pos H k r) := D.rank (row (ofLex u).1).val (.inl (small _))
    (show GridFormula.Word V (List.replicate k H.height) (word u) from RowRec.pack_word _)
  choose name idx inside pair atIdx using point
  have cmp := D.grid.2.2.2.2.2.2
  refine ⟨N,D,⟨row,idx,j,mj,fun u => (cmp _ _ _ _ ⟨atIdx u,ej⟩).2.mp
    ⟨_,_,_,_,pair u,pz,.inl (small _)⟩,fun u => ⟨_,pair u,atIdx u⟩,?_,?_⟩⟩
  · intro u v l
    refine (cmp _ _ _ _ ⟨atIdx u,atIdx v⟩).2.mp ⟨_,_,_,_,pair u,pair v,?_⟩
    rcases Prod.Lex.lt_iff.mp l with h|⟨e,h⟩
    · exact .inl (inc (Nat.succ_lt_succ h))
    exact .inr ⟨congrArg (fun i => (row i).val) e,packed_lt h⟩
  · intro u x hx
    have later := after _ (show Mem V l (row (ofLex u).1).val from inc (Nat.succ_pos _))
      _ _ _ (RowRec.pack_word _) (pair u) (atIdx u)
    exact D.nested _ _ (D.inc _ _ later (inside u)) (.inl (D.stage _ (inside u)).2) x (first x hx)

namespace Schedule
variable {D : PacketTower.Data H k N} (S : Schedule D P r)

def start (p : Pos H k r) := D.start (S.index p)

theorem inside (p : Pos H k r) : Mem V (S.index p) D.d :=
  D.grid.2.2.1.1 _ S.last _ (S.within p)

theorem start_lt {p q : Pos H k r} (l : p < q) : Mem V (S.start p) (S.start q) :=
  D.inc _ _ (S.strict l) (S.inside q)

theorem start_iff {p q : Pos H k r} : Mem V (S.start p) (S.start q) ↔ p < q := by
  refine ⟨fun h => ?_,S.start_lt⟩
  rcases lt_trichotomy p q with l|rfl|l
  · exact l
  · exact (irreflexive H _ h).elim
  exact (irreflexive H _ ((PairLex.member_ord D.run.1 (D.stage _ (S.inside p)).2).1
    _ (S.start_lt l) _ h)).elim

/-- A uniform upper bound survives any fixed finite number of successor definitions. -/
def Room (p : Pos H k r) (u : U) := Mem V u (D.start S.stop) ∧
  ∀ q, p < q → Mem V u (S.start q)

theorem initial (p : Pos H k r) : S.Room p (S.start p) :=
  ⟨D.inc _ _ (S.within p) S.last,fun _ => S.start_lt⟩

theorem more {p : Pos H k r} {u : U} (a : S.Room p u) :
    ∃ v, S.Room p v ∧ Levels.Before V u v ∧ Levels.History.Step V (D.L u) (D.L v) := by
  obtain ⟨v,h,b⟩ := D.successor S.last a.1
  have ord := PairLex.member_ord D.run.1 (D.stage _ S.last).2
  refine ⟨v,⟨h,?_⟩,b,D.step (.inl (D.run.1.1 _ (D.stage _ S.last).2 _ h)) b⟩
  intro q l
  obtain ⟨w,m,t⟩ := D.lim _ (S.inside q) _ (a.2 q l)
  have small := (S.initial q).1
  have low := PairLex.member_ord ord small
  by_cases e : Mem V v w
  · exact low.1 _ t _ e
  have no : ¬ Mem V w v := by
    intro bad
    rcases b.2 _ bad with k|rfl
    · exact irreflexive H _ (ord.2 _ (ord.1 _ h _ b.1) _ k _ m)
    exact irreflexive H _ m
  rw [HeadClock.compareIn H ord h (ord.1 _ small _ t) e no]
  exact t

theorem budget (p : Pos H k r) :
    Mem V H.carrier (D.L (S.start p)) ∧ (∀ x ∈ P, Mem V x (D.L (S.start p))) ∧
    ∃ v, Levels.Before V (S.start p) v ∧ Levels.History.Step V (D.L (S.start p)) (D.L v) ∧
      Mem V v D.c ∧ ∀ q, p < q → Mem V v (S.start q) ∧
        ∀ x, Mem V x (D.L v) → Mem V x (D.L (S.start q)) := by
  obtain ⟨v,r,b,s⟩ := S.more (S.initial p)
  exact ⟨D.contains (S.inside p),S.params p,v,b,s,D.run.1.1 _ (D.stage _ S.last).2 _ r.1,
    fun q l => ⟨r.2 q l,D.nested _ _ (r.2 q l) (.inl (D.stage _ (S.inside q)).2)⟩⟩

end Schedule

/-- Original issue table, empty words, R₁, coloured words, R₂. -/
abbrev Clock (H : HeadData V) (n : ℕ) := Lex (Fin 5 × Event H n)

def place (p : Clock H n) : Pos H (n+2) 5 := toLex ((ofLex p).1,digits (ofLex p).2)

theorem place_strict : StrictMono (place (H := H) (n := n)) := by
  intro p q l
  exact Prod.Lex.lt_iff.mpr ((Prod.Lex.lt_iff.mp l).imp id fun t => ⟨t.1,digits_strict t.2⟩)

theorem clock (M : Model true (n+1) V) (P : Finset U) :
    ∃ (N : Num V) (D : PacketTower.Data M.toHeadData (n+2) N), Nonempty (Schedule D P 5) :=
  fresh M P 5

end
end R5WClock
