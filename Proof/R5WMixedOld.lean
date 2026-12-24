import R5WMixedDecode

/-! The ticket domain and comparison graphs are sets of the head. The
external linear keys themselves need no old enumeration. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WMixed
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches OneY.PairPTO.ACA Classical
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WSeed R5WDescent R4Forest R5WRead Second Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section

def Sent {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W) (z y : N) :=
  ∃ j < len R (R5WBranches.word R z), col R z < j ∧
    Reply R (get R (R5WBranches.word R z) j) (number R (loc R z)) ∧ y = replace R z j

theorem sent_pr : Raw.PRPred (fun A t => Sent A (A.left t) (A.right t)) := by
  have z := Raw.PR.id.left.left
  have j := Raw.PR.id.right
  have a := loc_pr.comp z
  have i := add_pr a.left.right a.right
  have c := get_pr a.left.left j
  have b := (get_pr c Raw.PR.zero).right.eq Raw.PR.zero
  have d := (b.and (R5WHistory.parent_pr c Raw.PR.zero.succ i)).or
    (b.neg.and (R5WHistory.parent_pr c Raw.PR.zero i))
  have e := Raw.PR.id.left.right.eq (replace_pr.comp (z.pair j))
  refine (((a.right.lt j).and (d.and e)).exBound (width_pr.comp Raw.PR.id.left)).of_iff ?_
  intro M _ _ V B t
  simp only [Sent,Reply,R5WBranches.width,R5WBranches.word,col,R5WPool.number,bottom,layer,B.left_pair,B.right_pair]
  rfl

variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder K] {k : Old V → K} {p : Ranking H}

theorem domain (names : BareRun.Named H) (ad : Admissible H u) :
    ∃ b : Old V, ∀ x, Mem (part V) x b ↔ Ticket R H u x := by
  obtain ⟨g,t⟩ := ad
  obtain ⟨P,⟨f⟩,spec⟩ := rule R names sent_pr
  obtain ⟨r,read⟩ := f.square H (NatPlus.wObj H)
  have a (z y) : Graph.Entry (part V) r (numeral H z) (numeral H y) ↔ Sent R z y := by
    refine (read _ _ (NatPlus.mem H _) (NatPlus.mem H _)).trans ((spec z y).trans ?_)
    rw [R.left_pair,R.right_pair]
  let q := bounded 8 5 (bounded 9 5 (.and (Graph.entry 6 8 9) (Graph.entry 7 9 0)))
  have m : Matrix false q := .bd _ _ (by decide) (.bd _ _ (by decide)
    (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))
  have fr : ¬q.free false 2 := by
    have l := Pure.entry_slots 6 8 9 2
    have h := Pure.entry_slots 7 9 0 2
    simp only [q,bounded,bel,free];grind
  let σ := update (update (fun _ => NatPlus.wObj H) 6 g) 7 r
  obtain ⟨b,e⟩ := H.model.separate q m fr σ (fun _ _ => False)
  refine ⟨b,fun x => ?_⟩
  rw [e]
  simp (disch := decide) only [q,σ,bounded,bel,Real,Graph.entry_real,update_self,update_of_ne]
  constructor
  · rintro ⟨mx,i,mi,z,mz,eq,h⟩
    obtain ⟨n,rfl⟩ := NatPlus.numbers H _ mi
    obtain ⟨v,rfl⟩ := NatPlus.numbers H _ mz
    obtain ⟨y,rfl⟩ := NatPlus.numbers H _ mx
    obtain ⟨j,l,b,s,rfl⟩ := (a v y).mp h
    exact ⟨n,v,j,(t.2 n _).mp eq,b,l,s,rfl⟩
  rintro ⟨n,z,j,h,l,b,s,rfl⟩
  exact ⟨NatPlus.mem H _,_,NatPlus.mem H n,_,NatPlus.mem H z,(t.2 n _).mpr h,
    (a _ _).mpr ⟨j,b,l,s,rfl⟩⟩

theorem less (names : BareRun.Named H) (s : Source R D d) (w : ∀ i, member H R d (u i))
    (a : Orders R H D d k) : Nonempty (OnClosed V (Ticket R H u) (fun x y => k y < k x)) := by
  obtain ⟨_,⟨f⟩,e⟩ := rule R names (before_pr D (loc_pr.comp Raw.PR.id.right) (loc_pr.comp Raw.PR.id.left))
  refine ⟨_,f,?_⟩
  intro x y hx hy
  obtain ⟨i,rfl,l⟩ := ticket R s w hx
  obtain ⟨j,rfl,r⟩ := ticket R s w hy
  exact (e i j).trans (by rw [R.left_pair,R.right_pair];exact (a j i r l).symm)

theorem priority (names : BareRun.Named H) (w : Priced H R p) (u : Num V → Old V) :
    Nonempty (OnClosed V (Ticket R H u) (fun x y => p.rank x ≤ p.rank y)) := by
  have a := charge_pr.comp loc_pr
  have x := a.comp Raw.PR.id.left
  have y := a.comp Raw.PR.id.right
  have tr := (x.lt y).or ((x.eq y).and (Raw.PR.id.right.lt Raw.PR.id.left).neg)
  obtain ⟨_,⟨f⟩,e⟩ := rule R names tr
  refine ⟨_,f,?_⟩
  rintro _ _ ⟨_,z,i,_,_,_,_,rfl⟩ ⟨_,v,j,_,_,_,_,rfl⟩
  have c := cast_order R names
  refine (e (replace R z i) (replace R v j)).trans ?_
  simp only [R.left_pair,R.right_pair,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,numeral,
    (w _).1,(w _).2,c.lt_iff_lt,c.le_iff_le,c.injective.eq_iff,not_lt]

/-- Forget the constant zero name to use the existing old choice API. -/
def table (H : HeadData V) (u : Num V → Old V) (k : Old V → K) (p : Ranking H) :
    Table (Old V) Unit K (O H) :=
  ⟨(fibre R H u k p).member,fun _ => (),k,p.size⟩

theorem old_table (names : BareRun.Named H) (s : Source R D d) (w : ∀ i, member H R d (u i))
    (ad : Admissible H u) (a : Orders R H D d k) (b : Priced H R p) :
    Nonempty (ClosedGraph V (table R H u k p)) ∧ ∃ r : Old V, ∀ x y,
      Graph.Entry (part V) r x y ↔ Ticket R H u x ∧ Ticket R H u y ∧ p.rank x ≤ p.rank y := by
  obtain ⟨v,t⟩ := domain R names ad
  obtain ⟨l⟩ := less R names s w a
  obtain ⟨f⟩ := priority R names b u
  obtain ⟨r,e⟩ := l.square H t
  refine ⟨⟨v,r,fun x => (t x).trans (member_iff R (k := k) p x).symm,fun x y => ?_⟩,f.square H t⟩
  simp only [table,member_iff,e]

theorem old_mixed {L : Type} [LinearOrder L] {key : Old V → L}
    (names : BareRun.Named H) (s : Source R D d) (a : Compares H R D d key) (b : Orders R H D d k)
    (u : Num V → Old V) (p : Ranking H) :
    let f := childKey (pool R d H key p) (fibre R H u k p) (exit R H) (flag R H)
    ∃ r : Old V, ∀ x y, InPool R d x → InPool R d y → ∀ i j, i < count R x → j < count R y →
      (Graph.Entry (part V) r (child R H x i) (child R H y j) ↔ f (child R H x i) < f (child R H y j)) := by
  have l := loc_pr.comp Raw.PR.id.left
  have r := loc_pr.comp Raw.PR.id.right
  obtain ⟨_,⟨q⟩,e⟩ := rule R names ((lt_pr D).pre (l.pair r))
  obtain ⟨g,t⟩ := q.square H (NatPlus.wObj H)
  refine ⟨g,fun x y hx hy i j hi hj => ?_⟩
  refine (t _ _ (NatPlus.mem H (index R x i)) (NatPlus.mem H (index R y j))).trans
    ((e _ _).trans ?_)
  rw [R.left_pair,R.right_pair]
  exact decode R s a b u p x y hx hy i j hi hj

omit [LinearOrder K] in
/-- The charge is computed at the actual replaced address even when the
first parent and the one-empty reply differ. -/
theorem size_ticket (names : BareRun.Named H) (s : Source R D d) (w : ∀ i, member H R d (u i))
    (b : Priced H R p) (k : Old V → K) (x : Old V) (t : (fibre R H u k p).member x) :
    ∃ i, (fibre R H u k p).size x < p.size (u i) := by
  obtain ⟨i,z,j,h,l,r,_,rfl⟩ := (member_iff R p x).mp t
  have m := w i
  rw [h] at m
  have root := s.atRoot R ((inPool_iff H R d z).mpr m)
  refine ⟨i,?_⟩
  rw [h]
  change p.size (OldInduction.old H _) < p.size (OldInduction.old H _)
  rw [(b _).1,(b _).1,(root.move j r).2.1]
  have e : site R (R5WBranches.word R z) (R5WBranches.base R z) (col R z) = loc R z := by
    unfold site R5WBranches.word R5WBranches.base col layer bottom
    rw [R.pair_unpair,R.pair_unpair]
  exact cast_order R names ((charge_strict R (R5WBranches.base R z) l r).trans_eq (congrArg (charge R) e))
end
end R5WMixed
