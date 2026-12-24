import R5WModelReviewChoice
import R5WRegisterStamp

/-! The first and special columns come from the same five-row computation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WModelReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] [LinearOrder S] [LinearOrder L] [LinearOrder J]
  {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {Z : Table (Old V) Unit L J} {last : E}

/-- The shifts require physical comparisons only on survivors. -/
structure Change (X Y : Fibre H K S) (b : Label H) : Prop where
  weak : ∀ r, Y.member r → X.name r = b → Y.name r ≤ b
  strict : ∀ r s, Y.member r → Y.member s → X.name r = b → X.name s = b →
    X.key r < X.key s → Y.key r < Y.key s
  first : ∀ r s, Y.member r → Y.member s → Y.key r < Y.key s → Y.name r ≤ Y.name s

omit [LinearOrder S] in
theorem Change.shift {T : E → Fibre H K S} {b : Label H} {u e : E}
    (q : Change (T u) (T e) b) (w : TableData C T) : Shift (T u) (T e) b :=
  ⟨name_low w e,q.weak,q.strict,q.first⟩

/-- Only the actual mothers named by this issue are queried. -/
def Mother (H : HeadData V) (r x : Old V) := ∃ i, At H r i x

def Adjacent (u e : E) := u < e ∧ ∀ t, t < e → t ≤ u

/-- Requirements after a single run. No body or sender condition is imposed
on an issuance that was discarded before the last cut. -/
structure Fields (P : Setup C M.toHeadData n K S) (g : U) (last : E)
    (Z : Table (Old V) Unit L J) where
  traces : Traces M (P.actual (view V g)) P.p
  frozen : P.Frozen (view V g)
  cuts : Cursors M.toHeadData (P.actual (view V g))
  spent : ∀ x, P.picked (view V g) last x → (P.raw last).name x = ⊥
  size : let T := P.actual (view V g)
    ∀ e x y, (T e).member x → (T e).member y → (T e).name x = (T e).name y →
      P.p.rank x ≤ P.p.rank y → (T e).size x ≤ (T e).size y
  main : letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ b d, P.least (view V g) b → Readable C d → Output P.D P.p P.A T b d → Limits M d
  move : letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ u e, Adjacent u e → ∀ b, (T u).leastBad P.D b → Change (T u) (T e) b
  change : let T := P.actual (view V g)
    ∀ a, P.kept (view V g) a last → ∀ u e, Adjacent u e → Change (T u) (T e) ↑a
  send : letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let W := view V g
    let T := P.actual W
    ∀ a, P.kept W a last → ∀ u e, Adjacent u e → ∀ x, P.picked W u x →
      (T u).name x = ↑a → (∃ b, (T e).leastBad P.D b ∧ b ≤ (T e).name x) → (T e).name x < ↑a →
      ∃ z, P.picked W e z ∧ (T e).name z = (T e).name x ∧
        (T e).key x < (T e).key z ∧ (T e).size x < (T e).size z
  special : letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ a, P.kept (view V g) a last → ∀ d, Readable C d →
      Output P.D P.p P.A T (fun _ => ↑a) d → Limits M d
  body : letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ a r, P.kept (view V g) a last → Issued M.toHeadData a r →
      Nonempty (R5WRead.Body P.D (T P.first) (T last) Z P.slots a (Mother M.toHeadData r))

/- At a failed event all subsequent survivors disappear. Consequently no
physical hypothesis about its arbitrarily filled name is necessary. -/
omit [LinearOrder S] in
theorem start_shift (v : P.run g) {b : E → Label M.toHeadData} (l : P.least (view V g) b)
    (f : letI := numOrder M.toHeadData
      letI := numBot (H := M.toHeadData) P.h
      let T := P.actual (view V g)
      ∀ u e, Adjacent u e → ∀ a, (T u).leastBad P.D a → Change (T u) (T e) a)
    (u e : E) (lt : u < e) (prev : ∀ t, t < e → t ≤ u) :
    Shift (P.actual (view V g) u) (P.actual (view V g) e) (b u) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  let T := P.actual (view V g)
  apply Change.shift _ (P.table g)
  by_cases ok : ∃ a d, (T u).candidate P.D a d
  · exact f u e ⟨lt,prev⟩ _ (l u ok)
  have empty (x) (m : (T e).member x) : False := by
    obtain ⟨d,c,_⟩ := P.picked_bad v ((P.inter v e ⟨⟨u,lt⟩⟩ x).mp m u lt)
    exact ok ⟨_,d,c⟩
  exact ⟨fun x m => (empty x m).elim,fun x _ m => (empty x m).elim,fun x _ m => (empty x m).elim⟩

theorem stop (v : P.run g) (m : Stamped C) (top : ∀ e, e ≤ last)
    (f : Fields (M := M) P g last Z) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    ¬ ∃ d, (P.raw P.first).candidate P.D ↑(zero M.toHeadData) d := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let W := view V g
  let T := P.actual W
  let w := P.table g
  rintro ⟨y,ad,mem,fall⟩
  have start (t : E) (first : ∀ u, ¬u < t) : ∃ a d, (T t).candidate P.D a d := by
    obtain rfl : t = P.first := le_antisymm (le_of_not_gt (first _)) (P.bottom t)
    exact ⟨_,y,ad,fun i => ⟨(P.bottom_mem W _).mpr ⟨(mem i).1,.inl (mem i).2⟩,(mem i).2⟩,fall⟩
  obtain ⟨b,⟨bn⟩,sheet,bit,low⟩ := w.first P.h P.D P.adm
  obtain ⟨d,read,out,opt⟩ := normalize P.names P.h sheet f.traces P.D P.adm
  obtain ⟨c,chosen,R,kept⟩ := P.carrier (β := b) v low f.frozen
  have eq : c.chosen = Pick P.D P.p P.A T (P.kept W) :=
    chosen.trans ((P.taken (β := b) v low).trans (pick_eq P.h P.p _ _ P.D low).symm)
  have ini : Initial C c b P.D P.p d := by
    refine ⟨read,bit,fun e ok => ?_⟩
    have least := low e ok
    obtain ⟨_,z,cand,_⟩ := least.1
    obtain ⟨best,hit⟩ := opt e ⟨z,cand⟩
    exact ⟨least,best,fun i => by rw [eq]; exact .inl ⟨_,least,hit i⟩⟩
  have init := initial M P.names ((f.main b d low read out).closed P.names) P.h c f.cuts m bn
    P.p P.D P.adm ini start (start_shift v low f.move)
  obtain ⟨_,best,sel,_⟩ := init last
  have old := best.valid.1
  rw [P.adm] at old
  obtain ⟨a,r,ticket,rep,_,high,allKept,_⟩ := retained M P.names m R last top old sel
  rw [kept] at allKept
  have active := allKept last
  obtain ⟨body⟩ := f.body a r active ticket
  have mothers (i) : Mother H r (d last i) := ⟨i,(rep.2 _ _).mpr rfl⟩
  obtain ⟨u,cand,_⟩ := R5WRead.readback P.names P.h ticket rep mothers high P.D P.adm body
    best.valid.2.2
  obtain ⟨q,readQ,outQ,select⟩ := normalize P.names P.h (Sheet.fixed (w.pool ↑a)) f.traces P.D P.adm
  have closeQ := (f.special a active q readQ outQ).closed P.names
  have hit (e) (ok : Best (T e) P.D P.p.rank ↑a (q e)) (i) : c.chosen e (q e i) := by
    rw [eq]
    exact .inr ⟨a,allKept e,(select e ⟨_,ok.valid⟩).2 i⟩
  let s : Schedule E (Num V) (Old V) (Label H) K S (Lex (O H × O H)) :=
    ⟨T,P.D,P.p.rank,priority P.p P.h P.D (by rw [P.adm]; exact fun _ x => x),↑a,q,
     fun e ok => (select e ok).1⟩
  have good : s.Good last := by
    refine propagate M P.names P.p P.h m s rfl P.adm readQ closeQ ((w.pool ↑a).bit H P.h P.D P.adm)
      (fun t first => ?_) ?_ ?_ last
    · obtain rfl : t = P.first := le_antisymm (le_of_not_gt (first _)) (P.bottom t)
      exact ⟨u,cand⟩
    · intro t e l prev ok
      have inside (i) : (T e).member (q t i) := by
        apply c.full _ ⟨⟨t,l⟩⟩
        intro j je
        rcases (prev j je).eq_or_lt with rfl|lt
        · exact hit _ ok i
        exact c.earlier _ _ (ok.valid.2.1 i).1 _ lt
      have shift := (f.change a active t e ⟨l,prev⟩).shift w
      have moved := shift.moved P.h P.adm ok.valid inside
      apply moved.special (init e).1
      intro i lo hi
      have selI := hit _ ok i
      rw [chosen] at selI
      obtain ⟨z,pick,pay⟩ := f.send a active t e ⟨l,prev⟩ _ selI (ok.valid.2.1 i).2
        ⟨_,(init e).1,lo⟩ hi
      rw [← chosen,eq] at pick
      exact ⟨z,picked P.names P.h w f.traces f.size P.D P.adm _ _ _ pick,pay⟩
    intro e ne many ih
    exact f.cuts.limit P.h c e ne many q (fun u l => hit _ (ih u l))
  have finalPick := hit last good.1 ⊥
  rw [chosen] at finalPick
  exact WithBot.coe_ne_bot ((good.1.valid.2.1 ⊥).2.symm.trans (f.spent _ finalPick))
end R5WModelReview
