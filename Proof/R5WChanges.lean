import R5WChangesLink

/-! The three adjacent-event conclusions for a single registered run. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WHistory (Answer Parent Listed Attached reply)
noncomputable section
variable {U X A C K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder C] [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {E : Events V (R5WChart.Event P)} {F : Setup E H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y f : Old V} {z w i j l k : Num V} {a b : O H} {e : R5WChart.Event P}

variable {panel : Panel R B (F.actual (view V g)) A C}
  {m : Nat} {D₀ : R5WCode.Decoder m} {d : Num V → Num V}
  {p : Ranking H} {Q : R5WHistory.Extra m}

/-- The comparison and cursor readings required on an actual gate.
Only cuts where a new head has been consumed are queried. -/
def Linked (R : RawModel (Tests V)) (B : R5WChart.Scan P D) (keys : Keys V K)
    (T : R5WChart.Event P → Fibre H K (O H)) (d : Num V → Num V) :=
  ∀ e x, (T e).member x → ∀ z f, Load R H x z f → ∀ j s,
    Listed R (d j) (R5WBranches.base R z) s → Attached R s (R5WBranches.base R z) (word R z) s →
    ∀ k, k < len R (head R z) → B.due x k = e → B.cut e x = R.S k → Nonempty (Link R B keys T e x z s k)

variable (v : F.run g) (price : ∀ t, Prices panel t)
include v price

theorem change_all (u e : R5WChart.Event P) (adj : Adjacent u e) (b : Label H) :
    Change (F.actual (view V g) u) (F.actual (view V g) e) b :=
  panel.motion adj (fun _ live => present v ((F.inter v e ⟨⟨u,adj.1⟩⟩ _).mp live u adj.1)) (price e) b

theorem move :
    letI := numOrder H
    letI := numBot (H := H) F.h
    let T := F.actual (view V g)
    ∀ u e, Adjacent u e → ∀ b, (T u).leastBad F.D b → Change (T u) (T e) b :=
  fun u e adj b _ => change_all v price u e adj b

theorem change :
    let T := F.actual (view V g)
    ∀ a, F.kept (view V g) a (R5WChart.last P) → ∀ u e, Adjacent u e → Change (T u) (T e) ↑a :=
  fun a _ u e adj => change_all v price u e adj ↑a

omit price
variable (matchF : Matches R names ad B keys F) (physical : R5WFreeze.Physical R B)
  (cost : F.p = rank R names p) (rows : PhysicalRow panel)
  (src : R5WBranches.Source R D₀ d) (pool : ∀ j, R5WBlocks.member H R d (u j))
  (test : ∀ j, (extra D₀ ((edge m).and Q)).check R (d j))
  (link : Linked R B keys (F.actual (view V g)) d)
include matchF physical cost rows src pool test link

theorem send_at {t : R5WChart.Event P} (keep : F.kept (view V g) a (R5WChart.last P))
    (adj : Adjacent t e) (pick : F.picked (view V g) t x) (was : (F.raw t).name x = ↑a)
    (low : ∃ b, Least F g e b ∧ b ≤ (F.raw e).name x) (fall : (F.raw e).name x < ↑a) :
    ∃ y, F.picked (view V g) e y ∧ (F.raw e).name y = (F.raw e).name x ∧
      (F.raw e).key x < (F.raw e).key y ∧ (F.raw e).size x < (F.raw e).size y := by
  have live := survives v adj pick
  have early := earlier F v live
  have ne : B.cut t x ≠ B.cut e x := by
    intro eq
    rw [name_at matchF,eq,← name_at matchF] at was
    exact fall.ne was
  obtain ⟨_,due,_,next⟩ := panel.changed adj x ne
  rw [name_at matchF,label_iff] at was
  obtain ⟨z,f,load,r,par,slot⟩ := was
  obtain ⟨zh,j,s,list,attach⟩ := layer_of matchF physical v src pool early load
  obtain ⟨q⟩ := link e x live z f load j s list attach _ par.1 due next
  have ix : phys R z < len R s := by rw [attach.1];exact R5WBlocks.shift_strict R _ zh
  have row : get R s (phys R z) = head R z := attach.2.2 _ zh
  obtain ⟨y,h⟩ : ∃ y, Answer R (head R z) (B.cut e x) y := by
    by_cases l : B.cut e x < len R (head R z)
    · exact ⟨_,.inl ⟨l,rfl⟩⟩
    exact ⟨_,.inr ⟨l,rfl⟩⟩
  obtain ⟨used,now,_⟩ := readable matchF rows live load (x := x) (fun _ _ _ => Iff.rfl) h
  rw [← row] at par h
  rw [next] at h
  have checks := (test j).2
  let step : Drop R F g e x a := ⟨_,s,_,_,_,r,y,list,ix,base_le R _ _,par,h,
    book matchF physical v early load,.inr ⟨_,_,rfl,⟨_,_,load,slot⟩⟩,used,
    here R ⟨_,_,load,slot⟩,now,fun _ _ lt rec m => Link.align matchF q attach zh checks.2.2.1
      list ix par.1 rows lt rec m⟩
  obtain ⟨b,l,le⟩ := low
  obtain ⟨i,w,path,rel,sel,exit,eq⟩ := step.find v (src.inspect j) checks.1
    (retained v keep (R5WChart.top P e)) fall b l le
  refine ⟨w,sel,eq,?_,lower_size matchF cost load zh rel path.1⟩
  exact Link.compare matchF q step.book.strict checks.2.2.1 checks.2.1 list ix par (load.1 _ _ slot).1 next h path rel (present v sel) exit

theorem send :
    letI := numOrder H
    letI := numBot (H := H) F.h
    let W := view V g
    let T := F.actual W
    ∀ a, F.kept W a (R5WChart.last P) → ∀ u e, Adjacent u e → ∀ x, F.picked W u x →
      (T u).name x = ↑a → (∃ b, (T e).leastBad F.D b ∧ b ≤ (T e).name x) → (T e).name x < ↑a →
      ∃ z, F.picked W e z ∧ (T e).name z = (T e).name x ∧
        (T e).key x < (T e).key z ∧ (T e).size x < (T e).size z :=
  fun _ keep _ _ adj _ hit old low fall =>
    send_at v matchF physical cost rows src pool test link keep adj hit old low fall
end
end R5WChanges
