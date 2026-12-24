import R5WRenderLive
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChanges R5WInternal R5WPool R5WBranches R5WFreeze
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) {Γ : Set (Y → U)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r : Old V} {z w i j : Num V} {a b : O H}

open R5WHistory (Listed Attached Reaches Prior Simple Correct)
variable {m : Nat} {A : R5WCode.Decoder m} {d : Num V → Num V} {f : Old V} {p s : Num V}

def Shifts := ∀ i t a, i ≤ t → Raised R i t a (liftTo R i t a)

theorem shifts (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (ok : ∀ j, (shift m).check R (d j)) : Shifts R := by
  intro i t a l
  obtain ⟨n,w⟩ := R5WMixedRows.unbounded R names ad fall (R.pair i (R.pair t a))
  have q := ok n _ w
  simp only [R.left_pair,R.right_pair] at q
  exact q l

variable {R} (matchF : Matches R names ad B keys F) (ph : R5WFreeze.Physical R B) (run : F.run g)
  (src : R5WBranches.Source R A d) (pool : ∀ j, R5WBlocks.member H R d (u j)) (seenAll : Inspected R d)
  {e : R5WChart.Event P}
include matchF ph in
theorem cut_lower (live : Live F g x) (load : Load R H x z f) (e : R5WChart.Event P) :
    R5WFreeze.start R z ≤ B.cut e x := by
  have mem := ((F.bottom_mem _ x).mp live).1
  rw [matchF.table] at mem
  obtain ⟨_,_,_,child⟩ := mem
  obtain ⟨_,_,_,st,ld,_⟩ := Child.read R child
  obtain ⟨rfl,rfl⟩ := Load.unique R ld load
  rw [← ph.first _ _ _ ld _ st.2.2.2.2]
  apply le_of_not_gt
  intro l
  have w := (R5WKeys.num_order names _ _ R.less).mpr l
  letI := numOrder H
  exact (B.mono x (R5WChart.bottom _ e)).not_gt w

include matchF ph run src pool in
theorem cap (live : Live F g x) (load : Load R H x z f) (seen : Listed R (d j) (base R z) s)
    (attach : Attached R s (base R z) (word R z) s) :
    ∀ i < len R (head R z), R5WKeys.stored R z i ≤ phys R z := by
  have l := (layer_of matchF ph run src pool live load).1
  have q : phys R z < len R s := by rw [attach.1];exact R5WBlocks.shift_strict R _ l
  have r := (((src.inspect j).layer seen).2 _ q (base_le R _ _)).1
  rw [show get R s (phys R z) = head R z from attach.2.2 _ l] at r
  intro i h
  obtain ⟨_,b,p,_⟩ := r.2.2 i h
  rw [R5WKeys.stored,p.2];exact (R5WBlocks.next R).mpr b

theorem reindex {t : Num V} {p : K} {r : Render R H K x i} (eq : i = t) (a : r.image j p) :
    (eq ▸ r : Render R H K x t).image j p := by subst t;exact a

variable {I : Type} [LinearOrder I] {ord : R5WKeys.TextOrder R H I} (scale : Scale R ord K)
  (k : Keys V (WithBot K)) (value : ∀ x i, k.value x i = ↑(scale.value (x,.cut i)))
  {S : Setup C H n (WithBot K) (O H)} (mat : Matches R names ad B k S) (v : S.run g)
  (law : Laws R A) (sound : R5WKeys.Sound R A) (raised : Shifts R)
include mat ph v src pool seenAll law sound raised value

theorem linked (prices : Cursors R B (S.actual (view V g)) d) :
    Linked R B k (S.actual (view V g)) d := by
  intro e x mx z f load j s seen attach r l due next
  have live := earlier S v mx
  have strict : StrictMonoOn (lookup R H x) (used R H x) := (book mat ph v live load).strict
  have eq : originAt R H x = phys R z := by rw [originAt,address_eq R load]
  let c := code law sound strict scale names
  refine ⟨⟨(eq ▸ c : Render R H (WithBot K) x (phys R z)),?_,prices e x mx z f load j s seen attach r l due next,?_⟩⟩
  · obtain ⟨u,q⟩ := residual mat ph v src pool seenAll live load seen attach (cut_lower mat ph live load e)
    rw [value]
    exact reindex eq (image law sound load (x := x) (fun _ _ _ => Iff.rfl) u q (self_raised R _ _)
      (cap mat ph v src pool live load seen attach) strict scale names)
  rintro i y lt ⟨w,h,ld,sw,rfl,cp⟩ my a _
  have ly := earlier S v my
  have t : Listed R (d j) (base R w) s := by rw [sw.2];exact seen
  have b : Attached R s (base R w) (word R w) s := by rw [sw.2,sw.1];exact attach
  obtain ⟨u,q⟩ := residual mat ph v src pool seenAll ly ld t b (cut_lower mat ph ly ld e)
  have ey : originAt R H y = phys R w := by rw [originAt,address_eq R ld]
  have m : Raised R (originAt R H y) (originAt R H x) a (liftTo R (phys R w) (phys R z) a) := by
    rw [eq,ey];exact raised _ _ _ lt.le
  rw [value]
  exact reindex eq (image law sound ld (by rw [ey];exact cp) u q m
    (cap mat ph v src pool ly ld t b) strict scale names)
end
end R5WRender
