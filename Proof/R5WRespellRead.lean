import R5WTerminal

/- 每张母表只选一次读名函数，供所有开孩子各格、附高和身体共用。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRespell
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WTerminal
open R5WRebase (Spelling Increases limit scope SelfTable Common)
noncomputable section
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  {x y q : Old V} {e : R5WChart.Event P} {a : O H} {f h b : Num V}

def ReadAt (R : RawModel (Tests V)) (B : R5WChart.Scan P D) (F : Setup C H n K (O H))
    (g : U) (a : O H) (x y : Old V) (f h b : Num V) (r : O H → Num V) :=
  ∀ i j, i < lenAt R H x → j < lenAt R H y →
    let l := kid R H a x i
    let u := kid R H a y j
    (First F g).name l ≠ ⊥ → (First F g).name u ≠ ⊥ →
      Transfer R H x a l (scope R H x i) ∧ Transfer R H y a u (scope R H y j) ∧
      Spelling R H l (B.cut F.first l) f (R.S b) r ∧ Spelling R H u (B.cut F.first u) h (R.S b) r ∧
      Increases R H l u r

variable (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
  (tapes : Tapes R d) (keep : F.kept (view V g) a e) (issue : Issued H a q)

include m run keep issue in
theorem under (v : Mother H q x) : Under R H x a := by
  have l := (receive run keep issue v).2.2
  rw [m.slots] at l;exact l

include m first run src pool tapes keep issue

theorem readAt (vx : Mother H q x) (vy : Mother H q y) {r : O H → Num V}
    (s : Scale R H x a f b r) (t : Scale R H y a h b r)
    (l : R5WRebase.Cap R (R5WFreeze.address R H x) f b)
    (u : R5WRebase.Cap R (R5WFreeze.address R H y) h b) : ReadAt R B F g a x y f h b r := by
  intro i j hi hj _ _ vi vj
  have pos := ((F.request run _ _).mp keep).1
  have left := transfer m first run src pool (receive run keep issue vx) pos hi vi
  have right := transfer m first run src pool (receive run keep issue vy) pos hj vj
  have text := scripts m first run src pool tapes keep issue
  exact ⟨left,right,spelling left s (text x vx i hi vi _ _ l),spelling right t (text y vy j hj vj _ _ u),
    left.inc right s t⟩

theorem self_read (v : Mother H q x) (table : SelfTable R H x f) :
    ∃ r, ReadAt R B F g a x x f f (limit R H x) r := by
  obtain ⟨r,s⟩ := self_scale m first run (receive run keep issue v).1 (under m run keep issue v) table
  have c : R5WRebase.Cap R (R5WFreeze.address R H x) f (limit R H x) :=
    ⟨table _ le_rfl,fun k l => by rw [table _ l.le];exact l.asymm⟩
  exact ⟨r,readAt m first run src pool tapes keep issue v v s s c c⟩

theorem pair_read (vx : Mother H q x) (vy : Mother H q y) (table : Common R x y a f h b) :
    ∃ r, ReadAt R B F g a x y f h b r := by
  obtain ⟨r,s,t⟩ := common_scale table (under m run keep issue vx) (under m run keep issue vy)
  exact ⟨r,readAt m first run src pool tapes keep issue vx vy s t table.left table.right⟩
end
end R5WRespell
