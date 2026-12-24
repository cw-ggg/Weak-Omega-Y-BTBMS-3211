import R5WFreezeCuts
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze.Safe
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark mark_inj)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
open R5WChart (Scan Event Groups Rows)
open Classical

def ReadOn (H : HeadData V) (s : Old V) (f : Old V → Num V) :=
  ∃ c, Calc H {old} c ∧ ∀ r, Mem (part V) r s → c r = f r

theorem localize {f : Old V → Num V} {s : Old V} {test : Old V × Num V → Prop}
    (r : Def H (up {old} nat) test)
    (h : ∀ x, Mem (part V) x s → ∀ i, test (x,i) ↔ smallLt H i (f x)) : ReadOn H s f := by
  let c := fun x => if Mem (part V) x s then f x else R5WRegister.num H 0
  refine ⟨c,locate ?_,fun _ m => if_pos m⟩
  have mem : Def H {old} (fun x => Mem (part V) x s) :=
    Def.mem (.inl rfl) (Term.const H (.old s.property))
  refine ((mem.fst nat).and r).congr ?_
  rintro ⟨x,i⟩
  change Mem (part V) x s ∧ test (x,i) ↔ smallLt H i (c x)
  by_cases a : Mem (part V) x s
  · unfold c;rw [and_iff_right a,h x a,if_pos a]
  unfold c;rw [if_neg a]
  exact iff_of_false (fun t => a t.1) (fun t => (PacketTower.zero H).choose_spec.2 i.val t)

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder H (G i)} {B : Rows H}
  (W : Groups B L) (D : Five H (n+2)) (p : ∀ i, Prices (L i))

/-- A comparison extension is only tested on actual paid occurrences. -/
def Thresholds (W : Groups B L) := ∀ y : B.Occ, ∀ b : Bool,
  ∃ t, Def H (up {old} nat) t ∧ ∀ z : B.Occ, t z.val ↔
    W.word z < W.word y ∨ W.word z = W.word y ∧ b = true

theorem scan_on (r : Calc H {old} B.clear) (words : Thresholds W) {s : Old V}
    {t : Old V × Num V → Prop} (active : Def H (up {old} nat) t)
    (eq : ∀ x, Mem (part V) x s → ∀ i, t (x,i) ↔ B.active x i)
    (e : Event (W.source p)) : ReadOn H s ((W.scan D p).cut e) := by
  letI := numOrder H
  by_cases l : e ≤ R5WChart.middle _
  · exact ⟨_,early W D p r l,fun _ _ => rfl⟩
  rcases R5WChart.cases_event _ e with rfl|⟨j,l',b,rfl⟩|rfl|⟨y,b,rfl⟩|rfl
  · exact (l (R5WChart.bottom _ _)).elim
  · exact (l (R5WChart.by_row _ (by simp [R5WChart.row,R5WChart.empty,R5WChart.middle,
      R5WChart.single,R5WChart.site])).le).elim
  · exact (l le_rfl).elim
  · obtain ⟨q,h,spec⟩ := words y b
    refine localize ((below r).or (active.and h)) ?_
    intro x hx i
    change i < B.clear x ∨ t (x,i) ∧ q (x,i) ↔ i < (W.scan D p).cut _ x
    rw [eq x hx i]
    constructor
    · rintro (m|⟨m,v⟩)
      · have le := (W.scan D p).mono x (not_le.mp l).le
        rw [W.middle_cut] at le
        exact m.trans_le le
      exact (W.positive D p ⟨(x,i),m⟩ y b).mpr ((spec ⟨(x,i),m⟩).mp v)
    intro lt
    apply or_iff_not_imp_left.mpr
    intro ne
    have a : B.active x i := ⟨le_of_not_gt ne,((W.scan D p).slot _ _ _).mp lt |>.1⟩
    exact ⟨a,(spec ⟨(x,i),a⟩).mpr ((W.positive D p ⟨(x,i),a⟩ y b).mp lt)⟩
  rw [show (W.scan D p).cut (R5WChart.last _) = B.len from funext fun x => (W.scan D p).finish x]
  refine localize ((below r).or active) ?_
  intro x hx i
  change i < B.clear x ∨ t (x,i) ↔ i < B.len x
  rw [eq x hx i]
  exact ⟨fun a => a.elim (fun l => l.trans_le (B.le _)) And.right,
    fun a => or_iff_not_imp_left.mpr (fun t => ⟨le_of_not_gt t,a⟩)⟩

variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {K : Type} [LinearOrder K] {k : Keys V K} {u : Num V → Old V}
  {P : R5WChart.Source M.toHeadData n X} {D' : Five M.toHeadData (n+2)}
  {B' : R5WChart.Scan P D'} {C : Events V (R5WChart.Event P)}
  {S : Setup C M.toHeadData n K (O M.toHeadData)}
  {names : BareRun.Named M.toHeadData} {adm : Admissible M.toHeadData u}

theorem physical_on (m : Matches R names adm B' k S)
    (pr : OnSquares M (fun x y => S.p.rank x ≤ S.p.rank y)) (q : LocalKey M.toHeadData k)
    (cs : ∀ s e, ReadOn M.toHeadData s (B'.cut e)) : R5WLimits.Physical M S := by
  refine ⟨pr,?_,?_⟩
  · intro a b
    obtain ⟨c,w,l⟩ := cs b S.first
    have d := (stock R names adm).and (name R names w a)
    have r := (d.comp Prod.snd (Δ := up {old (V := V)} old)
      (by rintro _ rfl;exact Term.snd _ _ _)).and (key q w)
    obtain ⟨n,D,j,f,x,y,z,g⟩ := square (M := M) (P := fun x y =>
      ((origin R names adm).stock y ∧ label R M.toHeadData y (c y) = a) ∧
      k.value y (c y) < k.value x (c x)) r b
    refine ⟨n,D,j,f,x,y,z,fun v t i h => (g v t i h).trans ?_⟩
    dsimp only
    rw [l v i,l t h,m.table]; rfl
  intro e _ a b
  obtain ⟨c,w,l⟩ := cs b e
  have r := ((name R names w a).comp Prod.snd (Δ := up {old (V := V)} old)
    (by rintro _ rfl;exact Term.snd _ _ _)).and (key q w)
  obtain ⟨n,D,j,f,x,y,z,g⟩ := square (M := M) (P := fun x y =>
    label R M.toHeadData y (c y) = a ∧ k.value y (c y) < k.value x (c x)) r b
  refine ⟨n,D,j,f,x,y,z,fun v t i h => (g v t i h).trans ?_⟩
  dsimp only
  rw [l v i,l t h,m.table]; rfl

variable (names' : BareRun.Named H)

theorem active : Def H (up {old} nat) (fun z => (rows R names').active z.1 z.2) := by
  have i := (below (clear_read R names')).neg
  have l := below (column_read R names' (len_pr (get_pr loc_pr.left.left loc_pr.right)))
  letI := numOrder H
  exact (i.and l).congr fun _ => and_congr not_lt Iff.rfl
end
end R5WFreeze.Safe
