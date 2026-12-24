import R5WCrossJoinExtract
import R5WCrossClosedCell
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WCrossJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra)
open R5WCrossStep (Below Valid)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x y t f h : Old V} {z w i j p q : Num V}
local notation "H₀" => M.toHeadData
open R5WGoodPart (Used Blocks)
open R5WLetterRows (Data Located)

section
variable {I A L K S P : Type} [LinearOrder I] [OrderBot I] [LinearOrder K]
  [LinearOrder S] [LinearOrder P] {F : Tails I A} {T : Table A L K S} {r : A → P}
  {a : L} {d v e : I → A}

def Diverges (r : A → P) (e v : I → A) (i : I) := ∃ k, k ≤ i ∧
    (∀ j, j < k → e j = v j) ∧ r (v k) < r (e k)

/-- 反例中每个候选格都使新最优列在跨过其键以前受重量约束。 -/
theorem bound (best : Best T F r a v) (cost : ∀ x y, r x ≤ r y → T.size x ≤ T.size y)
    (cand : T.candidate F a d) (j k : I) (lt : T.key (d j) < T.key (v k)) :
    T.size (v k) ≤ T.size (d j) := by
  refine cost _ _ (best.min k _ ?_ fun _ l => lt.trans (best.valid.2.2 l))
  exact ⟨d ∘ F.shift j,⟨F.closed cand.1 j,fun _ => cand.2.1 _,cand.2.2.comp_strictMono (F.mono j)⟩,
    congrArg d (F.first j)⟩

omit [LinearOrder S] in
theorem diverges (best : Best T F r a v) (prio : Priority F r) (cand : T.candidate F a e)
    {i : I} (ne : e i ≠ v i) : Diverges r e v i := by
  obtain ⟨k,l,h,pre⟩ := prio.first e v cand.1 best.valid.1 i ne
  exact ⟨k,l,pre,(best.improves cand k (fun j t => (pre j t).symm)).lt_of_ne
    (fun eq => h (prio.inj eq.symm))⟩
end

/-- 同名旧最优列的所有项都曾实选，故整列都能作为新候选。 -/
theorem original (r : Ranking H₀) (pick : oldPick X t) :
    let P := X.pre
    let W := P.raw P.first
    let Z := expanded X r
    let F := X.F
    let nums := X.h
    letI := numOrder H₀
    letI := numBot (H := H₀) nums
    ∃ e i, e i = t ∧ Best W F P.p.rank (W.name t) e ∧ Z.candidate F (W.name t) e := by
  intro P W Z F
  have run := (execute M X.pre).choose_spec.1
  have incl := fun {x} (sel : oldPick X x) => live_mem X r (R5WChanges.present run sel)
  have ph := preliminary R X.names X.ad X.k X.p X.h X.F X.adm X.priority (R5WKeys.localKey X.names X.read)
  have hit : P.hit W (W.name t) t ∧ ∀ x, P.hit W (W.name t) x → oldPick X x := by
    rcases (P.first_picked run t).mp pick with h|⟨a,k,h⟩
    · rw [(P.hit_bad_name h).1]
      exact ⟨h,fun x b => (P.first_picked run x).mpr (.inl b)⟩
    rw [(P.hit_bad_name h).1]
    exact ⟨h,fun x b => (P.first_picked run x).mpr (.inr ⟨a,k,b⟩)⟩
  let nums := X.h
  letI := numOrder H₀
  letI := numBot (H := H₀) nums
  obtain ⟨v,cand,_⟩ := hit_bad P.h P.p W _ t P.D hit.1
  have sheet := Sheet.fixed (P.data.pool (W.name t))
  obtain ⟨u,read,rel,_,_,step,done⟩ := sheet.column P.names P.h P.p P.first P.D P.adm ⟨v,cand⟩
  have ok := compress P.names P.h P.p (bad_edges M P.names P.h sheet P.first (ph.bottom _) P.D P.adm)
    ph.priority read step
  have b := done ok
  obtain ⟨i,h⟩ := hit.1
  exact ⟨u,i,(rel i t).mp h,b,b.valid.1,fun j =>
    ⟨incl (hit.2 _ ⟨j,(rel j _).mpr rfl⟩),(b.valid.2.1 j).2⟩,b.valid.2.2⟩
end
end R5WCrossJoin
