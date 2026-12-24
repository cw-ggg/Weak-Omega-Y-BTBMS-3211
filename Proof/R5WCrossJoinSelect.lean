import R5WCrossJoinSource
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
local notation "ma" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm

/-- 闭池仍读 X.key，保留 X.r.code。仅由旧最优列的候选性启动重选。 -/
theorem reclose : ∃ a : Ranking H₀, R5WCrossSize.Priced R H₀ a ∧ a.code = X.r.code ∧
    let T := closed X a
    let F := X.F
    let nums := X.h
    letI := numOrder H₀
    letI := numBot (H := H₀) nums
    ∃ v, Best T F a.rank () v := by
  obtain ⟨a,cost,e⟩ := R5WCrossSize.reprice R X.names X.cost
  obtain ⟨lt⟩ := R5WBlocks.test_closed R X.d X.names (numeric_less H₀ R D X.d X.cmp)
  obtain ⟨ad⟩ := R5WBlocks.addresses H₀ R X.d X.names
  obtain ⟨order⟩ := R5WCrossSize.on_numbers R X.names cost (P := R5WBlocks.member H₀ R X.d)
    (by rintro x ⟨_,z,_,_,s⟩;exact ⟨z,s⟩)
  obtain ⟨⟨G⟩,r,le⟩ := ad.compile (C := closed X a) X.old lt a order
  have b := X.best
  have result := G.pick X.names X.h a r le X.F X.adm
  let nums := X.h
  letI := numOrder H₀
  letI := numBot (H := H₀) nums
  exact ⟨a,cost,e,result ⟨_,b.valid⟩⟩

/-- 旧首表实际候选的整个尾列可进入扩充原表，键和名字逐项保持。 -/
theorem survives (r : Ranking H₀) (sel : oldPick X t) :
    let Z := expanded X r
    let F := X.F
    let nums := X.h
    letI := numOrder H₀
    letI := numBot (H := H₀) nums
    Z.bad F (Z.name t) t := by
  have incl := fun {t} (l : R5WChanges.Live X.pre (execute M X.pre).choose t) => live_mem X r l
  have live := X.pre.picked_bad (execute M X.pre).choose_spec.1 sel
  let nums := X.h
  letI := numOrder H₀
  letI := numBot (H := H₀) nums
  obtain ⟨v,⟨ok,mem,lt⟩,head⟩ := live
  exact ⟨v,⟨ok,fun j => ⟨incl (mem j).1,(mem j).2⟩,lt⟩,head⟩

/-- 每个旧实选发送者有新列。正名可能在新执行被淘汰，只读原表的 hit。 -/
theorem reopen (r : Ranking H₀)
    (prio : OnSquares M (fun x y => (R5WCrossSize.rank R X.names r).rank x ≤
      (R5WCrossSize.rank R X.names r).rank y)) (sel : oldPick X t) :
    let S := aux X r
    let Z := expanded X r
    let F := X.F
    let nums := X.h
    letI := numOrder H₀
    letI := numBot (H := H₀) nums
    ∃ v, Best Z F S.p.rank (Z.name t) v ∧ ∀ x, S.hit Z (Z.name t) x ↔ ∃ i, v i = x := by
  intro S Z F
  have ph := R5WCrossStep.preliminary R X.names X.ad X.k (R5WCrossSize.rank R X.names r)
    X.h X.F X.adm prio (R5WKeys.localKey X.names X.read)
  have live := survives X r sel
  let nums := X.h
  letI := numOrder H₀
  letI := numBot (H := H₀) nums
  obtain ⟨v,cand,_⟩ := live
  have sheet := Sheet.fixed (S.data.pool (Z.name t))
  obtain ⟨u,read,rel,_,_,step,done⟩ := sheet.column S.names S.h S.p S.first S.D S.adm ⟨v,cand⟩
  have ok := compress S.names S.h S.p (bad_edges M S.names S.h sheet S.first (ph.bottom _) S.D S.adm)
    ph.priority read step
  exact ⟨u,done ok,fun x => exists_congr (fun i => rel i x)⟩
end
end R5WCrossJoin
