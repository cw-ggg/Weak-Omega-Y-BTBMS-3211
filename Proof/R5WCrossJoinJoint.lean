import R5WCrossJoinKey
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
open R5KProgram
open R5WHistory (Verified Book)
open R5WSlotsReview (ExtraCheck Fall)

abbrev query (D : Decoder n) (Q : Extra n) :=
  R5WCrossOpen.query D ((R5WCrossClosed.extra D).and (ExtraCheck Q))

abbrev verify (D : Decoder n) (Q : Extra n) := Verified D (R5WJoin.checks D (query D Q))

theorem joint {T : BitTest (good n)} (c : Certified D T) (l : D.Linear) (Q : Extra n) :
    ∃ E : Decoder n, Certified E T ∧ E.Linear ∧ verify E Q ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WCrossOpen.program c l ((R5WCrossClosed.extra D).and (ExtraCheck Q))
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y A i ne e
  obtain ⟨z,h⟩ := w A i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₃,h₄,h₅,h₆,
    (R5WCrossClosed.extra_congr A D b _).mpr h₇,h₈⟩

theorem verified (v : verify D Q) : Verified D (R5WJoin.checks D (ExtraCheck Q)) := by
  intro M _ _ Y A i ne e
  obtain ⟨z,h⟩ := v A i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,_,_,_,_,_,h₈⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₈⟩

/-- 同一程序、同一历史时刻，只加强验史。请求、预执行、实槽和旧码都照旧。 -/
theorem strengthen {P : Extra n} (v : verify D P) :
    Book R H₀ D (R5WJoin.checks D (query D P)) X.d X.t := by
  obtain ⟨t,b⟩ := R5WHistory.histories R X.names X.cert v X.old X.src.marked
  rwa [same_history X.history b]

variable (Y : Request M R D (query D Q) A₀)

theorem strict (fall : Fall Y) : R5WCrossClosed.Strict R D Y.d ∧
    ∀ y t w, Payer Y y t w → (Y.pre.raw Y.pre.first).key y < (Y.pre.raw Y.pre.first).key t := by
  obtain ⟨_,_,_,_,_,_,_,p⟩ := R5WTapes.checked Y.names Y.history Y.old fall Y.src.marked
  exact ⟨R5WCrossClosed.strict Y.names Y.src Y.history Y.old fall (fun i => (p i).2.2.2.2.1),
    fun _ _ _ => open_lt Y fall (fun i => (p i).2.2.2.1)⟩

open R5WLetterRows (Data Located)
variable (u : Fin (n+1))

def Miss := ∃ (B : Data X u), Located X u B ∧ ∃ d, ChainOf X u B d ∧
    ((Shut X d ∧ ClosedGap X d) ∨ (Sent X d ∧ OpenGap X d))

theorem miss (fall : Fall Y) (fail : ¬ Y.Least u) : Miss Y u := by
  obtain ⟨B,l⟩ := R5WLetterRows.rows Y u (R5WEarly.early Y)
  obtain ⟨d,c,cases⟩ := column u Y fall B l fail
  obtain ⟨a,b⟩ := strict Y fall
  exact ⟨B,l,d,c,cases.imp (fun t => ⟨t,closed_gap Y a c.1 t⟩)
    (fun t => ⟨t,open_gap Y u B (fun y x w _ => b y x w) c t⟩)⟩

theorem on_original {P : Extra n} (v : verify D P) (fall : Fall X) (fail : ¬ X.Least u) : Miss X u := by
  let Y : Request M R D (query D P) A₀ := {X with history := strengthen X v}
  obtain ⟨B,l,d,c,s⟩ := miss Y u fall fail
  exact ⟨⟨B.row,B.len,B.kid,B.tag,B.low,B.read,B.dom,B.atKid,B.tag_eq⟩,l,d,⟨c.1,fun j => c.2.1 j,c.2.2⟩,s⟩

/-- 两表重新计费后，原实选集足以严格支付同一实际字母集的每个有效格。
此处没有把旧付款者当作新表的最优列成员。 -/
theorem payments (fall : Fall Y) (B : Data Y u) (l : Located Y u B)
    (a r : Ranking H₀) (cost : R5WCrossSize.Priced R H₀ a) :
    R5WGoodPart.Payments (retable Y u a r (R5WLetterOrder.blocks Y fall u B l))
      (Set.range Y.u) (oldPick Y) := by
  obtain ⟨closedLT,openLT⟩ := strict Y fall
  intro c use j lt y
  have mem : Cell Y u B y := ⟨c,use,j,lt,rfl⟩
  have tag : (retable Y u a r (R5WLetterOrder.blocks Y fall u B l)).tag y =
      (Y.pre.raw Y.pre.first).name y := congrFun B.tag_eq _
  rw [tag]
  rcases trace Y u B (R5WLetterOrder.tested Y fall) l mem with ⟨i,p,w,h⟩|⟨t,w,h⟩
  · obtain ⟨e,m,s⟩ := h.stored a cost
    obtain ⟨eq,ip,mom,sub⟩ := h
    have key := (R5WCrossClosed.same_mother Y.pool closedLT Y.cmp ip mom sub).2
    rw [← eq] at key
    exact .inl ⟨e,m,Y.u i,⟨i,rfl⟩,key,s⟩
  obtain ⟨m,e,s,k⟩ := h.1.stored r
  exact .inr ⟨e,m,rfl,t,h.1.1,s,openLT _ _ _ h,k⟩

/-- 以相同程序取较强验史，仍在原 `Used` 和原字母码上得到覆盖全行的付款。 -/
theorem actual {P : Extra n} (v : verify D P) (fall : Fall X) :
    ∃ b : Blocks H₀ (X.pre.raw X.pre.first) (closed X X.r) (Used X.audit u) X.letters.code,
      ∀ a r, R5WCrossSize.Priced R H₀ a →
        R5WGoodPart.Payments (retable X u a r b) (Set.range X.u) (oldPick X) := by
  let Y : Request M R D (query D P) A₀ := {X with history := strengthen X v}
  obtain ⟨B,l⟩ := R5WLetterRows.rows Y u (R5WEarly.early Y)
  exact ⟨R5WLetterOrder.blocks Y fall u B l,payments Y u fall B l⟩
end
end R5WCrossJoin
