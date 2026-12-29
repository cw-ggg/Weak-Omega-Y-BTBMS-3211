import R5HighSend
import R5HighRootSlice

/-! 从实际解码器、旧图的同一本历史和首行的原生请求构造冻结账本。 -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WBranches R5WFreeze R5WHistory R5WCode R5KProgram
open R5WCrossStep (Below depth)
open R5WChanges (Copy lookup used query count Boundary Diff)
open R5WReselectSend (Record Check Bill Scan)
open R5WRender (entire originAt)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {u : Num V → Old V} {L : Old V → Prop} {n : ℕ} {D : Decoder n}
  {x y f h : Old V} {z w s t v i j k r : Num V}
open R5WKeys (lengthAt suffix cell Parts TextOrder Complete)
variable {E A B K : Type} [LinearOrder E] [LinearOrder A] [LinearOrder B] [LinearOrder K]
  {X : Facts R H D u L} {T : E → Fibre H (WithBot K) (O H)}
  {p : Parts H A B} {cut : E → Old V → Num V} {g e : E}
open R5HighUp R5HighRoot R5WChoose R5HighCuts BoundedDef HullTriangle
set_option maxRecDepth 8000

variable {d h₀ : Num V → Num V} {A₀ : Raw (Tests V)}
    (Y : Request R H (decoderFor n) d A₀) (key : Keys V (WithBot K))
    (book : Book R H (decoderFor n) (audit n) d h₀)
    {β : E → Label H} {marks : O H → E → Prop} {C : Events V E} {first : E}
    (bot : ∀ e, first ≤ e) (raw : T first = Y.raw key) (base : β first = ↑(zero H))
    (rd : Slice.Readable {C.code} (Y.inputs.event T β marks))

include bot raw base rd in
theorem stock : Stock R H Y.u (Y.slice key).selected := by
  refine ⟨Y.names,Y.ad,?_,?_⟩
  · rw [← Y.event key (marks := marks) (fun e => (bot e).not_gt) raw base]
    refine rd.selected_def (π := fun _ => first) ?_ id (.inl rfl)
    rintro _ rfl
    exact Term.const _
  intro x h
  obtain ⟨a,r,ch,reg⟩ := Y.parent key h
  refine ⟨a,r,ch,fun z => (reg.resolve_right fun p => p.1.ne z.symm).2,fun t => ?_⟩
  obtain ⟨_,l,ticket,_,b⟩ := reg.resolve_left fun p => t.ne p.1.symm
  exact ⟨l,ticket,b⟩

include book in
theorem sourceFacts (s : Stock R H Y.u (Y.slice key).selected) :
    ∃ X : Facts R H (decoderFor n) Y.u (Y.slice key).selected, X.d = d ∧ X.t = h₀ := by
  obtain ⟨cert,_,_,eq⟩ := R5WReselectReview.extended (R5WEqualityAudit.checks n)
  refine ⟨⟨s,_,cert,d,h₀,R5WCrossJoin.query (decoderFor n) (R5WEqualityAudit.checks n),
    book,Y.old,Y.fall,Y.src,Y.mem,?_⟩,rfl,rfl⟩
  intro i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := R5WTapes.project (book.finalCheck i)
  exact (R5WReselectSend.congruent eq _).mp h.1

include bot raw base rd book in
theorem panel {c : Carrier T} (sel : c.chosen = fun e => (Y.inputs.event T β marks e).selected)
    {ord : TextOrder R H A} (top : Complete R ord p) (scale : R5WRender.Scale R ord K)
    (value : ∀ x i, key.value x i = ↑(scale.value (x,.cut i))) (f₀ : Cursors H T)
    (beginAt : ∀ x, (Y.slice key).selected x → f₀.cut first x = Y.cut x)
    (bound : ∀ e x, (T e).member x → f₀.cut e x ≤ lengthAt R H x)
    (name : ∀ e x, (T e).name x = R5WFreeze.label R H x (f₀.cut e x))
    (text : ∀ e x, (T e).key x = key.value x (f₀.cut e x))
    (size : ∀ e x, (T e).size x = Y.inputs.p.size x) :
    ∃ X : Facts R H (decoderFor n) Y.u (Y.slice key).selected, X.d = d ∧ X.t = h₀ ∧
      Nonempty (Panel X p T f₀.cut) := by
  obtain ⟨X,data,terms⟩ := sourceFacts Y key book (stock Y key bot raw base rd)
  refine ⟨X,data,terms,⟨ord,top,scale,?_,?_,fun e x m _ => bound e x m,name,
    fun e x => (text e x).trans (value x _),size⟩⟩
  · intro g e l x m
    have a := c.earlier _ _ m _ ((bot g).trans_lt l)
    rw [sel,Y.event key (marks := marks) (fun e => (bot e).not_gt) raw base] at a
    exact a
  intro e x m a
  obtain ⟨_,_,ch,_⟩ := Y.parent key a
  obtain ⟨_,_,_,st,ld,_⟩ := R5WCrossStep.Child.read R ch
  rw [address_eq R ld,← init R Y.names ld st.2]
  change Y.cut x ≤ _
  rw [← beginAt x a]
  apply le_of_not_gt
  intro l
  have b := (R5WKeys.num_order Y.names _ _ R.less).mpr l
  letI := numOrder H
  exact (f₀.mono x first e (bot e) m).not_gt b

#print axioms sourceFacts
#print axioms panel
end
end R5HighSend
