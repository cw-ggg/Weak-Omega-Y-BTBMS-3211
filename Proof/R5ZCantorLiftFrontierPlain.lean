import R5ZCantorLiftFrontierQuiet
/-! Plainness of the result follows from the source alone. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
open R5ZTipStruct (stage Stage Tip Tree Packet forest batch Out)
open R5ZTipTails (PlainTip PlainTree PlainPacket)
open R5ZTipOrder (All batch_rel)
variable {α β γ δ : Type}
  {a : R5ZTipStruct.Codec α} {b : R5ZTipStruct.Codec β}
  {f : R5ZTipStruct.Pass α β} {m n : ℕ}

theorem all_batch {p : γ → Prop} {q : δ → Prop} {go : γ → Out α β δ}
    {l : List γ} {t : List δ} {r : List (α × β)}
    (h : All p l) (e : R5ZTipStruct.batch go l = some (r,t))
    (k : ∀ {x r y}, p x → go x = some (r,y) → q y) : All q t := by
  have v := batch_rel (E:=fun _ y => q y) h e k
  intro y i
  obtain ⟨_,_,w⟩ := Table.memberRight v i
  exact w

variable [LinearOrder α] [LinearOrder β] {C : Codec α} {D : Codec β}
  {N : Names α} {M : Names β}

theorem target (c : C.Ready N) (d : D.Ready M) (same : f.small = C.changeSmall D) (n : ℕ) :
    (∀ {t log v}, PlainTip N t → (stage a b f m n).convertTip t = some (log,v) → PlainTip M v) ∧
    (∀ {t log v}, PlainTree N t → (stage a b f m n).cross t = some (log,v) → PlainTree M v) ∧
    (∀ {t log v}, PlainPacket N t → (stage a b f m n).change t = some (log,v) → PlainPacket M v) := by
  induction n with
  | zero => exact ⟨by intros;contradiction,by intros;contradiction,by intros;contradiction⟩
  | succ n ih =>
    let s := stage a b f m n
    refine ⟨?_,?_,?_⟩
    · intro t log v h e
      cases h with
      | dual =>
        change some ([],Tip.dual) = some (log,v) at e
        cases e;exact .dual
      | odd paid high =>
        obtain ⟨_,_,_,_,p,q,u⟩ := R5ZTipStruct.read_odd (a:=a) (b:=b) (f:=f) (m:=m) (s:=s) e
        cases u
        refine .odd (all_batch (p:=fun x : ℕ × Packet α => PlainPacket N x.2) (q:=fun y : ℕ × Packet β => PlainPacket M y.2)
          paid p ?_) (all_batch high q ih.2.1)
        intro x r y pay run
        obtain ⟨⟨_,_⟩,h,w⟩ := Option.map_eq_some_iff.mp run
        cases w;exact ih.2.2 pay h
    · rintro _ _ _ ⟨tip,low⟩ e
      obtain ⟨_,_,_,_,p,q,u⟩ := R5ZTipStruct.read_cross (s:=s) e
      cases u;exact .mk (ih.1 tip p) (ih.2.2 low q)
    · rintro _ _ _ ⟨kids,tail⟩ e
      obtain ⟨_,_,_,p,q,u⟩ := R5ZTipStruct.read_change (f:=f) (s:=s) e
      cases u
      obtain ⟨_,h,_,j,_⟩ := R5ZTipTails.change c d tail
      rw [same] at q
      exact .mk (all_batch kids p ih.2.1) ((Option.some.inj (h.symm.trans q)) ▸ j)

theorem result (c : C.Ready N) (d : D.Ready M) (same : f.small = C.changeSmall D)
    {l : Trees α} {t : Trees β} {r : List (α × β)} (ok : All (PlainTree N) l)
    (e : forest a b f m n l = some (r,t)) : All (PlainTree M) t :=
  all_batch ok e (target (a:=a) (b:=b) (m:=m) c d same n).2.1
end R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
