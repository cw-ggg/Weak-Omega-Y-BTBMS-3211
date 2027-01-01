import R5ZHZYRawTools
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WFreeze R5WDescent R5WChoose
open R5HighFuse (Tables Vec)
open R5ZHZYScan
noncomputable section
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 1} {x y : Y → Old V} {a : Y → O H}
  {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} (X : Input H R d u (k+1) b)
open Local (old nat)

theorem stock (v : Var s x) : Free H s T (fun t => (R5WCrossStep.origin R X.names X.ad).stock (x t)) := by
  apply compile (R5WCrossStep.Safe.stock R X.names X.ad) x
  rintro _ rfl
  exact ⟨x,value v,fun _ => rfl⟩

theorem slots (v : Var s x) (g : Var s (obj H ∘ a)) :
    Free H s T (fun t => ∀ i j, X.plan.slots.atSlot (x t) i j → j < a t) := by
  refine Free.every (Rep.numbers H) (Free.every (Rep.ords H) (Free.imp ?_ ?_))
  · exact simple (Safe.slot_def R X.names (x:=x ∘ Prod.fst ∘ Prod.fst) (i:=Prod.snd ∘ Prod.fst)
      (a:=Prod.snd) (term ((v.lift _).lift _)) (term ((Var.last _ _).lift _)) (term (Var.last _ _)))
  exact Free.ofRep (Rep.mem (Var.last _ _) ((g.lift _).lift _))

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem issue (g : Var s (obj H ∘ a)) (v : Var s x) : Free H s T (fun t => Issued H (a t) (x t)) :=
  simple (Safe.issued_def (a:=a) (g:=x) (term g) (term v))

theorem rank (ev : Local.Eval H {old} mark X.p.code) (v : Var s x) (w : Var s y) :
    Free H s T (fun t => X.plan.p.rank (x t) ≤ X.plan.p.rank (y t)) := by
  have d := Safe.compare (R5WCrossSize.cost R X.names)
  have a := Safe.converse (P := fun x y => X.cost.size x < X.cost.size y) d
  have g := Safe.converse (P := fun x y => X.p.code x < X.p.code y) (Safe.compare ev)
  apply (compile (T:=T) (s:=s) (d.or ((d.neg.and a.neg).and g.neg)) (fun t => (x t,y t)) ?_).congr
  · intro t
    rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
    change _ ↔ _ ∨ _ ∧ X.p.code (x t) ≤ X.p.code (y t)
    simp only [comp_apply,not_lt]
    exact or_congr Iff.rfl (and_congr ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩ Iff.rfl)
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact ⟨y,value w,fun _ => rfl⟩
  obtain rfl : j = old := hj
  exact ⟨x,value v,fun _ => rfl⟩

variable {X} {e : Y → X.E}
abbrev cursor (X : Input H R d u (k+1) b) (e : Y → X.E) (x : Y → Old V) :=
  fun t => OldInduction.old H (X.cursor (e t) (x t))

theorem less (v : Var s x) (w : Var s y) (c : Value H s T (cursor X e x)) (f : Value H s T (cursor X e y)) :
    Free H s T (fun t => (X.plan.raw (e t)).key (x t) < (X.plan.raw (e t)).key (y t)) := by
  apply compile (R5WKeys.localKey X.names X.read)
    (fun t => (((x t,X.cursor (e t) (x t)),y t),X.cursor (e t) (y t)))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact ⟨_,f,fun _ => rfl⟩
  · exact ⟨_,value w,fun _ => rfl⟩
  · exact ⟨_,c,fun _ => rfl⟩
  obtain rfl : j = old := hj
  exact ⟨_,value v,fun _ => rfl⟩

theorem label {l : Y → Label H} (v : Var s x) (a : Var s (tagOf H ∘ l))
    (c : Value H s T (cursor X e x)) : Free H s T (fun t => (X.plan.raw (e t)).name (x t) = l t) := by
  have p : Free H (extend s (obj H)) (T ∘ Prod.fst) (fun t =>
      (X.plan.raw (e t.1)).name (x t.1) = ↑t.2) := by
    let Z := (Old V × Num V) × O H
    have b : Local.Term H {old} (old (V:=V)) := .inl rfl
    have h := Safe.consult_def R X.names (u:=fun t : Z => t.1.1) (t:=fun t => t.1.2) (d:=Prod.snd)
      ((b.fst nat).fst mark) ((Local.Term.snd H _ _).fst _) (Local.Term.snd H _ _)
    apply (compile (s:=extend s (obj H)) (T:=T ∘ Prod.fst) h
      (fun t => ((x t.1,X.cursor (e t.1) (x t.1)),t.2)) ?_).congr
    · exact fun _ => (label_iff R).symm
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
    · exact ⟨_,value (Var.last _ _),fun _ => rfl⟩
    · exact ⟨_,liftVal c ((Copy.refl s).up _),fun _ => rfl⟩
    obtain rfl : j = old := hj
    exact ⟨_,value (v.lift _),fun _ => rfl⟩
  have q : Free H (extend s (obj H)) (T ∘ Prod.fst) (fun t => (↑t.2 : Label H) = l t.1) := by
    apply Free.ofRep
    exact (Rep.nextEq H (a:=Prod.snd) (Var.last _ _) (a.lift _)).congr fun t =>
      (obj_inj H).eq_iff.trans ((strict_tag H).injective.eq_iff (a:=↑t.2) (b:=l t.1))
  apply (Free.every (Rep.ords H) (D:=fun t (b : O H) => (X.plan.raw (e t)).name (x t) = ↑b ↔ ↑b = l t) (p.iff q)).congr
  intro t
  generalize (X.plan.raw (e t)).name (x t) = m
  generalize l t = g
  refine ⟨fun h => ?_,fun h i => h ▸ eq_comm⟩
  cases m using WithBot.recBotCoe with
  | coe i => exact (h i).mp rfl
  | bot =>
    cases g using WithBot.recBotCoe with
    | bot => rfl
    | coe i => exact (h i).mpr rfl
end
end R5ZHZYRaw
