import R5WLetterMin

/-! 最小项反例必须脱离每个实际闭母前段。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterMin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys Classical
open HeadClock R5WDescent R5WPrices R5WChanges R5WJoin
open R5WGoodPart (Used)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {H : HeadData V} {R : RawModel (Tests V)} {n : ℕ} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n} (X : Request M R D Q A₀)
  (i : Fin (n+1))

/-- 对局部可算函数，内部初段上的值有内数界。 -/
theorem ceiling (R : RawModel (Tests V)) (names : BareRun.Named H)
    {f : Num V → Num V} (eval : Calc H {nat} f) (n : Num V) : ∃ b, ∀ j < n, f j ≤ b := by
  let p := fun n => ∃ b, ∀ j < n, f j ≤ b
  have small : Def H {nat} p := by
    have t : Term H {nat} (nat (V := V)) := .inl rfl
    let Γ := up (up {nat (V := V)} (nat (V := V))) (nat (V := V))
    have a : Calc H Γ (fun z => z.1.1) := Eval.number H ((t.fst _).fst _)
    have b : Calc H Γ (fun z => z.1.2) := Eval.number H ((Term.snd H _ _).fst _)
    have j : Calc H Γ (fun z => z.2) := Eval.number H (Term.snd H _ _)
    have v : Calc H Γ (fun z => f z.2) := eval.comp Prod.snd (by rintro _ rfl; exact Term.snd H _ _)
    exact (((lt_test R names j a).imp ((lt_test R names b v).neg.congr fun _ => not_lt)).all
      (numbers H)).ex (numbers H)
  apply names.frame.induction p (small.forget.reals H) _ n
  intro k ih
  rcases R.cases_num k with rfl|⟨v,rfl⟩
  · exact ⟨R.zero,fun j l => ((R5WBlocks.zero_le R j).not_gt l).elim⟩
  have l : v < R.S v := (R5WBlocks.lt_next R).mpr le_rfl
  rw [← congrFun (congrFun R.less v) _] at l
  obtain ⟨b,m⟩ := ih v l
  refine ⟨max b (f v),fun j q => ?_⟩
  rcases ((R5WBlocks.lt_next R).mp q).eq_or_lt with rfl|w
  · exact le_max_right _ _
  exact (m j w).trans (le_max_left _ _)

theorem mother_bound (j : Num V) : ∃ b, ∀ l, l ≤ j → ∀ p,
    X.u l = OldInduction.old M.toHeadData p → R.left p ≤ b := by
  choose g t r using X.pool
  have old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ t) := by
    rw [show OldInduction.old M.toHeadData ∘ t = X.u from funext (fun l => (r l).2.2.symm)]
    exact X.ad
  obtain ⟨a,rep⟩ := R5WHistory.of_old old
  have read : Calc M.toHeadData {nat} t := by
    have h : Term M.toHeadData {nat} (nat (V := V)) := .inl rfl
    exact (Def.entry (.const _ (.old a.property)) (h.fst nat) (Term.snd _ _ _)).congr
      (fun z => (rep z.1 z.2).trans eq_comm)
  obtain ⟨b,m⟩ := ceiling R X.names (apply_test R X.names Raw.PR.id.left read) (R.S j)
  refine ⟨b,fun l v p e => ?_⟩
  rw [← OldInduction.old_inj M.toHeadData ((r l).2.2.symm.trans e)]
  exact m l ((R5WBlocks.lt_next R).mpr v)

/-- 实际余字母从预选中的一个母行读取，该行位于指定闭根的真实窗口。 -/
def Supports (c : X.C) (l : Num V) := ∃ (z : X.rows.Occ) (j p : Num V),
  X.audit.tails z i j = ↑c ∧
  X.u l = OldInduction.old M.toHeadData p ∧
  R5WTerminal.Anchor R p (address R M.toHeadData z.val.1)

theorem supported {c : X.C} (hc : Used X.audit i c) : ∃ l, Supports X i c l := by
  obtain ⟨z,j,h⟩ := hc
  have pick := R5WGoodPart.sender R X.names X.ad X.k X.p X.h X.F X.adm z
  have m := bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
  have first := barePhysical R X.names
  have run := (R5WRegister.execute M X.pre).choose_spec.1
  obtain ⟨v,_,t⟩ := R5WTerminal.loaded m first (R5WChanges.present run pick)
  obtain ⟨l,p,a,w⟩ := R5WTerminal.anchor m first run X.src X.pool pick t
  exact ⟨l,z,j,p,h,a,by rw [address_eq R t];exact w⟩

/-- 真实闭母列的任一内数前段同时控制其全部签发名和换名下的余高长度。 -/
theorem support_bound (j : Num V) : ∃ k, ∀ c l, Supports X i c l → l ≤ j → Short X k c := by
  obtain ⟨b,m⟩ := mother_bound X j
  let f := fun t => len R (expr R t)
  have eval : Calc M.toHeadData {nat} f := apply_test R X.names (len_pr Raw.PR.id) (apply_test R X.names
    (show Raw.PR expr from compute_pr _ _) (Eval.number _ (a := id) (.inl rfl)))
  obtain ⟨k,h⟩ := ceiling R X.names eval (R.S b)
  refine ⟨k,?_⟩
  rintro c l ⟨z,y,p,hit,e,w⟩ u a v
  let t := R5WGoodPart.position X.audit i z y
  obtain ⟨g,_,eq⟩ := R5WGoodPart.position_spec X.audit i z hit
  have read : letter X i (z.val.1,t) = c := eq
  rw [← read]
  obtain ⟨⟨r,s,o⟩,root⟩ := R5WTerminal.rooted X.src X.pool e
  have same := R5WTerminal.anchor_same w root
  have atP := pool_at (X.cert R _ (X.src.marked r).1) s o
  rw [same.1,same.2] at atP
  have small : R5WBranches.col R (address R M.toHeadData z.val.1) <
      len R (R5WBranches.word R (address R M.toHeadData z.val.1)) := same.1 ▸ w.2.1
  have height := (X.cert R _ (X.src.marked r).1).2.2 _ atP.1 _ atP.2.1 atP _ small
  have support := R5WKeys.selectedBound R X.names X.ad X.k X.p X.h X.F X.adm z.val.1
  have pos := (num_order X.names _ _ R.less).mp z.property.2
  have valid := g.trans_le ((R5WBlocks.next R).mpr (pos.trans_le support))
  have cap := (height t valid).1.2.2.2.2.2.2.1
  have key := h _ ((R5WBlocks.lt_next R).mpr (cap.trans (s ▸ m l u p e)))
  rw [decode]
  unfold stream tapeAt R5WKeys.text
  exact if_neg (not_lt.mpr (key.trans (v.trans (R5WBlocks.shift_ge R _ _))))

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem best_strict {I K S A P : Type} [LinearOrder I] [OrderBot I] [LinearOrder K] [LinearOrder P]
    {T : R4Forest.Table A Unit K S} {F : R4Forest.Tails I A} {r : A → P} {u : I → A}
    (best : R4Forest.Best T F r () u) (inj : Injective r) {j l : I} (v : j < l) :
    T.key (u l) < T.key (u j) ∧ r (u j) < r (u l) := by
  have lt : T.key (u l) < T.key (u j) := best.valid.2.2 v
  refine ⟨lt,lt_of_le_of_ne (best.min j (u l) ?_ ?_) ?_⟩
  · exact ⟨u ∘ F.shift l,⟨F.closed best.valid.1 l,fun _ => best.valid.2.1 _,
      best.valid.2.2.comp_strictMono (F.mono l)⟩,congrArg u (F.first l)⟩
  · exact fun _ w => best.valid.2.2 (w.trans v)
  exact fun q => lt.ne (congrArg T.key (inj q).symm)

/-- 优先秩沿同一条最优闭母列严格增加。这里需要逐位最优性。 -/
theorem mother_strict {j l : Num V} (e : j < l) :
    X.key (X.u l) < X.key (X.u j) ∧ X.r.rank (X.u j) < X.r.rank (X.u l) := by
  have v := (num_order X.names _ _ R.less).mpr e
  have best := X.best
  have inj := X.r.injective
  have h := X.h
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  exact best_strict best inj v

/-- 在每个可能的反例中，所有支撑闭母最终同时越过指定优先秩。 -/
theorem escape (s : Old V) (all : Actual X i s) (ne : ∃ z, Mem (part V) z s)
    (fail : ¬Minimum X s) (j : Num V) : ∃ c, Member X s c ∧
      ∀ e, Member X s e → e ≤ c → ∀ l, Supports X i e l →
        j < l ∧ X.key (X.u l) < X.key (X.u j) ∧ X.r.rank (X.u j) < X.r.rank (X.u l) := by
  obtain ⟨k,h⟩ := support_bound X i j
  obtain ⟨c,m,q⟩ := long_tail X i s all ne fail k
  refine ⟨c,m,fun e u v l b => ?_⟩
  have w : j < l := lt_of_not_ge fun a => (q e u v).2 (h e l b a k le_rfl)
  exact ⟨w,mother_strict X w⟩

/-- 无须假设整个下段有界。每个实际闭母优先秩前段所支撑的
余字母中，任意非空旧码子集均有最小项。 -/
theorem least_on (j : Num V) (s : Old V)
    (sub : ∀ z, Mem (part V) z s → ∃ e l, X.letters.code e = z ∧ Supports X i e l ∧
      X.r.rank (X.u l) ≤ X.r.rank (X.u j))
    (ne : ∃ z, Mem (part V) z s) : Minimum X s := by
  obtain ⟨k,h⟩ := support_bound X i j
  refine least_of_coinitial X i s ?_ ne (k := k) ?_
  · intro z m
    obtain ⟨e,_,v,⟨w,y,_,t,_⟩,_⟩ := sub z m
    exact ⟨e,⟨w,y,t⟩,v⟩
  intro d m
  obtain ⟨e,l,v,a,b⟩ := sub _ m
  obtain rfl := X.letters.inj v
  exact ⟨e,m,le_rfl,h e l a (le_of_not_gt fun w => (mother_strict X w).2.not_ge b)⟩

/-- 任一指定右端以下，只要每个实字母能在指定闭母优先秩以前读到一次即可。
每个字母允许有任意多较晚的出现。 -/
def Covered (c : X.C) (j : Num V) := ∀ e, Used X.audit i e → e ≤ c →
  ∃ l, Supports X i e l ∧ X.r.rank (X.u l) ≤ X.r.rank (X.u j)

theorem least_at {c : X.C} {j : Num V} (cover : Covered X i c j) (s : Old V)
    (sub : ∀ z, Mem (part V) z s → ∃ e, Used X.audit i e ∧ e ≤ c ∧ X.letters.code e = z)
    (ne : ∃ z, Mem (part V) z s) : Minimum X s := by
  refine least_on X i j s ?_ ne
  intro z m
  obtain ⟨d,u,v,e⟩ := sub z m
  obtain ⟨l,a,b⟩ := cover d u v
  exact ⟨d,l,e,a,b⟩

theorem least (cover : ∀ c, Used X.audit i c → ∃ j, Covered X i c j) : X.Least i := by
  intro c hc
  obtain ⟨_,q⟩ := cover c hc
  exact least_at X i q
end
end R5WLetterMin
