import R5WCrossOpenCell
/-! 新重量、跨层登记和同程序的首切付款。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WCrossOpen
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WCode R5WHistory R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WFreeze (Keys Seed smallLt)
noncomputable section
variable {U K A B : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  (R : RawModel (Tests V)) [LinearOrder K] [LinearOrder A] [LinearOrder B]
  {n m : ℕ} {M : Thin.Model true (n+1) V} {u : Num V → Old V}
  {Q : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J.admissible = Admissible M.toHeadData)
  {D : Decoder m} {f : Num V → Num V}
  {d : R5WKeys.TextOrder R M.toHeadData A} {P : R5WKeys.Parts M.toHeadData A B}
local notation "H₀" => M.toHeadData
local notation "S₀" => R5WCrossStep.bareSetup R names ad k (R5WCrossSize.rank R names p) h J adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)
open R5WFreeze (Load Slot phys)
open R5WLetterRows (Frame input Store child)
open R5WCrossStep (Below height)
open R5WTerminal (Chain CopyAt)
local notation "pick₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)

def Bill (x : Old V) (i w : Num V) (y : Old V) : Prop :=
  let S := S₀
  let Z := Z₀
  (S.actual (view V g₀) S.first).member y ∧ Z.member y ∧ Z.name y ≠ ⊥ ∧
  ∃ b t v a, Slot R H₀ x i b ∧ Chain H₀ x t ∧ pick₀ t ∧
    (letI := numOrder H₀; letI := numBot (H := H₀) h; Z.selected J t) ∧
    Load R H₀ t v a ∧ Load R H₀ y w a ∧ Below R v w ∧ CopyAt H₀ t (numeral H₀ w) y ∧
    Z.name t = ↑b ∧ Z.name y = ↑b ∧ Z.key y < Z.key t ∧ Z.size y < Z.size t

/-- 直接投影到 `R5WGoodPart.Payments` 的开支，标签只须在这一格对齐。 -/
theorem Bill.payment {x y : Old V} {b w : Num V} (bill : Bill R names ad k p h J adm x b w y)
    {tag : Old V → WithBot (O H₀)} (eq : (Z₀).name y = tag y) :
    tag y ≠ ⊥ ∧ (Z₀).member y ∧ (Z₀).name y = tag y ∧
    ∃ t, pick₀ t ∧ (Z₀).name t = tag y ∧ (Z₀).key y < (Z₀).key t ∧ (Z₀).size y < (Z₀).size t := by
  obtain ⟨_,mem,ne,_,t,_,_,_,_,pick,_,_,_,_,_,nt,ny,lt,sz⟩ := bill
  exact ⟨eq ▸ ne,mem,eq,t,pick,nt.trans (ny.symm.trans eq),lt,sz⟩

def Opens : Prop := ∀ {x y a : Old V} {z i v j e b : Num V},
    pick₀ x → Load R H₀ x z a → i < len R (head R z) → Frame R z i v →
    j < R5WLetterRows.count R (input R z i v e) →
    Reply R (get R (height R z i) (R5WLetterRows.pos R (input R z i v e) j)) b → b < phys R z →
    Store R H₀ x (numeral H₀ (child R (input R z i v e) j)) y →
    Bill R names ad k p h J adm x b (child R (input R z i v e) j) y

variable {T : BitTest (good m)} {E : Extra m} {L : Type} [LinearOrder L]

theorem opens {c : Num V → Num V} (cert : Certified D T) (book : Book R H₀ D (checks D E) f c)
    (old : Admissible H₀ (OldInduction.old H₀ ∘ f)) (fall : ∀ i j, i < j → Earlier R (f j) (f i))
    (src : Source R D f) (pool : ∀ i, R5WBlocks.member H₀ R f (u i))
    (complete : R5WKeys.Complete R d P) (read : R5WKeys.Reads R P k)
    {key : Old V → L} {q : Ranking H₀} (s : R5WCrossSize.Chosen R names ad k p h J adm f key q) :
    Opens R names ad k p h J adm := by
  intro x y a z i v j e b pick l hi fr hj reply lt out
  have mat := R5WCrossStep.bareMatch R names ad k (R5WCrossSize.rank R names p) h J adm
  have run := (execute M S₀).choose_spec.1
  obtain ⟨live,mem,b,t,r,w,slot,chain,sel,ld,ly,down,cp,nt,ny,less,small⟩ :=
    open_cell mat (R5WKeys.barePhysical R names) run src pool complete read cert book old fall
      (q := p) rfl pick l hi fr hj reply lt out
  exact ⟨live,mem,by rw [ny];exact WithBot.coe_ne_bot,b,t,r,w,slot,chain,sel,s.2.2.1 _ sel,
    ld,ly,down,cp,nt,ny,less,small⟩

/- 与两次重选共用同一历史。对任一完备键读法给出全部早回复开格的付款。 -/
omit [LinearOrder A] [LinearOrder B] [LinearOrder K] [LinearOrder L] in
theorem first (cert : Certified D T) (v : Verified D (checks D E))
    (old : Admissible H₀ (OldInduction.old H₀ ∘ f)) (ok : ∀ i, Marked R D (f i))
    (fall : ∀ i j, i < j → Earlier R (f j) (f i)) (mix : NatPlus.Mixed H₀ Q) :
    ∃ t, Book R H₀ D (checks D E) f t ∧ Source R D f ∧ R5WKeys.Checked R D ∧
    ∃ (L : Type) (_ : LinearOrder L) (key : Old V → L) (q : Ranking H₀),
      R5WPool.Compares H₀ R D f key ∧ R5WCrossSize.Priced R H₀ q ∧
    ∃ (u : Num V → Old V) (ad : Admissible H₀ u), (∀ i, R5WBlocks.member H₀ R f (u i)) ∧ Seed R H₀ D u ∧
    ∃ (J : letI := numOrder H₀; letI := numBot (H := H₀) h; Tails (Num V) (Old V))
      (adm : letI := numOrder H₀; letI := numBot (H := H₀) h; J.admissible = Admissible H₀)
      (p : Ranking H₀), OnSquares M (fun x y => (R5WCrossSize.rank R names p).rank x ≤ (R5WCrossSize.rank R names p).rank y) ∧
    ∀ {A B K : Type} [LinearOrder A] [LinearOrder B] [LinearOrder K]
      {d : R5WKeys.TextOrder R H₀ A} {P : R5WKeys.Parts H₀ A B} (k : Keys V K),
      R5WKeys.Complete R d P → R5WKeys.Reads R P k → R5WCrossSize.Chosen R names ad k p h J adm f key q ∧
        Opens R names ad k p h J adm := by
  obtain ⟨t,b,src,check,L,o,key,q,cmp,cost,u,ad,mem,seed,J,adm,p,prio,chosen⟩ :=
    R5WCrossSize.first R names h cert v old ok fall mix
  refine ⟨t,b,src,check,L,o,key,q,cmp,cost,u,ad,mem,seed,J,adm,p,prio,?_⟩
  intro A B K _ _ _ d P k a r
  have s := chosen k a r
  exact ⟨s,opens R names ad k p h J adm cert b old fall src mem a r s⟩
end
end R5WCrossOpen
