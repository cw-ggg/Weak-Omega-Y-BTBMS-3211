import R5WLetterPaySource
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WLetterPay
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra Parent)
open R5WLetterRows (Frame height)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x f y : Old V} {z w i j k v p : Num V}
local notation "H₀" => M.toHeadData
local notation "Z₀" => X.pre.raw X.pre.first
local notation "T₀" => R5WBlocks.pool R X.d H₀ X.key X.r
local notation "g₀" => Classical.choose (execute M X.pre)
local notation "pick₀" => X.pre.picked (view V g₀) X.pre.first
local notation "match₀" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph₀" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))

/-- `Payments` 中的一格，名取自同一首切原表。 -/
def Bill (y : Old V) :=
  ((Z₀).name y = ⊥ ∧ (T₀).member y ∧ ∃ z, z ∈ Set.range X.u ∧
    (T₀).key y < (T₀).key z ∧ (T₀).size y < (T₀).size z) ∨
  ((Z₀).name y ≠ ⊥ ∧ (Z₀).member y ∧
    ∃ z, pick₀ z ∧ (Z₀).name z = (Z₀).name y ∧ (Z₀).key y < (Z₀).key z ∧ (Z₀).size y < (Z₀).size z)

theorem closed_same (pick : pick₀ x) (l : Load R H₀ x z f) (dj : Direct R z j)
    (c : R5WBlocks.Closed R (word R z) j) : Bill X (numeral H₀ (replace R z j)) := by
  obtain ⟨ip,a,key,sz⟩ := pay_closed match₀ ph₀ run₀ X.src X.pool X.cmp X.cost pick l dj c
  exact .inl ⟨closed_tag X ip,(inPool_iff H₀ R X.d _).mp ip,_,⟨a,rfl⟩,key,sz⟩

variable (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i))
include fall

theorem bare_price : OldPrice R X.pre g₀ := by
  obtain ⟨_,_,laws,sound,seen,shifts,test,_⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  have runs := R5WTapes.runs match₀ ph₀ run₀ X.src X.pool laws sound seen shifts test X.s X.value
  have more := (R5WRebase.checked R X.names (R5WTapes.terminal X.history) X.old fall X.src.marked).2.2.2.2
  exact oldPrice match₀ ph₀ run₀ X.src X.pool (fun a => (more a).1.2.1)
    (fun a => (more a).1.2.2.1) (fun a => (more a).1.2.2.2) runs

theorem open_same (pick : pick₀ x) (l : Load R H₀ x z f) (dj : Direct R z (col R w))
    (bare : R.right (get R (head R w) R.zero) = R.zero) (r : Reused R X.pre g₀ x y w) : Bill X y := by
  obtain ⟨b,t,q,h,u,path,chosen,ld,st,lt,_,step,r',cp,cy,copy,tag,live,name⟩ := r
  have smaller := bare_price X fall b t y r' q w u h x z f pick l path dj bare chosen ld st step lt cp cy copy live
  have cost := pay_size match₀ (q := X.p) rfl ld st lt step copy
  refine .inr ⟨by rw [name];exact WithBot.coe_ne_bot,
    ((X.pre.bottom_mem _ y).mp live).1,t,chosen,tag.trans name.symm,smaller,cost⟩

/-- 同层直接孩子，除去回复给属主所需的新签发。 -/
theorem same_layer (pick : pick₀ x) (l : Load R H₀ x z f) (a : O H₀)
    (valid : j < count R z) (old : ¬Reply R (head R (R5WBranches.index R z j)) (phys R z)) :
    Bill X (kid R H₀ a x j) := by
  have dj := direct R valid
  rcases (classify match₀ ph₀ run₀ X.src X.pool a pick l valid).2 with
    ⟨c,eq,_⟩|⟨_,⟨st,_⟩|⟨bare,reuse⟩⟩
  · rw [eq]; exact closed_same X pick l dj c
  · exact (old st.2.2.2.2).elim
  refine open_same X fall pick l ?_ bare reuse
  rw [R5WBranches.index,col,(moved match₀ ph₀ run₀ X.src X.pool pick l dj.2.1).1,site,R.right_pair]
  exact dj
end
end R5WLetterPay
