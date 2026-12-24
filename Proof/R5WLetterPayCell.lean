import R5WLetterPaySame
import R5WLetterRowsSource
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

/-- 任一直接首父根的实际回复至多为属主。 -/
theorem reply_or_closed (pick : pick₀ x) (l : Load R H₀ x z f) (a : Frame R z k v)
    (hj : j < len R (height R z k)) (par : Parent R (get R (height R z k) j) R.zero (phys R z)) :
    R5WBlocks.Closed R (height R z k) j ∨
      ∃ p ≤ phys R z, Reply R (get R (height R z k) j) p := by
  by_cases c : R5WBlocks.Closed R (height R z k) j
  · exact .inl c
  right
  by_cases bare' : R.right (get R (get R (height R z k) j) R.zero) = R.zero
  case neg => exact ⟨_,le_rfl,.inr ⟨bare',par⟩⟩
  obtain ⟨_,_,m,_,_,src⟩ := source X pick l
  have walk := a.1
  rw [src] at walk
  have seen := walk_layer R (X.src.inspect m) walk
  have bound := (level_bound R (X.src.marked m).2.1 walk).2
  rw [a.2.2.2.2.1,R.left_pair] at bound seen
  rw [a.2.2.2.2.2] at seen
  have more : R.one < len R (get R (height R z k) j) := by
    refine ((R5WBlocks.next R).mpr par.1).lt_of_ne ?_
    intro eq
    exact c ⟨hj,.inr ⟨eq.symm,(bare R (X.src.marked m).2.1.1 bound hj par.1).mpr bare'⟩⟩
  obtain ⟨s,ls,att⟩ := seen
  let t := add R (R.S (phys R z)) j
  have lt : t < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ hj
  have row : get R s t = get R (height R z k) j := att.2.2 _ hj
  obtain ⟨p,law⟩ := (X.src.inspect m).laws (X.src.simple m) ls lt (base_le R _ _) (k := R.one)
    (by rw [row];exact more)
  refine ⟨p,?_,.inl ⟨bare',by rw [← row];exact law.parent⟩⟩
  obtain ⟨q,_,path,e|⟨i,_,idx,h⟩⟩ := law.cut
  · exact ((show R.zero < R.one from (R5WBlocks.lt_next R).mpr le_rfl).ne' e.1).elim
  obtain rfl : R.zero = i := R.succ_injective idx
  rw [row] at h
  exact (via_le R path).trans_eq (first_eq R h par)

/-- 入闭池的数码没有一空回复。 -/
theorem pool_shut (ip : InPool R X.d w) (p : Num V) : ¬ Reply R (head R w) p := by
  have rt := X.src.atRoot R ip
  obtain ⟨b,e,_⟩ := ip
  exact none_of_closed R (X.src.marked b).2.1.1 (rt.bound.trans_eq e) rt.closed p

/-- 已有回复且保留子层实址的记录，无论是否继承，都不在两个原池中。 -/
theorem neither (pick : pick₀ x) (l : Load R H₀ x z f) (lev : base R w = R.S (phys R z))
    (e : Reply R (head R w) p) (lo : p ≤ phys R z) (store : R5WLetterRows.Store R H₀ x (numeral H₀ w) y) :
    ¬ (Z₀).member y ∧ ¬ (T₀).member y := by
  have placeY : Place H₀ y (numeral H₀ w) := by
    rcases store with reuse|⟨_,rfl⟩
    · have h := (R5WLetterRows.reuse_iff R e).mp reuse
      obtain ⟨_,_,_,_,_,_,_,_,_,load,_⟩ := open_source X pick l lev e h
      exact (place load).mpr rfl
    exact (place_num _ _ _).mpr rfl
  constructor
  · rintro ⟨_,_,_,c⟩
    obtain ⟨t,q,_,st,load,_⟩ := Child.read R c
    obtain rfl := OldInduction.old_inj H₀ ((place load).mp placeY)
    exact no_step R e (by rw [lev];exact (R5WBlocks.lt_next R).mpr lo) t st
  rintro ⟨b,u,eq,oc,rfl⟩
  obtain rfl := OldInduction.old_inj H₀ ((place_num _ _ _).mp placeY)
  exact pool_shut X ⟨b,eq,oc⟩ p e

/-- 剩下的闭支付恰是数码上的两项严格不等式，必须由同一个母支付。 -/
def Larger (s : Num V) := ∃ i t, X.u i = numeral H₀ t ∧
  CleanLT R D s (loc R t) ∧ charge R s < charge R (loc R t)

theorem closed_iff (ip : InPool R X.d w) : Bill X (numeral H₀ w) ↔ Larger X (loc R w) := by
  have tag := closed_tag X ip
  have cost (t) : X.r.size (numeral H₀ w) < X.r.size (numeral H₀ t) ↔
      charge R (loc R w) < charge R (loc R t) := by
    rw [(X.cost _).1,(X.cost _).1,(cast_order R X.names).lt_iff_lt]
  constructor
  · intro h
    obtain ⟨_,_,_,⟨i,rfl⟩,key,sz⟩ := h.resolve_right (fun h => h.1 tag)
    obtain ⟨_,t,_,_,e⟩ := X.pool i
    have q := (rooted X.src X.pool e).1
    rw [e] at key sz
    exact ⟨i,t,e,(X.cmp _ _ ip q).mp key,(cost t).mp sz⟩
  rintro ⟨i,t,e,key,sz⟩
  have q := (rooted X.src X.pool e).1
  exact .inl ⟨tag,(inPool_iff H₀ R X.d _).mp ip,_,⟨i,e⟩,(X.cmp _ _ ip q).mpr key,(cost t).mpr sz⟩

/-- 对所有被扫描到的格子，开格在原池成员处就失败。 -/
theorem cell_iff (pick : pick₀ x) (l : Load R H₀ x z f) (a : Frame R z k v)
    (hj : j < len R (height R z k)) (par : Parent R (get R (height R z k) j) R.zero (phys R z))
    (store : R5WLetterRows.Store R H₀ x (numeral H₀ (child R z v j)) y) :
    Bill X y ↔ R5WBlocks.Closed R (height R z k) j ∧
      Larger X (site R (height R z k) (R.S (phys R z)) j) := by
  have loc' := at_child R a (limit X pick l) j
  rcases reply_or_closed X pick l a hj par with c|⟨p,lo,e⟩
  · have ip := (inPool_iff H₀ R X.d _).mpr (closed_member X pick l a c).2
    obtain rfl := (R5WLetterRows.store_closed R (pool_shut X ip)).mp store
    rw [closed_iff X ip,loc',and_iff_right c]
  have lev : base R (child R z v j) = R.S (phys R z) := by rw [R5WBranches.base,loc',R5WPool.bottom,site,R.left_pair,R.right_pair]
  have rep : Reply R (head R (child R z v j)) p := by
    rw [head,R5WBranches.word,col,loc',R5WPool.layer,site,R.right_pair,R.left_pair,R.left_pair];exact e
  obtain ⟨left,right⟩ := neither X pick l lev rep lo store
  refine iff_of_false (fun h => h.elim (fun v => right v.2.1) (fun v => left v.2.1)) ?_
  intro h
  exact pool_shut X ((inPool_iff H₀ R X.d _).mpr (closed_member X pick l a h.1).2) p rep
end
end R5WLetterPay
