import R5WLetterOrderAudit
import R5WLetterPay
/-! 把附高内的旧回复链截回原拾取记录。复制日志可读取首切，即使副本不在原首表域中。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WLetterOrder
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic R5WChoose
open R5WInternal R5WPool R5WBranches R5WCode R5WFreeze R5WTerminal
open R5WHistory (Extra Prior Parent Listed Attached old_iff)
open R5WRebase (paidRoot limit)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : Nat} {D : Decoder n} {Q : Extra n}
  {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)} (X : R5WJoin.Request M R D Q A₀)
  {s t z w k i j p q : Num V} {x y f g u : Old V}
local notation "H₀" => M.toHeadData
local notation "ma" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))
local notation "pick₀" => X.pre.picked (view V (Classical.choose (execute M X.pre))) X.pre.first

theorem copy_script (l : Load R H₀ y w g) (e : Reply R (head R w) p) (bound : col R w < len R (word R w))
    (ls : Listed R (X.d i) (base R w) s) (atW : Attached R s (base R w) (word R w) s)
    (tape : Tape R s w j k) (log : ∀ a < phys R w, Prior R s (phys R w) (phys R w) a → Has R H₀ y a) :
    Script R H₀ y (cursor X y) j k := by
  have high : phys R w < len R s := by rw [atW.1];exact R5WBlocks.shift_strict R _ bound
  have simple := (X.src.simple i).simple ls high
  have row := (((X.src.inspect i).layer ls).2 _ high (base_le R _ _)).1
  have line : get R s (phys R w) = head R w := atW.2.2 _ bound
  have support (v) (c : Cited R s w v) : Supported R H₀ y v := by
    intro m h r a d lt
    unfold R5WRebase.limit at lt;rw [address_eq R l] at lt
    exact log _ lt (c m h r a d lt)
  have cut : cursor X y = start R w := by
    unfold cursor;rw [(ma).first]; exact (ph).first _ _ _ l _ e
  rw [cut]
  constructor
  · unfold R5WRebase.rootCode R5WKeys.lengthAt;rw [address_eq R l];exact tape.size
  · intro m h
    unfold R5WRebase.rootCode at h ⊢
    rw [address_eq R l] at h ⊢
    obtain ⟨⟨a,par,code⟩,paint,ok⟩ := tape.entry _ h
    refine ⟨⟨a,par,?_,code⟩,by unfold R5WRebase.limit;rw [address_eq R l];exact paint,support _ ok⟩
    let b := add R (start R w) m
    obtain ⟨v,law⟩ := (X.src.inspect i).laws (X.src.simple i) ls high (base_le R _ _) (k := b) (by rw [line];exact par.1)
    obtain rfl : v = a := first_eq R law.parent (line.symm ▸ par : Parent R (get R s (phys R w)) b a)
    have keep : R.zero < b ∨ R.right (get R (get R s (phys R w)) R.zero) ≠ R.zero := by
      rw [line];by_cases h : R.right (get R (head R w) R.zero) = R.zero
      · left;apply lt_of_lt_of_le _ (base_le R _ _)
        rw [R5WFreeze.start,if_pos h];exact (R5WBlocks.lt_next R).mpr le_rfl
      exact .inr h
    exact log _ law.lower ((old_iff simple row le_rfl law.lower).mpr (law.root keep))
  intro m h
  unfold R5WRebase.paintAt R5WRebase.limit
  rw [address_eq R l] at h ⊢
  exact ⟨(tape.body m h).1,support _ (tape.body m h).2⟩

theorem back {r h : Num V} (same : ∀ a < r, get R t a = get R s a)
    (edge : Reply R (get R s r) p) (other : Reply R (get R t h) p) (lt : p < r)
    (a : R5WHistory.Old R t h h k) : k < r ∧ R5WHistory.Old R s r r k := by
  obtain ⟨d,_,e,path⟩ := a
  rw [rep_iff] at e
  obtain rfl := reply_unique R other e
  refine ⟨(via_le R path).trans_lt lt,p,lt,(rep_iff R).mpr edge,?_⟩
  intro q defq init step
  refine path (fun j => j < r → q j) ((R.M.idFn.lt (R.M.K r)).imp defq) (fun _ => init) ?_ lt
  intro a _ b l w t g
  rw [rep_iff,same _ g] at w
  exact step a g b l ((rep_iff R).mpr w) (t (l.trans g))

theorem inherit_script (film : Tapes R X.d) (pick : pick₀ x) (l : Load R H₀ x z f)
    (hk : k < len R (head R z)) (loc' : loc R w = site R (R5WLetterRows.height R z k) (R.S (phys R z)) j)
    (hj : j < len R (R5WLetterRows.height R z k)) (e : Reply R (head R w) p)
    (inh : Inherit R H₀ x (numeral H₀ p) (numeral H₀ w) y) (a : O H₀) :
    Transfer R H₀ x a y (loc R w) ∧ ∀ h b, Script R H₀ y (cursor X y) h (R.S b) := by
  obtain ⟨u,path,r,place',resp,copy⟩ := inh
  have picked := prefix_picked ma ph run₀ pick path
  have live := R5WChanges.present run₀ picked
  obtain ⟨_,_,_,child⟩ := readLive ma ph live
  obtain ⟨v,q,_,step,ld,_⟩ := R5WFreeze.Child.read R child
  obtain rfl := (R5WTerminal.place ld).mp place'
  obtain rfl : p = phys R v := reply_unique R ((test_num (P := fun a i => Reply R (head R a) i)).mp resp) step.2.2.2.2
  obtain ⟨le,same,_⟩ := along_place ma ph run₀ X.src X.pool pick path ld l R.zero
  have earlier : phys R q ≤ phys R z := by
    change add R (base R q) _ ≤ _
    rw [same.2];exact (R5WBlocks.shift_strict R _).monotone le
  have layer : base R w = R.S (phys R z) := by rw [R5WBranches.base,loc',R5WPool.bottom,site,R.left_pair,R.right_pair]
  have word' : word R w = R5WLetterRows.height R z k := by rw [R5WBranches.word,loc',R5WPool.layer,site,R.left_pair,R.left_pair]
  have bound : col R w < len R (word R w) := by rw [word',col,loc',site,R.right_pair];exact hj
  have gt : phys R z < base R w := by rw [layer];exact (R5WBlocks.lt_next R).mpr le_rfl
  have ly := load_copy ld copy ((earlier.trans_lt gt).trans_le (base_le R _ _))
    (fun _ h => reply_unique R step.2.2.2.2 h ▸ e)
  obtain ⟨m,slot⟩ := zero_slot ma ph run₀ picked
  refine ⟨⟨by rw [address_eq R ly],by rw [address_eq R ly];exact bound,
    ⟨_,(Load.slot R ly).mpr ((Load.slot R ld).mp slot)⟩,
    fun _ _ b => .inl (prefix_slot ma ph run₀ pick path ((Load.slot R ld).mpr ((Load.slot R ly).mp b)))⟩,?_⟩
  intro h b
  obtain ⟨u0,i,s,ls,att⟩ := R5WChanges.layer_of ma ph run₀ X.src X.pool (R5WChanges.present run₀ pick) l
  have lo : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ u0
  have row : get R s (phys R z) = head R z := att.2.2 _ u0
  have inspect := X.src.inspect i
  have read := X.src.simple i
  obtain ⟨t,ls',at'⟩ := inspect.child ls lo (base_le R _ _) (k := k) (by rw [row];exact hk)
  rw [row] at at'
  rw [← layer] at ls' at'
  change Attached R s (base R w) (R5WLetterRows.height R z k) t at at'
  have atW : Attached R t (base R w) (word R w) t := by
    rw [word'];exact ⟨at'.1,fun _ _ => rfl,at'.2.2⟩
  have high : phys R w < len R t := by rw [atW.1];exact R5WBlocks.shift_strict R _ bound
  have line : get R t (phys R w) = head R w := atW.2.2 _ bound
  have qi : col R q < len R (word R q) := by rw [same.1];exact le.trans_lt u0
  have atQ : Attached R s (base R q) (word R q) s := by rw [same.1,same.2];exact att
  have lq : Listed R (X.d i) (base R q) s := by rw [same.2];exact ls
  have low := earlier.trans_lt lo
  have before : get R s (phys R q) = head R q := atQ.2.2 _ qi
  refine copy_script X ly e bound ls' atW (film i t w ls' atW bound _ e h b) ?_
  intro d dd old
  have ok := ((inspect.layer ls').2 _ high (base_le R _ _)).1
  obtain ⟨lt,hist⟩ := back (r := phys R q) (s := s) (t := t)
    (fun _ a => at'.2.1 _ (a.trans (earlier.trans_lt gt))) (by rw [before];exact step.2.2.2.2)
    (by rw [line];exact e) (Step.lt R step) ((old_iff (read.simple ls' high) ok le_rfl dd).mp old)
  have chk := ((inspect.layer lq).2 _ low (base_le R _ _)).1
  have simple := read.simple lq low
  obtain ⟨b,slot'⟩ := R5WKeys.lower_log ma ph run₀ X.src X.pool live ld atQ.2.2 simple chk.2.1 lt
    ((old_iff simple chk le_rfl lt).mpr hist)
  exact ⟨b,(Load.slot R ly).mpr ((Load.slot R ld).mp slot')⟩
end
end R5WLetterOrder
