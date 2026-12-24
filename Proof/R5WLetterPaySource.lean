import R5WLetterPayPath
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

theorem source (pick : pick₀ x) (l : Load R H₀ x z f) :
    ∃ i t a, X.u i = numeral H₀ t ∧ Anchor R t z ∧ R.left z = X.d a := by
  obtain ⟨i,t,e,h⟩ := anchor match₀ ph₀ run₀ X.src X.pool pick l
  obtain ⟨⟨a,r,_⟩,rt⟩ := rooted X.src X.pool e
  have orig := (rt.move _ h.2.1).1
  rw [h.2.2.1] at orig
  exact ⟨i,t,a,e,h,orig.trans r⟩

theorem limit (pick : pick₀ x) (l : Load R H₀ x z f) : len R (R.left z) ≤ R.left z := by
  obtain ⟨_,_,a,_,_,e⟩ := source X pick l
  rw [e]; exact ((X.src.marked a).2.1.1 _ le_rfl).1

theorem closed_tag {w} (ip : InPool R X.d w) : (Z₀).name (numeral H₀ w) = ⊥ := by
  have rt := X.src.atRoot R ip
  obtain ⟨a,e,_⟩ := ip
  apply last_label R
  intro q g load
  rcases load.2 with ⟨eq,p,rep,_⟩|⟨_,_,bad⟩
  · obtain rfl := OldInduction.old_inj H₀ eq
    exact (none_of_closed R (X.src.marked a).2.1.1 (rt.bound.trans_eq e) rt.closed _ rep).elim
  exact (pack_ne bad).elim

theorem closed_member (pick : pick₀ x) (l : Load R H₀ x z f) (a : Frame R z k v)
    (c : R5WBlocks.Closed R (height R z k) j) :
    let r := numeral H₀ (child R z v j)
    (Z₀).name r = ⊥ ∧ (T₀).member r := by
  obtain ⟨_,_,b,_,_,e⟩ := source X pick l
  have ip : InPool R X.d (child R z v j) :=
    ⟨b,by rw [child,R5WLetterRows.inside,R.left_pair,e],occurs R a c⟩
  exact ⟨closed_tag X ip,(inPool_iff H₀ R X.d _).mp ip⟩

/-- 与所有登记名、所有签发母无关，保留这个地址就不能成为原首表成员。 -/
theorem no_member (l : Load R H₀ y w f) (e : Reply R (head R w) p) (lt : p < base R w) :
    ¬ (Z₀).member y := by
  rintro ⟨_,_,_,c⟩
  obtain ⟨q,b,_,st,li,_⟩ := Child.read R c
  obtain rfl := (Load.unique R li l).1
  exact no_step R e lt q st

/-- 子层早于属主的回复确实在属主的冻结日志中。 -/
theorem old_slot (pick : pick₀ x) (l : Load R H₀ x z f) (hk : k < len R (head R z))
    (hj : j < len R (height R z k)) (e : Reply R (get R (height R z k) j) p)
    (lt : p < phys R z) : Has R H₀ x p := by
  have live := R5WChanges.present run₀ pick
  obtain ⟨c,a,s,ls,att⟩ := R5WChanges.layer_of match₀ ph₀ run₀ X.src X.pool live l
  have bound : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ c
  have row : get R s (phys R z) = head R z := att.2.2 _ c
  have inspect := X.src.inspect a
  have read := X.src.simple a
  obtain ⟨t,ls',at'⟩ := inspect.child ls bound (base_le R _ _) (k := k) (by rw [row];exact hk)
  rw [row] at at'
  let r := add R (R.S (phys R z)) j
  have high : r < len R t := by rw [at'.1];exact R5WBlocks.shift_strict R _ hj
  have lo : R.S (phys R z) ≤ r := base_le R _ _
  have loc : get R t r = get R (height R z k) j := at'.2.2 _ hj
  have par : ∃ q, Parent R (get R t r) q p := by
    rw [loc];exact e.elim (fun h => ⟨_,h.2⟩) (fun h => ⟨_,h.2⟩)
  obtain ⟨q,h⟩ := par
  obtain ⟨_,law⟩ := inspect.laws read ls' high lo h.1
  obtain rfl := first_eq R law.parent h
  have old := law.support _ ((R5WBlocks.next R).mp lo) (inspect.owner read ls' high lo) lt
  have prior := restrict_old R (s := s) (fun i u => at'.2.1 _ ((R5WBlocks.lt_next R).mpr u)) old
  have simple := read.simple ls bound
  have ok := ((inspect.layer ls).2 _ bound (base_le R _ _)).1
  exact R5WKeys.lower_log match₀ ph₀ run₀ X.src X.pool live l att.2.2 simple ok.2.1 lt
    ((R5WHistory.old_iff simple ok le_rfl lt).mpr prior)

/-- 按原签发链继承所得的记录能正确读名，也能恢复同名已选来源。
但在附高层重新使用该地址，首切原域必拒绝它。 -/
theorem open_source (pick : pick₀ x) (l : Load R H₀ x z f)
    (layer : base R w = R.S (phys R z)) (e : Reply R (head R w) p)
    (inh : Inherit R H₀ x (numeral H₀ p) (numeral H₀ w) y) :
    ¬ (Z₀).member y ∧ ∃ b t q h, Slot R H₀ x p b ∧ Chain H₀ x t ∧ pick₀ t ∧
      Load R H₀ t q h ∧ Load R H₀ y w h ∧ CopyAt H₀ t (numeral H₀ w) y ∧
      phys R q ≤ phys R z ∧ (Z₀).name t = ↑b ∧ (Z₀).name y = ↑b := by
  obtain ⟨t,path,r,place',reply,copy⟩ := inh
  have picked := prefix_picked match₀ ph₀ run₀ pick path
  obtain ⟨b,s,_,u,q,st,c⟩ := readLive match₀ ph₀ (R5WChanges.present run₀ picked)
  have childT : Child R H₀ b s t := ⟨u,q,st,c⟩
  have load : ∃ h, Load R H₀ t q h ∧ Entry H₀ h (phys R u) b := by
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,a,rfl⟩
    · exact ⟨_,zero_load R st,one_entry.mpr ⟨rfl,rfl⟩⟩
    exact ⟨_,push_load R a st,put_entry.mpr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨h,ld,hit⟩ := load
  obtain rfl := (place ld).mp place'
  obtain rfl : p = phys R u := reply_unique R ((test_num (P := fun a k => Reply R (head R a) k)).mp reply) st.2.2.2.2
  obtain ⟨le,same,_⟩ := along_place match₀ ph₀ run₀ X.src X.pool pick path ld l R.zero
  have earlier : phys R q ≤ phys R z := by
    change add R (base R q) _ ≤ _
    rw [same.2]; exact (R5WBlocks.shift_strict R _).monotone le
  have gt : phys R z < base R w := by rw [layer];exact (R5WBlocks.lt_next R).mpr le_rfl
  have ly := load_copy ld copy ((earlier.trans_lt gt).trans_le (base_le R _ _))
    (fun _ v => reply_unique R st.2.2.2.2 v ▸ e)
  refine ⟨no_member X ly e (((Step.lt R st).trans_le earlier).trans gt),b,t,q,h,
    prefix_slot match₀ ph₀ run₀ pick path ⟨_,_,ld,hit⟩,path,picked,ld,ly,copy,earlier,
    signed match₀ ph₀ _ _ _ childT,?_⟩
  rw [(match₀).first,(match₀).table]
  change label R H₀ y _ = _
  rw [(ph₀).first y _ _ ly _ e,label_iff]
  exact ⟨_,_,ly,_,(start_iff R).mpr e,hit⟩
end
end R5WLetterPay
