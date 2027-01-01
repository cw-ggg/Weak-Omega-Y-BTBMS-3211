import R5ZSiteSweepBook
import R5ZStableBTSelf

/-! 普通侧以实际扫描片增补名册。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries BTBMS R5ZFan R5ZSupportBT R5ZZoneBTRun R5ZRaisedBT
open LiftRun (bRun)
open R5ZTreeBT (book raiseHead)
variable {d h y : Forest} {b : Book} {w : List Forest}

theorem charge_up {l : Layer} (o : Named.BookOrder Codec.forests B b)
    (g : Charged ⟨[],[]⟩ l y) : Charged b l y := by
  obtain ⟨r,_,a,z,p,v,rfl,k⟩ := g
  obtain ⟨q,t,e⟩ := enlarge p v b
  obtain ⟨u,m,j,_⟩ := Codec.forests_ok.place t le_rfl
  obtain rfl := B.unique (j.trans (e.trans k.symm))
  exact ⟨r,Named.recover Codec.forests_ok q t o.old o.high le_rfl m,_,_,q,t,rfl,j⟩

theorem raised_up (o : Named.BookOrder Codec.forests B b) (v : Supplied d)
    (p : raiseHead d = some y) (q : book d = ⟨[],[]⟩) : Raised b d y := by
  obtain ⟨z,t,a⟩ := raise v
  have eq := Option.some.inj (t.symm.trans p);subst z
  have k := (R5ZRaiseTagsBT.scans a).2
  rw [q] at k
  have g : Paired (Charged b) (lifted d).2 (vals y) :=
    by
      generalize (lifted d).2 = ls at k ⊢
      generalize vals y = xs at k ⊢
      induction k with
      | nil => exact .nil
      | cons j _ ih => exact .cons ⟨charge_up o j.1,j.2⟩ ih
  obtain ⟨z,u,r⟩ := mount o v g
  rw [raiseHead,((recut_iff v).mpr p).2.1,Option.bind_some,u] at t
  cases t;exact r

theorem infoB (v : RealHead d) (e : bRun.raise d = some (b,w)) :
    book d = b ∧ encode d = some w ∧ ∃ y, raiseHead d = some y ∧ Raised b d y ∧ scanLetters y = w := by
  obtain ⟨y,t,a⟩ := raise v.1
  obtain ⟨z,p,_,_,k,i,_⟩ := R5ZRaiseNativeBT.run v
  obtain rfl := Option.some.inj (p.symm.trans t)
  change LiftRun.upB _ = _ at e
  rw [LiftRun.upB,k,Option.map_some] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨rfl,i,_,t,a,rfl⟩

theorem compareB (u : RealHead d) (v : RealHead h) {ds : List Forest}
    (p : bRun.raise d = some (b,w)) (q : bRun.raise h = some (⟨[],[]⟩,ds)) : d < h ↔ w < ds := by
  obtain ⟨_,_,_,_,a,rfl⟩ := infoB u p
  obtain ⟨k,_,_,j,_,rfl⟩ := infoB v q
  have l := raised_up a.order v.1 j k
  exact a.word_order l u v (a.local_iff.mpr (R5ZRaiseNativeBT.interior a u))
    (l.local_iff.mpr (R5ZRaiseNativeBT.interior l v))

theorem invertB (a : Bare bRun Supplied w) : ∃ h, RealHead h ∧ bRun.raise h = some (⟨[],[]⟩,w) := by
  have u : Valid w := by
    apply valid_iff.mpr
    refine ⟨a.1.2,a.1.1,?_⟩
    intro d m x j
    rw [← support_exact] at j
    have t : supportLeaves d = [] := a.2 _ m
    rw [t] at j;contradiction
  have z : R5ZBTZone.atoms (dropBase (joinLetters w)) = [] := by
    obtain ⟨q,s,k⟩ := u.decode
    obtain ⟨x,i⟩ := R5ZPaste.check_iff.mp q
    rw [i] at s k ⊢
    rw [← support_eq]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y j
    have st : x.val.val = fullHead (dropBase x.val.val) := by
      conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(R5ZRaiseImageBT.regular_tail s).1]
      rfl
    have e : vals x.val.val = values (dropBase x.val.val) := by unfold vals;rw [st];rfl
    rw [← e,R5ZRaiseTagsBT.vals_eq _ st,R5ZTreeSB.mem_directory] at j
    obtain ⟨t,l,r⟩ := j
    obtain ⟨d,m,h⟩ := (R5ZRaiseTagsBT.names_iff s).mp l
    rw [k] at m
    have g : supportLeaves d = [] := a.2 d m
    rw [← R5ZTreeSB.dir_names] at g
    exact List.not_mem_nil (g ▸ (R5ZTreeSB.mem_directory.mpr ⟨_,h,r⟩))
  have nil : Table.Valid B.score [] := ⟨.nil,by simp,by simp⟩
  obtain ⟨d,_,v,p,q,_,t,_,_⟩ := R5ZRaiseImageBT.uncompress_head nil u z
  have g : book d = ⟨[],[]⟩ := congrArg₂ Named.Books.mk q p
  refine ⟨d,v,?_⟩
  change LiftRun.upB d = _
  rw [LiftRun.upB,word,t,Option.map_some,u.decode.2.2,Option.map_some,g]

theorem imageB : Image bRun RealHead Supplied where
  read d v := by
    obtain ⟨_,_,_,_,k,i,_⟩ := R5ZRaiseNativeBT.run v
    obtain ⟨j,g,_⟩ := valid_iff.mp (R5ZRaiseNativeBT.valid v k)
    exact ⟨book d,_,show LiftRun.upB _ = _ from by rw [LiftRun.upB,k];rfl,g,j⟩
  invert _ := invertB
  blank d v b w e n := by
    obtain ⟨rfl,_,_,p,_,rfl⟩ := infoB v e
    have j : (book d).old.length + (book d).high.length = 0 := by
      by_contra! i
      obtain ⟨x,m,k⟩ := (R5ZRaiseTagsBT.letters_iff v p).mpr ⟨0,Nat.pos_of_ne_zero i,rfl⟩
      rw [show supportLeaves x = [] from n x m] at k;contradiction
    have o := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right j)
    have l := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_left j)
    refine ⟨congrArg₂ Named.Books.mk l o,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    intro x m;have t := (R5ZRaiseTagsBT.support v.1).mp m;simp [l,o] at t
  compare _ _ u v _ _ _ := compareB u v
  self d v n s w e := by
    obtain ⟨x,p,k⟩ := (R5ZStableBT.self_iff v).mp (R5ZStableBT.stable_iff.mp s)
    have l : lower d = some d :=
      Heads.ordinary_model.law.identity _ v _ (by change ordinary.support d = [] at n;change ∀ x ∈ ordinary.support d, _;rw [n];simp)
    obtain rfl := Option.some.inj (p.symm.trans l)
    exact Option.some.inj ((infoB v e).2.1.symm.trans k)
  down _ v _ _ := LiftRun.lowerBT v
  declines := LiftRun.ordinary
end R5ZSiteSweep
