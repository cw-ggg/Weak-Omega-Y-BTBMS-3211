import R5ZFrontFreshThree

/-! 实际写包的高、低、同胞三支。允许空付款，允许出现未删的双裸主列。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontFresh
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5ZFrontBTReturn (FlatFee PaidRows Prepared TreeB pack_flat stacked pruned)
open R5ZFrontBTWindow (height)
open R5ZRaisedBT (twice)
open R5ZStableInflate (Charges)
open R5ZSelfPacketBT (seed)
open R5ZFullTowerPacket (StackRun pack)
variable {z u p n : ℕ} {a b c : Column} {F H J : Forest} {P R T : Stack}
  {path : List ℕ} {ts : List TreeB} {r : Charges}

theorem front_bound (z n : ℕ) (u : ∀ a T, R = a::T → tokens a < tokens (twice z)) :
    forest (List.replicate n (twice z) ++ R) < height z (n+1) := by
  induction n with
  | zero =>
    cases R with
    | nil => rfl
    | cons a T => exact (board_lt _ _).mpr (List.Lex.rel (u a T rfl))
  | succ n ih =>
    rw [height,List.replicate_succ,List.cons_append,List.replicate_succ,board_lt]
    exact List.Lex.cons ((board_lt _ _).mp ih)

theorem flat (f : FlatFee (z+1) F) : Capped z F := by
  obtain ⟨n,U,v,rfl⟩ := f
  refine ⟨n+1,(front_bound (R:=U) z n ?_).le⟩
  intro a T e
  rcases v with rfl|rfl
  · contradiction
  cases e;exact List.Lex.cons List.Lex.nil

theorem paid (f : PaidRows FlatFee z R) : Table z R := by
  intro P a T e p H m
  by_cases h : H = Tree.empty
  · subst H;exact bare _
  exact flat ((f _ _ _ e).2 _ _ m h)

theorem seed_prices (z u p : ℕ) : Prices z (seed u p) := by
  intro i H m
  simp [R5ZSelfPacketBT.seed] at m
  rcases m with m|m <;> rw [m.2] <;> exact bare _

theorem stack_prices (run : StackRun a b c) (s : Prices z a) (h : Prices z b) : Prices z c := by
  intro i H m
  exact (List.mem_append.mp ((stacked run).1 m)).elim (s _ _) (h _ _)

theorem packed (pay : r.mapM (pack z path) = some b) : Prices z b := by
  intro p F m
  obtain ⟨l,s⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp pay)
  obtain ⟨i,k,g⟩ := List.mem_iff_getElem.mp m
  have h := pack_flat (s i (by omega) k)
  rw [List.get_eq_getElem,g] at h;exact flat h

theorem writes (w : R5ZSelfPacketBT.Writes z u path ts R) : Table z R := by
  induction w with
  | nil => exact .nil _
  | node _ fee stack _ _ _ hi lo rest =>
    exact table_cons.mpr ⟨stack_prices stack (seed_prices _ _ _) (packed fee),
      table_append.mpr ⟨table_append.mpr ⟨hi,lo⟩,rest⟩⟩

theorem written (w : R5ZSelfPacketBT.writeBT n ts = some J) : Table 1 J.cols.tail := by
  obtain ⟨⟨_,rfl,g⟩,_⟩ := R5ZSelfPacketBT.writeBT_spec.mp w
  exact writes g

theorem write_test (d : Prepared H J) (w : R5ZSelfPacketBT.writeBT n ts = some J) :
    R5ZFrontBTWindow.test H = true := prepared_test d (written w)

theorem crown_prices (pay : R5ZStableCrownBT.PutFees z path a r c) (s : Prices z a) : Prices z c := by
  induction pay with
  | nil => exact s
  | cons fee prune _ ih =>
    apply ih
    intro p F m
    rcases List.mem_append.mp m with m|m
    · exact s _ _ (pruned prune m)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    obtain ⟨_,ts,_,_,g⟩ := fee
    exact ⟨_,g.le⟩

theorem crown_writes (w : R5ZStableCrownBT.Writes z u path ts R) : Table z R := by
  induction w with
  | nil => exact .nil _
  | node _ fee _ _ _ hi lo rest =>
    exact table_cons.mpr ⟨crown_prices fee (seed_prices _ _ _),
      table_append.mpr ⟨table_append.mpr ⟨hi,lo⟩,rest⟩⟩

theorem crown_test (d : Prepared H J) (w : R5ZStableCrownBT.WriteBT ts J) :
    R5ZFrontBTWindow.test H = true := prepared_test d (crown_writes w.2)

theorem domain_test (d : Prepared H J) (w : R5ZStableCrownBT.PacketDomain J) :
    R5ZFrontBTWindow.test H = true := prepared_test d (paid (R5ZFrontBTReturn.domain_rows w))

theorem read_test (d : Prepared H J) (w : R5ZSelfPacketBT.readBT J = some ts) :
    R5ZFrontBTWindow.test H = true := prepared_test d (paid (R5ZFrontBTReturn.read_rows w))

theorem form_flat (f : FlatFee (z+1) F) : Formed F := by
  obtain ⟨n,U,v,rfl⟩ := f
  apply form_append.mpr
  constructor
  · refine .node ?_ ?_
    · intro a m;rw [(List.mem_replicate.mp m).2];simp [HistStart.Bare.bar]
    intro a m e k
    rw [(List.mem_replicate.mp m).2] at k
    rw [(List.mem_replicate.mp k).2];exact Protect.empty_formed
  rcases v with rfl|rfl
  · exact Protect.empty_formed
  exact Protect.formed_cons (by simp [HistStart.Bare.bar])
    (by intro e m;rw [(List.mem_replicate.mp m).2];exact Protect.empty_formed) Protect.empty_formed

theorem form_packed (pay : r.mapM (pack z path) = some b) : ∀ e ∈ b, Formed e.2 := by
  intro e m
  obtain ⟨l,s⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp pay)
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  exact form_flat (pack_flat (s i (by omega) k))

theorem form_writes (w : R5ZSelfPacketBT.Writes z u path ts R) : Formed (forest R) := by
  induction w with
  | nil => exact Protect.empty_formed
  | node _ fee stack _ _ _ hi lo rest =>
    refine Protect.formed_cons ?_ ?_ (form_append.mpr ⟨form_append.mpr ⟨hi,lo⟩,rest⟩)
    · rintro rfl
      have e := (stacked stack).2 (by simp)
      simp [R5ZSelfPacketBT.seed] at e
    intro e m
    rcases List.mem_append.mp ((stacked stack).1 m) with v|v
    · simp [R5ZSelfPacketBT.seed] at v
      rcases v with rfl|rfl <;> exact Protect.empty_formed
    exact form_packed fee e v

theorem form_written (w : R5ZSelfPacketBT.writeBT n ts = some J) : Formed (forest J.cols.tail) := by
  obtain ⟨⟨_,rfl,g⟩,_⟩ := R5ZSelfPacketBT.writeBT_spec.mp w
  exact form_writes g

theorem actual (w : R5ZSelfPacketBT.writeBT n ts = some J)
    (d : R5ZStableProtectBT.Deflate J (R5ZStableBT.decodeHead H)) : R5ZFrontBTWindow.test H = true :=
  test_of_table (deflate d (form_written w) (written w))


theorem form_put (pay : R5ZStableCrownBT.PutFees z path a r c)
    (s : a ≠ []) (f : ∀ e ∈ a, Formed e.2) : c ≠ [] ∧ ∀ e ∈ c, Formed e.2 := by
  induction pay with
  | nil => exact ⟨s,f⟩
  | cons fee prune _ ih =>
    apply ih (by simp)
    intro e m
    rcases List.mem_append.mp m with m|m
    · exact f _ (pruned prune m)
    rw [List.mem_singleton.mp m]
    obtain ⟨_,_,_,_,g⟩ := fee
    exact form_flat (z:=z) ⟨_,[],.inl rfl,by rw [List.append_nil];exact g⟩

theorem form_crown (w : R5ZStableCrownBT.Writes z u path ts R) : Formed (forest R) := by
  induction w with
  | nil => exact Protect.empty_formed
  | node _ fee _ _ _ hi lo rest =>
    obtain ⟨ne,a⟩ := form_put fee (by simp) (by simp [Protect.empty_formed])
    exact Protect.formed_cons ne a (form_append.mpr ⟨form_append.mpr ⟨hi,lo⟩,rest⟩)

theorem actual_crown (w : R5ZStableCrownBT.WriteBT ts J)
    (d : R5ZStableProtectBT.Deflate J (R5ZStableBT.decodeHead H)) : R5ZFrontBTWindow.test H = true :=
  test_of_table (deflate d (form_crown w.2) (crown_writes w.2))

theorem actual_domain (w : R5ZStableCrownBT.PacketDomain J)
    (d : R5ZStableProtectBT.Deflate J (R5ZStableBT.decodeHead H)) : R5ZFrontBTWindow.test H = true := by
  obtain ⟨_,⟨_,k⟩,_⟩ := R5ZStableCrownBT.packet_domain.mp w
  exact actual_crown ((k _).mpr rfl) d

end R5ZFrontFresh
