import R5ZFeeContract
/-! 私片和非纯私价两向有序。普通尾的单位由同一右加消去。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [OrderBot β]
    {a : Heavy γ β ν} {s : Material γ β ν} {K L : Packet γ β ν}

theorem legal.good (k : legal a) : goodPrice (wrap a) := by
  have e : ∀ t ∈ head a :: rest a, (ofLex t).1 ≤ (ofLex (head a)).1 := by
    intro t y
    have w : t ≤ head a := (List.mem_cons.mp y).elim Eq.le (fun v => Desc.le k v)
    exact (Prod.Lex.le_iff.mp w).elim le_of_lt (fun b => b.1.le)
  simp only [goodPrice,wrap,Private.bill,ofLex_toLex]
  split
  · exact ⟨Desc.tail k,fun _ v => e _ (List.mem_cons_of_mem _ v)⟩
  exact ⟨k,e⟩

theorem legal.restore (k : legal a) : restoreHeavy (wrap a) = a := by
  have h := (restore_spec (wrap a)).1.trans (unbill k)
  obtain ⟨u,v⟩ := List.cons.inj h
  have e := congrArg (fun b : Billed γ β ν => (ofLex b).2) (restore_spec (wrap a)).2
  exact ofLex.injective (Prod.ext u (ofLex.injective (Prod.ext v e)))

variable [LinearOrder ν] [OrderBot ν]

structure OrderedPrice (s : Material γ β ν) : Prop where
  legal : Legal s
  heavy : Desc (ofLex s).1
  light : Desc (ofLex s).2

theorem Legal.recover (k : Legal s) : contractPrice (bill s) = s := by
  have e : ((ofLex s).1.map wrap).map restoreHeavy = (ofLex s).1 := by
    rw [List.map_map];exact map_self (fun _ v => (k _ v).restore)
  simp only [contractPrice,bill,ofLex_toLex,e,List.map_eq_nil_iff]
  split
  · rw [debit_credit];rfl
  rfl

theorem OrderedPrice.sound (p : OrderedPrice s) : SoundPrice (bill s) := by
  refine ⟨bill_pos _,?_,?_,?_⟩
  · change Desc ((ofLex s).1.map wrap)
    rw [Desc,List.pairwise_map]
    refine p.heavy.imp_of_mem ?_
    intro a b _ w r
    exact (show b ≤ a from r).eq_or_lt.elim (fun e => (congrArg wrap e).le) (fun l => (wrap_lt (p.legal _ w) l).le)
  · intro a u;obtain ⟨b,v,rfl⟩ := List.mem_map.mp u;exact (p.legal b v).good
  rw [bill,ofLex_toLex];split
  · exact credit_desc (by simp [Desc]) p.light
  exact p.light

theorem SoundPrice.order (k : SoundPrice K) : OrderedPrice (contractPrice K) :=
  ⟨k.legal,k.sorted.1,k.sorted.2⟩

theorem SoundPrice.compare (k : SoundPrice K) (l : SoundPrice L) : contractPrice K < contractPrice L ↔ K < L := by
  constructor
  · intro v;have u := bill_strict k.legal v;rwa [k.pay,l.pay] at u
  intro v
  by_contra! n
  rcases n.eq_or_lt with t|t
  · have u := congrArg bill t;rw [k.pay,l.pay] at u;exact v.ne u.symm
  have u := bill_strict l.legal t
  rw [k.pay,l.pay] at u;exact v.asymm u
end
end R5Z.Fee.Pieces
