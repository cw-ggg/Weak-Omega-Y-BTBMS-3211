import R5ZStableManyBTStore
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 从实地址逐槽检查第四项。栈公用，询问严格早于首欠，仅查非保护高额。 -/
def ActualFourth (E : Forest) : Prop := ∀ o A b, StackAt E o A → E.colAt o = some b →
  Public (A ++ [b]) A.length → ∀ (y : ColAddr) S c i, StackAt E y S → E.colAt y = some c →
  y.resolve 0 A.length = some o → ReturnAt A.length b S c i → Ordinary A.length b (due (priceRow S.length c) i) →
  Phys.body E y ≤ shift A.length (S.length-A.length) (Phys.body E o)

theorem fourth_at (old : ActualFourth E) (st : StackAt E o A) (get : E.colAt o = some b) :
    FourthRows A (b::(Phys.body E o).cols) := by
  rw [fourths_cons,unpack]
  constructor
  · intro pub B c H i v e u
    obtain ⟨y,t,g,r,l⟩ := actual_place st get (List.prefix_refl _) v
    exact l.trans (old _ _ _ st get pub _ _ _ _ t g r e u)
  intro P a T e pub B c H i v t k
  obtain ⟨W,r⟩ := show (Phys.body E o).cols <+: follow E o from List.takeWhile_prefix _
  rw [e,List.append_assoc,List.cons_append] at r
  obtain ⟨y,h,g,_,u⟩ := follow_full st get r.symm
  have m : (forest T).cols <+: follow E y := ⟨W,u.symm⟩
  obtain ⟨j,t0,g0,r0,le⟩ := actual_follow h g m v
  obtain ⟨_,_,v0⟩ := v
  apply trim_low W v0.short.le
  have z : Phys.body E y ≤ forest (T ++ W) := by
    apply forest_prefix;rw [← u];exact List.takeWhile_prefix _
  exact le.trans ((old _ _ _ h g pub _ _ _ _ t0 g0 r0 t k).trans (shift_le_shift_D3 _ _ z))

theorem native_fourth (std : IsStd E) : ActualFourth E := by
  intro _ _ _ _ _ _ _ _ _ _ t g r e _
  exact (exits std t g r e.1).le

/-- 单根升序的实表入口，不以成功日志、逐笔检查或新段的历史作前提。 -/
theorem history_at (path : Roads E) (sib : SameFather E) (last : LastB E)
    (top : TopTwo E) (ends : Ends E) (old : ActualFourth E) (st : StackAt E o A) (get : E.colAt o = some b)
    (pub : Public (A ++ [b]) A.length) (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    let D := Phys.body E o
    InitialAt A b D ∧ ∃! L, execute A b D = some L ∧ Finished A b D L ∧
      ∀ t ∈ L, Settled A b D L t ∧ FourthRows (A ++ [b]) t.new.cols ∧ Low A.length t := by
  obtain ⟨init,L,r,f⟩ := entrance path sib last top ends st get pub surface
  have p := HistLocal.physical init.1 init.2.1 init.2.2.1 (store_at path sib last st get) r
  have k := fourth_at old st get
  have h := init.1.host
  refine ⟨init,L,⟨r,f,fun _ m => ⟨fourth_run h p r k _ m,?_,(p.each _ m).2.2.2.1⟩⟩,
    fun _ y => Option.some.inj (y.1.symm.trans r)⟩
  exact (all_fourths h p r (fourths_cons.mp k).2 _ m).2
end R5ZStableManyBT
