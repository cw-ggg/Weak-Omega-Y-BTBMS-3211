import R5HighRootStart
import R5HighBodyIssued

/-! 在原池成员上，签发名本身也记在槽中。只读三层有序对和日志即可校验所有名界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WFreeze
noncomputable section
variable {B : Base} {K : ℕ} {X : Base → Type} {Γ : Ctx X}

def bounded (B : Base) (a : O B.H) (x : Obj B) := zero B.H < a ∧
  ¬∃ (g : Obj B) (z : Num B.V) (r : Obj B) (u : O B.H), pack B.H u r z g = x ∧
    ∃ i b, Entry B.H g i b ∧ ¬b < a

theorem packed_def {u : Arr X Ord} {x r g : Var X} {z : Arr X Number}
    (a : Term Γ (fun B y => ordObj B (u B y))) (p : Term Γ r)
    (i : Term Γ (fun B y => num B (z B y))) (q : Term Γ g) (t : Term Γ x) :
    Def Γ (fun B y => pack B.H (u B y) (r B y) (z B y) (g B y) = x B y) := by
  have d : Def Γ (fun B y => ∃ j k, Graph.Pair (part B.V) j (num B (z B y)) (g B y) ∧
      Graph.Pair (part B.V) k (r B y) j ∧ Graph.Pair (part B.V) (x B y) (ordObj B (u B y)) k) := by
    refine Def.exObj ?_
    intro Y Δ π m _ l
    refine Def.exObj ?_
    intro Z Θ ρ n _ w
    let c := m.trans n
    exact (Def.pair (n l) (c i) (c q)).and ((Def.pair w (c p) (n l)).and (Def.pair (c t) (c a) w))
  refine d.congr fun B y => ?_
  simp only [← NameCode.pair_eq (H:=B.H),R5WFreeze.pack,ordObj]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩; exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem bounded_def {u : Arr X Ord} {x : Var X}
    (a : Term Γ (fun B y => ordObj B (u B y))) (t : Term Γ x) :
    Def Γ (fun B y => bounded B (u B y) (x B y)) := by
  refine ((zero_graph _).mem a.graph).and (Def.neg (Def.exObj ?_))
  intro Y Δ π m _ l
  refine Def.exNum ?_
  intro Z Θ ρ n z i
  refine Def.exObj ?_
  intro W Λ σ f _ p
  refine Def.exOrd ?_
  intro S Ξ τ h b d
  let c := f.trans h
  let e := n.trans c
  let v := m.trans e
  refine (packed_def (u:=b) (z:=fun B y => z B (σ B (τ B y))) d (h p) (c i) (e l) (v t)).and
    (Def.exNum ?_)
  intro A Ω φ w _ j
  refine Def.exOrd ?_
  intro C Ψ μ k _ s
  exact (Def.entry ((w.trans k) (e l)) (k j) s).and (Def.mem s ((w.trans k) (v a))).neg

theorem guard_def : Def (Set.range slot) (fun B v =>
    ∃ a, ordObj B a = v 0 ∧ bounded B a (v 1)) := by
  refine Def.exOrd ?_
  intro Y Δ π m a h
  exact (Def.eq h (m (slot_term 0))).and (bounded_def (u:=a) h (m (slot_term 1)))

def guard : Code K 1 := (pureCode K 1 guard_def).choose

theorem guard_eval (J : Oracle K 1 B) (v : Env B) (a : O B.H) (x : Obj B) :
    guard.eval J (Hist.cons (ordObj B a) (Hist.cons x v)) ↔ bounded B a x := by
  rw [guard,(pureCode K 1 guard_def).choose_spec]
  simp only [Hist.cons,ordObj,(obj_inj B.H).eq_iff,exists_eq_left]

variable {L : Type} [LinearOrder L] [LinearOrder (Num B.V)] [Zero (Num B.V)]
  {R : RawModel (Tests B.V)} {m : ℕ} {D : R5WCode.Decoder m} {d : Num B.V → Num B.V}
  {A : Raw (Tests B.V)} (Y : Request R B.H D d A) (k : Keys B.V L)

theorem slots_iff {x : Obj B} {a : O B.H} (mem : (Y.raw k).member x) :
    bounded B a x ↔ (Y.slice k).short a x := by
  obtain ⟨u,r,_,child⟩ := mem
  obtain ⟨z,y,g,_,load,stamp,_⟩ := R5WCrossStep.Child.read R child
  have slotU : Slot R B.H x (phys R z) u := ⟨_,_,load,stamp⟩
  constructor
  · rintro ⟨pos,none⟩
    have small (i b) (p : Slot R B.H x i b) : b < a := by
      have e := (Load.slot R load).mp p
      rcases load.2 with ⟨_,j,_,rfl⟩|⟨v,t,q⟩
      · exact (one_entry.mp e).2.symm ▸ pos
      exact of_not_not fun h => none ⟨_,_,_,_,q,i,b,e,h⟩
    refine ⟨?_,small⟩
    rw [Y.signed k child]
    exact WithBot.coe_lt_coe.mpr (small _ _ slotU)
  rintro ⟨_,small⟩
  refine ⟨(HeadClock.zero_le B.H u).trans_lt (small _ _ slotU),?_⟩
  rintro ⟨f,w,s,t,eq,i,b,e,ne⟩
  rcases load.2 with ⟨h,_⟩|⟨v,p,q⟩
  · exact pack_ne (eq.trans h)
  obtain rfl := (pack_unique (eq.trans q.symm)).2.2.2
  exact ne (small i b ⟨_,_,load,e⟩)

end
end R5HighRoot
