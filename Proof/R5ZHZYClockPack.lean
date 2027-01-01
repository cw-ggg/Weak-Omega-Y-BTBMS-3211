import R5ZHZYClockSample
/-! 一张旧秩图同时读出所有模型内自然数行、所有列的秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYClock
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5WChoose R5ZHZYCore
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}

def pos (q : O H) (n : Num V) (x : O H) (h : x ≤ q) :=
  HeadClock.pack H (next H q) (HeadClock.cast H n) x ((lt_next_iff H _ _).mpr h)

theorem pos_lt {q x y : O H} {n m : Num V} {a : x ≤ q} {b : y ≤ q}
    (l : letI := numOrder H; n < m ∨ n = m ∧ x < y) : pos q n x a < pos q m y b :=
  pack_lt H _ _ (l.imp (fun h => h) fun t => ⟨congrArg (HeadClock.cast H) t.1,t.2⟩)

def Matrix (q : O H) (g : Old V) := ∀ (n : Num V) x (l : x ≤ q) t,
  Graph.Pair (part V) t (OldInduction.old H n) (obj H x) → ∀ y,
    Graph.Entry (part V) g t y ↔ obj H (pos q n x l) = y

theorem matrix (q : O H) : ∃ g, Matrix q g := by
  have bound := (zero_le H q).trans_lt (lt_next H q)
  obtain ⟨w,p⟩ := strip H (next H q) (omega H) (zero H) bound
  have pairs := p.pairs H
  obtain ⟨r,e⟩ := PairLex.edges H.model w
  have m := PairLex.minima H.model pairs e
  obtain ⟨g,v⟩ := SetRank.graph H.model m
  refine ⟨g,fun n x l t h y => (v _ _).trans ?_⟩
  have a := (lt_next_iff H _ _).mpr l
  have b := num_lt_omega H n
  obtain ⟨s,z,sz⟩ := (stripSize H (next H q) (HeadClock.cast H n) x a).choose_spec
  have h' : Graph.Pair (part V) t (obj H (HeadClock.cast H n)) (obj H x) := h
  have seg : PairLex.Segment (part V) s w t := by
    refine ⟨(p t).mpr ⟨_,_,h',a,.inl b⟩,fun u => ?_⟩
    rw [z u,p u]
    constructor
    · rintro ⟨i,j,r,hj,k⟩
      refine ⟨⟨i,j,r,hj,.inl ?_⟩,(PairLex.lt r h').mpr ?_⟩
      · exact k.elim (fun t => t.trans b) fun t => t.1.trans_lt b
      rw [PairLex.Before,← lt_iff,(obj_inj H).eq_iff,← lt_iff]
      exact k
    rintro ⟨⟨i,j,r,hj,_⟩,k⟩
    rw [PairLex.lt r h',PairLex.Before,← lt_iff,(obj_inj H).eq_iff,← lt_iff] at k
    exact ⟨i,j,r,hj,k⟩
  have val : SetRank.Value (part V) w r t (obj H (pos q n x l)) := seg.value H.model pairs e sz
  exact ⟨SetRank.unique H.model m val,fun eq => eq ▸ val⟩
namespace Matrix
variable {q : O H} {g : Old V} (u : Matrix q g)
include u

theorem read {n : X → Num V} {x y : X → O H} (a : Term Γ (nat ∘ n))
    (b : Term Γ (mark ∘ x)) (c : Term Γ (mark ∘ y)) :
    Def V Γ (fun z => ∃ h, pos q (n z) (x z) h = y z) := by
  have d : Def V Γ (fun z => x z ≤ q ∧ ∃ t,
      Graph.Pair (part V) t (OldInduction.old H (n z)) (obj H (x z)) ∧
      Graph.Entry (part V) g t (obj H (y z))) := by
    refine (le_mark (x:=x) (y:=fun _ => q) b (Term.const _)).and (exOld H ?_)
    intro Y Δ π m t r
    exact (pair_old_def (H:=H) (z:=t) (x:=OldInduction.old H ∘ n ∘ π) (y:=obj H ∘ x ∘ π)
      r (m.term a) (m.term b)).and (entry_old_def (H:=H) (z:=fun _ => g) (x:=t)
        (y:=obj H ∘ y ∘ π) (Term.const _) r (m.term c))
  refine d.congr fun z => ⟨?_,?_⟩
  · rintro ⟨h,t,r,e⟩
    exact ⟨h,obj_inj H ((u _ _ h t r _).mp e)⟩
  rintro ⟨h,r⟩
  obtain ⟨t,p⟩ := Image.pair H.model (OldInduction.old H (n z)) (obj H (x z))
  exact ⟨h,t,p,(u _ _ h t p _).mpr (congrArg (obj H) r)⟩

open R5ZHZYTrace (Tab Expressed spread)

theorem expressed {r : ℕ} (i : Fin r) (B : Tab H r) :
    Expressed B (fun x => ∃ n, address i (pos q n q le_rfl) = x) := by
  let v : R5HighFuse.Vec V 2 := fun j => if j = 0 then g else obj H q
  let s : Old V → R5HighFuse.Vec V 3 := fun x => Fin.cons x v
  have x : Var s id := ⟨0,fun _ => rfl⟩
  have a : Var s (fun _ => g) := ⟨1,fun _ => rfl⟩
  have b : Var s (fun _ => obj H q) := ⟨2,fun _ => rfl⟩
  let o := OldInduction.old H
  have j := Var.last s o
  have t := Var.here (extend s o)
  have y := Var.here (push (extend s o))
  have p : Rep s (fun _ => spread B) (fun z => ∃ n t y, Graph.Pair (part V) t (o n) (obj H q) ∧
      Graph.Entry (part V) g t y ∧ key H i.val y = z) :=
    Rep.over (Rep.numbers H) (Rep.ex (Rep.ex ((Rep.pair t.up j.up.up (b.lift o).up.up).and
      ((Rep.entry (a.lift o).up.up t.up y).and (Rep.keyEq H i.val y (x.lift o).up.up)))))
  obtain ⟨f,h⟩ := p
  refine ⟨2,f,v,fun z => (h z).trans (exists_congr fun n => ⟨?_,?_⟩)⟩
  · rintro ⟨w,c,l,r,e⟩
    obtain rfl := (u n q le_rfl w l c).mp r
    exact e
  intro e
  obtain ⟨w,l⟩ := Image.pair H.model (o n) (obj H q)
  exact ⟨_,_,l,(u n q le_rfl w l _).mpr rfl,e⟩
end Matrix

/-- 末列名全落在一个旧纤维内。常真规则的取迹给出真正的旧集。 -/
theorem anchor_set {M : Bare.Ground V} {r : ℕ} (q : O M.toHeadData) (i : Fin r) :
    ∃ u : Old V, ∀ y, Mem (part V) y u ↔ ∃ n, address i (pos q n q le_rfl) = y := by
  let H := M.toHeadData
  let T : R5ZHZYTrace.Tab H r := fun _ _ _ => True
  let f : R5ZHZYTrace.Rules r := fun _ => .eq 0 0
  have read : R5ZHZYTrace.Readable T := by
    intro Y Δ j x y a b
    exact Def.constProp H.height True
  have solve : R5ZHZYTrace.Solves f (obj H q) T := fun _ _ _ => iff_of_true trivial rfl
  have run := R5ZHZYTrace.ground M read solve
  let limit := HeadClock.pack H (next H q) (omega H) q (lt_next H q)
  obtain ⟨s,w⟩ := TestGraphs.fiber H.model (obj H (digit H i.val)) (obj H limit)
  obtain ⟨g,t⟩ := matrix q
  obtain ⟨u,e⟩ := run.trace (t.expressed i T) s
  refine ⟨u,fun y => (e y).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨n,rfl⟩
  have l : pos q n q le_rfl < limit := pack_lt H _ _ (.inl (num_lt_omega H n))
  exact (w _).mpr ⟨_,(lt_iff H _ _).mp l,NameCode.pair_spec H _ _⟩
end
end R5ZHZYClock
