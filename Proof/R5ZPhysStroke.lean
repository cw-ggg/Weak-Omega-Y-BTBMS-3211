import R5ZPhysAdvance

/-! §5.2 真正末裸。`z` 是插号后本层首列的实际栈号。
    进入最后一笔的内价后，栈止于该笔所在的宿主。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {A D U W : Forest} {P : Stack} {x z e p q : ℕ} {l : Column} {s : List Key}

def lastBit (P : Stack) (l : Column) (p : ℕ) (H : Forest) := forest (P ++ [l ++ [(p,H)]])

/-- 降号是在已插号材料的物理末笔上进行，不能绕过更深的内价。 -/
inductive Nudge (x : ℕ) (s : List Key) : ℕ → Forest → Forest → Prop where
  | bare {z : ℕ} {P : Stack} {l : Column} :
      amount (priceRow (z+P.length) (l ++ [(x+1,Tree.empty)])) ≤ s →
      Nudge x s z (lastBit P l (x+1) Tree.empty) (lastBit P l x Tree.empty)
  | inner {z p : ℕ} {P : Stack} {l : Column} {H K : Forest} :
      Nudge x s (z+P.length+1) H K → Nudge x s z (lastBit P l p H) (lastBit P l p K)

theorem word_end (e : ℕ) (P : Stack) (a : Column) :
    gwordAt e (forest (P ++ [a])) = gwordCols e P ++ gwordCol e a := by
  rw [forest,gwordAt]
  induction P with
  | nil => simp [gwordCols]
  | cons v P ih => rw [List.cons_append,gwordCols,ih,gwordCols,List.append_assoc]

def finalAtom (e : ℕ) (l : Column) (p : ℕ) : Atom :=
  if l = [] then toLex (2*e,toLex (1,↑p)) else toLex (2*e+1,toLex (0,↑p))

theorem final_parent (e : ℕ) (l : Column) (p : ℕ) : BT.parent (finalAtom e l p) = ↑p := by
  unfold finalAtom;split <;> rfl

theorem final_map (f : ℕ → ℕ) (e : ℕ) (l : Column) (p : ℕ) :
    GAtom.map f (finalAtom e l p) = finalAtom e l (f p) := by
  unfold finalAtom;split <;> rfl

theorem later_end (e : ℕ) (l : Column) (p : ℕ) (H : Forest) :
    gwordLater e (l ++ [(p,H)]) = gwordLater e l ++
      toLex (2*e+1,toLex (0,↑p)) :: gwordAt (e+1) H := by
  induction l with
  | nil => simp [gwordLater];rfl
  | cons v l ih =>
    obtain ⟨q,D⟩ := v
    simp only [List.cons_append,gwordLater,ih,List.append_assoc]

theorem final_layout (e : ℕ) (P : Stack) (l : Column) :
    ∃ B, ∀ p H, gwordAt e (lastBit P l p H) = B ++ finalAtom e l p :: gwordAt (e+1) H := by
  cases l with
  | nil =>
    refine ⟨gwordCols e P,fun p H => ?_⟩
    simp [lastBit,word_end,gwordCol,gwordLater,finalAtom];rfl
  | cons v l =>
    refine ⟨gwordCols e P ++ gwordCol e (v :: l),fun p H => ?_⟩
    obtain ⟨q,D⟩ := v
    simp only [lastBit,word_end,List.cons_append,gwordCol,later_end,List.append_assoc]
    simp [finalAtom]

theorem Nudge.layout (t : Nudge x s z D U) (e : ℕ) :
    ∃ B a, BT.parent a = ↑x ∧ gwordAt e D = B ++ [GAtom.map (shiftVal x 1) a] ∧
      gwordAt e U = B ++ [a] := by
  induction t generalizing e with
  | @bare z P l _ =>
    obtain ⟨B,f⟩ := final_layout e P l
    refine ⟨B,finalAtom e l x,final_parent _ _ _,?_,f x Tree.empty⟩
    rw [final_map,shiftVal,if_pos le_rfl];exact f _ Tree.empty
  | @inner z p P l H K _ ih =>
    obtain ⟨B,f⟩ := final_layout e P l
    obtain ⟨R,a,g,h,k⟩ := ih (e+1)
    refine ⟨B ++ finalAtom e l p :: R,a,g,?_,?_⟩
    · rw [f,h,List.append_assoc];rfl
    rw [f,k,List.append_assoc];rfl

theorem Nudge.landing (t : Nudge x s z (shift x 1 A) U) : Landing x A U := by
  obtain ⟨B,a,g,h,k⟩ := t.layout 0
  change gword _ = _ at h
  rw [gword_shift] at h
  obtain ⟨l,b,e⟩ : ∃ l b, gword A = l ++ [b] := by
    cases e : gword A using List.reverseRecOn with
    | nil => rw [e,List.map_nil] at h; simp at h
    | append_singleton l b _ => exact ⟨_,_,rfl⟩
  rw [e,List.map_append,List.map_singleton,List.append_singleton_inj] at h
  have inj : Function.Injective (GAtom.map (shiftVal x 1)) := by
    rintro ⟨i,j,p⟩ ⟨i',j',p'⟩ z
    have y : (i,j,p.map (shiftVal x 1)) = (i',j',p'.map (shiftVal x 1)) := z
    obtain ⟨rfl,rfl,w⟩ := Prod.mk.inj y |>.imp_right Prod.mk.inj
    have eq := WithBot.map_injective (ker_shiftVal_strictMono x 1).injective w
    subst p';rfl
  obtain rfl := inj h.2
  exact .last U l b g e (by rw [h.1];exact k)

theorem Nudge.project (t : Nudge x s z (shift x 1 A) U) : BT.project x U = A :=
  t.landing.cancel

theorem Nudge.le (t : Nudge x s z (shift x 1 A) U) : U ≤ shift x 1 A :=
  (project_le _ _ _).mp t.project.le

end R5Z.Phys
