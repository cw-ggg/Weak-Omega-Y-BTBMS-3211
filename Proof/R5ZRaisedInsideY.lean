import R5ZRaisedInsideYPredict
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZRaisedInsideY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks}

variable {w₀ u₀ v₀ : Word} {ys xs : Blocks}

/-- 装后词的原生内部许可，不限制含子块片的数目和位置。 -/
theorem internal (a : Stage w₀ u₀ v₀ ys xs) : Internal (4 :: u₀) := by
  obtain ⟨z,e,hi⟩ := a.head.2
  obtain ⟨o,q⟩ := trace_stage a e
  obtain ⟨sh,s,h,safe⟩ := a.head.1
  have h₀ := input_raw h sh
  rw [e] at h
  have ready := charged_prepared a
  obtain ⟨t,h',_⟩ := R5ZRenameY.expr ready.shape
  have h₁ := input_raw h' ready.shape
  obtain ⟨n,f,g,y⟩ := route (pre:=[4]) (post:=[4]) h₀ h₁ q List.mem_cons_self
    (by intro i _ y z;change i < 3 at z;omega)
    (fun _ m => (by decide : 4 < 6).trans (hi _ m)) (fun _ _ _ _ => rfl) h h'
  change Route s t _ 3 3 n f g at y
  have q₂ := y.keep (i:=2) (j:=2) (h₀.four.trans h₁.four.symm) (by omega)
    (fun _ => by rw [h,h'];exact q)
  have q₁ := q₂.keep (i:=1) (j:=1) (by rw [h,h'];rfl) (by omega) (by omega)
  have q₀ := q₁.keep (i:=0) (j:=0) (by rw [h,h'];rfl) (by omega) (by omega)
  obtain ⟨l,r⟩ := q₀.lines
  refine ⟨ready.shape,t,h',?_⟩
  intro i k j b y
  obtain ⟨x,z⟩ := R5ZRenameY.visible ready h' b y
  exact q₀.transfer (l.grid rfl) (r.grid rfl) rfl o h₀ h₁ safe b x z y

theorem cap_ok (a : Stage w₀ u₀ v₀ ys xs) :
    Internal (4 :: v₀) ∧ RealHead (cap v₀) ∧ R5ZYFirst.Native (cap v₀) := charged_cap a (internal a)

theorem result (a : Stage w₀ u₀ v₀ ys xs) :
    ∃ ds, Frame u₀ v₀ xs ds ∧ promote w₀ = some (book w₀,topped v₀ ds) ∧
      (topped v₀ ds = [] ∨ Admissible (topped v₀ ds)) ∧ demote (book w₀) (topped v₀ ds) = some w₀ ∧
      (∀ h ∈ (book w₀).high, RealHead h ∧ h < w₀ ∧ h.length < w₀.length) ∧
      ∀ d ∈ topped v₀ ds, R5ZYFirst.Native d ∧ R5ZTreeY.pack (d.length+1) (tree d) = d :=
  charged_result a (internal a)

/-- 实头的升层、降层及帽。空输出单列，非空输出满足实际许可及严格支撑。 -/
theorem real (a : RealHead w) :
    ∃ ys u v xs ds, Stage w u v ys xs ∧ Internal (4 :: u) ∧ Internal (4 :: v) ∧
      RealHead (cap v) ∧ R5ZYFirst.Native (cap v) ∧ Frame u v xs ds ∧
      raisedLetters (base u) = some (topped v ds) ∧ raisedRestore (topped v ds) = base u ∧
      promote w = some (book w,topped v ds) ∧ Sorted (topped v ds) ∧
      (topped v ds = [] ∨ Admissible (topped v ds)) ∧ demote (book w) (topped v ds) = some w ∧
      (∀ h ∈ (book w).high, RealHead h ∧ h < w ∧ h.length < w.length) ∧
      ∀ d ∈ topped v ds, R5ZYFirst.Native d ∧ R5ZTreeY.pack (d.length+1) (tree d) = d := by
  obtain ⟨_,_,_,_,q⟩ := stage a
  obtain ⟨i,h,c⟩ := cap_ok q
  obtain ⟨_,f,p,b,r,m,t⟩ := result q
  exact ⟨_,_,_,_,_,q,internal q,i,h,c,f,f.exec.1,f.exec.2,p,f.sorted (siblings q),b,r,m,t⟩

theorem order {bs : Blocks} (a : RealHead w) (c : RealHead z) (e : book w = book z)
    (p : promote w = some (book w,ds)) (k : promote z = some (book z,bs)) : w < z ↔ ds < bs := by
  obtain ⟨_,_,_,_,r⟩ := stage a
  obtain ⟨_,_,_,_,s⟩ := stage c
  obtain ⟨_,f,m,_⟩ := result r
  obtain ⟨_,g,n,_⟩ := result s
  rw [(Prod.mk.inj (Option.some.inj (p.symm.trans m))).2,(Prod.mk.inj (Option.some.inj (k.symm.trans n))).2,
    f.order g,same_book r s e]

end R5ZRaisedInsideY
