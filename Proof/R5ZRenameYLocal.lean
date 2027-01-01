import R5ZRenameYStrict
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRenameY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun
variable {s t : Expr} {x m n b j e : ℕ} {a c d u v w z l pre : Word}

/-- 同一底父下的末片。新薄词可独立检验，不要求全词合格。 -/
theorem end_piece (p : Letter.Thin t) (o : owner pre (m+1) = some m)
    (eq : t.val = (z ++ pre) ++ (m+1) :: l) (pos : 0 < z.length) (a : Above m l)
    (r : s.val = 1 :: 2 :: unbias m l) (q : Relative s) :
    Footing (code t) (z ++ pre).length (fun i => (code t) G i (z ++ pre).length) ∧
    Failure.Local (code t) (z ++ pre).length := by
  let e := (z ++ pre).length
  obtain ⟨b,y,k,d,_,g⟩ := owner_at o eq pos
  have f : e < len t := by rw [len,eq];simp [e]
  have p₁ := weak_peak k f (fun i h w => by rw [d];exact g i h w)
    ((at_append eq).trans (by rw [d])) p y
  have pm : 0 < m := by have := larger (touch (p.link y (k.trans p₁.bound)));omega
  have hold : ∀ j, e ≤ j → j < len t → (code t).Touch b j := by
    intro j h w
    apply under_digits (k.trans_le h) w
    intro i u v
    rcases lt_or_ge i e with i₀|i₀
    · rw [d];exact g i u i₀
    have vi := v.trans_lt w
    rw [d,val_num vi]
    have mem : t.val[i] ∈ t.val.drop e := by
      refine List.mem_drop_iff_getElem.mpr ⟨i-e,by change i-e+e < len t;omega,?_⟩
      simp [Nat.add_sub_of_le i₀]
    rw [show t.val.drop e = (m+1)::l by rw [eq];exact List.drop_left] at mem
    rcases List.mem_cons.mp mem with eq|mem
    · omega
    exact a _ mem
  have foot := flat_foot p₁ p y hold
  obtain ⟨v,h⟩ := foot.pick (code_order _)
  have top : ∀ i, (code t) G i e → i ≤ b := fun _ i => (p₁.high i).2 rfl
  have bias := d.trans (Nat.sub_add_cancel pm).symm
  have u := h.word k p₁.bit top bias
  rw [eq,List.drop_left] at u
  have g' : s.val.tail.map (· + (m-1)) = (m+1) :: l := by
    rw [r,List.tail_cons,List.map_cons,show 2+(m-1)=m+1 by omega,unbias,List.map_map]
    congr 1
    exact (List.map_congr_left (g:=id) (by intro i l;have := a i l;dsimp;omega)).trans (List.map_id _)
  have tail := List.map_injective_iff.mpr (show Function.Injective (· + (m-1)) from
    fun _ _ x => Nat.add_right_cancel x) (u.symm.trans g'.symm)
  have j := h.length
  rw [code_n,code_n] at j
  obtain ⟨l',w,_⟩ := v.property.resolve_left (by intro b;rw [len,b,List.length_nil] at j;omega)
  have eg : v = s := Subtype.ext (by rw [w,r,List.tail_cons] at tail;rw [w,r,tail];rfl)
  exact ⟨foot,(h.local_iff k p₁.bit top bias).mpr (eg.symm ▸ q)⟩

theorem strip_one (z : 2 ∈ pre) (h : 2 < x) (o : owner (1::pre) x = some m) :
    owner pre x = some m := by
  change owner ([1] ++ pre) x = some m at o
  unfold owner at *;rw [List.reverse_append,List.find?_append] at o
  cases q : pre.reverse.find? (· < x) with
  | none => exact (List.find?_eq_none.mp q _ (List.mem_reverse.mpr z) (decide_eq_true h)).elim
  | some j => rw [q] at o;exact o

def HighBefore (t : Expr) (pre : Word) := ∀ i, 2 ≤ i → i < (1::pre).length → ¬ Low (code t) i

theorem HighBefore.keep (a : HighBefore t pre) (o : owner pre x = some m) (b : m+1 < x)
    (eq : t.val = (1::pre) ++ x :: l) : HighBefore t (pre ++ [x]) := by
  intro i h u
  have n : i ≤ (1::pre).length := by simp only [List.length_cons,List.length_append,List.length_nil] at u ⊢;omega
  rcases n.eq_or_lt with rfl|p
  · exact skipped (z:=[1]) o eq (by decide) b.ne'
  exact a i h p

theorem expr (q : Double w) : ∃ t : Expr, t.val = fullHead w ∧ Strong t := by
  obtain ⟨r,rfl,h⟩ := q
  obtain ⟨s,e,p⟩ := R5Z.Thin.head_of_high (l:=4 :: r) (List.forall_mem_cons.mpr ⟨le_rfl,fun i b => (h i b).le⟩)
  exact ⟨s,e,p.resolve_left (by simp [e])⟩

theorem four_high (e : t.val = [1,2,4] ++ l) : HighBefore t [2,4] := by
  intro i b h
  have k : i = 2 := by change i < 3 at h;omega
  subst i
  exact skipped (z:=[1]) (pre:=[2]) (x:=4) (m:=2) (l:=l) rfl e (by decide) (by decide)

end R5ZRenameY
