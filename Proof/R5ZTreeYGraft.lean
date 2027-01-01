import R5ZTreeYAttach
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}
open R5ZZoneYRun

/-- 附加之前的块至少以 6 隔开，尚无末低尾。 -/
theorem add_last (h : Internal (4 :: w)) (f : Above 5 w) (k : Above 4 l)
    (a : l.head? = some m) (r : m ≤ 6) (z : TailBound l w)
    (valid : ∀ t : Expr, Input t → t.val = [1,2,4] ++ w ++ l →
      ∀ j, j = 3 + w.length → 2 < j → j < len t → Floor t j → num t.val j = m →
      Failure.Local (code t) j ∧ ∀ i, ¬(code t).Over 2 (j-2) i) : Internal (4 :: (w ++ l)) := by
  have d : Double (4 :: (w ++ l)) := ⟨_,rfl,above_append.mpr ⟨fun _ p => (by decide : 4 < 5).trans (f _ p),k⟩⟩
  obtain ⟨t,y,_⟩ := R5Z.Thin.head_of_high (l:=4 :: (w ++ l)) (by
    obtain ⟨_,e,b⟩ := d;cases e;exact List.forall_mem_cons.mpr ⟨le_rfl,fun i h => (b i h).le⟩)
  have u := input_raw y d
  refine ⟨d,t,y,?_⟩
  let p := [1,2,4] ++ w
  have e : t.val = p ++ l := by rw [y];rfl
  have j : p.length = 3+w.length := by simp [p];omega
  have x : p.length < len t := by rw [len,e,List.length_append];cases l <;> first | contradiction | (simp;omega)
  have b : 2 < p.length := by omega
  have m₀ : num t.val p.length = m := by
    cases l with
    | nil => contradiction
    | cons n l => obtain rfl := Option.some.inj a;exact at_append e
  have g : Floor t p.length := by
    intro i r q
    rw [e,num,List.getElem?_append_left q]
    unfold p at q ⊢
    rw [List.getElem?_append_right r,List.getElem?_eq_getElem (by change i-3 < w.length;simp at q;omega)]
    exact f _ (List.getElem_mem _)
  obtain ⟨post,root⟩ := valid _ u e _ j b x g m₀
  apply R5ZTreeY.attach u b x (m₀.trans_le r) g _ post _ root
  · obtain ⟨_,s,y,q⟩ := h
    have r : Dynamics.take t p.length = s := Subtype.ext (by
      change t.val.take _ = _;rw [e,List.take_left,y];rfl)
    rw [←code_take,r];exact q
  intro i b q;rw [e,List.drop_left,List.drop_append_of_le_length q.le]
  have h : p.drop i = w.drop (i-3) := by
    rw [show i = 3+(i-3) by omega,←List.drop_drop];simp [p]
  rw [h];exact z _

theorem graft_low (h : Internal (4 :: w)) (f : Above 5 w) (p : Point z) :
    Internal (4 :: (w ++ lowOut 4 z)) := by
  obtain ⟨a,_,k⟩ := low_out p 4
  rcases k with e|⟨l,e⟩
  · rwa [e,List.append_nil]
  have m : TailBound (lowOut 4 z) w := by
    clear h
    induction w with
    | nil => intro i;simp
    | cons x w ih =>
      intro i;cases i with
      | zero => rw [e];exact le_of_lt (List.Lex.rel (f _ List.mem_cons_self))
      | succ i =>
        have q : Above 5 w := fun _ y => f _ (.tail _ y)
        exact ih q i
  apply add_last h f a (m:=5) (by rw [e];rfl) (by decide) m
  intro t b eq j je u v _ y
  have peak := b.five u v y
  refine ⟨?_,?_⟩
  · have foot := flat_foot peak b.strong.toThin (by decide) (fun i k r => touch (linked b (u.trans_le k) r))
    obtain ⟨s,g⟩ := foot.pick (code_order _)
    have w₀ := b.four
    have top : ∀ i, (code t) G i j → i ≤ 2 := fun _ r => (peak.high r).2 rfl
    have a₀ := g.word peak.left peak.bit top (m:=3) w₀
    have y' : t.val.drop j = lowOut 4 z := by
      rw [eq,show j = ([1,2,4] ++ w).length by simp;omega,List.drop_left]
    have u₀ : s.val.tail = (unpack z).tail := by
      apply List.map_injective_iff.mpr (show Function.Injective (· + 3) from fun _ _ h => Nat.add_right_cancel h)
      exact a₀.symm.trans y'
    obtain ⟨i,rfl⟩ := p
    obtain ⟨r,p,q,h₀,_⟩ := Cantor.Weak.write Cantor.Weak.strong_ok (Cantor.Direct.read i).1
    have h₁ : unpack (Cantor.Y.raw i) = r.val := h₀
    have h₂ : s = r := by
      apply Subtype.ext
      obtain ⟨_,d,_⟩ := s.property.resolve_left (by
        intro h;rw [h,List.tail_nil,h₁] at u₀
        rw [lowOut,h₁,←u₀] at e;contradiction)
      obtain ⟨_,e'⟩ := p.start
      rw [d,h₁,e'] at u₀;rw [d,e'];exact congrArg (List.cons 1) u₀
    apply (g.local_iff peak.left peak.bit top (m:=3) w₀).mpr;rwa [h₂]
  intro i y
  have r := R5Z.Thin.over_return y
  rw [Nat.add_sub_of_le u.le] at r
  exact gap.not_ge (peak.high ((r Nat.one_lt_two).mp (slot_four b.strong b.first).1)).1
end R5ZTreeY
