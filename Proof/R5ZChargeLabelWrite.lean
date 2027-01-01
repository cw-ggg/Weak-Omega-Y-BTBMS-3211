import R5ZChargeLabelStep

/-! 升层。输入的低尾是整片普通值的标准指数列。 -/
set_option autoImplicit false
namespace R5Z.ChargeLabel
open Cantor Cantor.Form
open Cantor.Small (Label score increase epsilon)
open Ordinal hiding zero
open scoped Ordinal
variable {m i j n : ℕ} {a e t : Term} {x y : Label} {u v : Layer} {l : List Term}

noncomputable def table (m : ℕ) : Charge.Table Term where
  old l := val score (number l)
  leaf i := score (m+i)
  zero := rfl
  positive := by
    intro l ne
    cases l with
    | nil => contradiction
    | cons e t =>
      change 0 < val score (put e (number t))
      unfold put
      split
      · next => exact (opow_pos _ omega0_pos).trans_eq (epsilon _)
      exact (opow_pos _ omega0_pos).trans_le le_self_add
  fixed i := epsilon _

inductive Valid (m : ℕ) : Layer → Prop where
  | low {l : List Term} (p : Normal score (number l)) (q : ∀ j ∈ leaves (number l), j < m) : Valid m (.low l)
  | tree {i : ℕ} {u v : Layer} (kids : Valid m u) (rest : Valid m v)
      (cap : ∀ j ∈ Charge.trace u, j ≤ i)
      (sorted : (table m).Under (score (m+i) + (table m).val u) v) : Valid m (.tree i u v)

theorem Valid.legal (h : Valid m u) : (table m).Legal u := by
  induction h with
  | low => exact .low _
  | tree _ _ c s iu iv => exact .tree iu iv c s

theorem Valid.common {α : Type} [LinearOrder α] {r : α → Ordinal.{0}} {w : List α} {b : Sized α}
    (v : Cantor.Table.Valid r w) (p : Normal r b.term) (k : Cantor.Table.compress w b = some x) :
    Valid w.length (.low (parts x.term)) :=
  .low (common_low v p k).1 (common_low v p k).2

noncomputable def promote (m : ℕ) : Layer → Label
  | .low l => sized (number l)
  | .tree i u v => Sized.join (prefixName (m+i) (promote m u)) (promote m v)

theorem tree_eq (m i : ℕ) (u v : Layer) : (promote m (.tree i u v)).term =
    put (prefixName (m+i) (promote m u)).term (promote m v).term := by rw [promote]; rfl

theorem Valid.spec (h : Valid m u) :
    Normal score (promote m u).term ∧ val score (promote m u).term = (table m).val u ∧
    ∀ k : Ordinal.{0}, score m ≤ k → ((table m).Under k u ↔
      ∀ a ∈ parts (promote m u).term, val score a ≤ k) := by
  induction h with
  | @low l p q =>
    rw [promote]
    refine ⟨p,rfl,fun k hk => ⟨fun _ a ha => ?_,fun _ => .low _⟩⟩
    exact ((right_le_opow _ one_lt_omega0).trans (p.member ha).2).trans
      (((low_iff p).mp q).le.trans hk)
  | @tree i u v _ _ _ s iu iv =>
    obtain ⟨hp,hv⟩ := prefix_spec (m+i) iu.1
    rw [iu.2.1] at hv
    have le : score m ≤ score (m+i) + (table m).val u :=
      (increase.monotone (Nat.le_add_right _ _)).trans le_self_add
    rw [tree_eq]
    refine ⟨hp.fold iv.1 (by rw [hv];exact (iv.2.2 _ le).mp s),?_,?_⟩
    · rw [hp.put_val,hv,iv.2.1];rfl
    intro k hk
    rw [parts_put,List.forall_mem_cons,hv,← iv.2.2 _ hk]
    exact ⟨fun p => by cases p with | tree b r => exact ⟨b,r⟩,fun ⟨b,r⟩ => .tree b r⟩

theorem Valid.bound (p : Valid m u) (cap : ∀ j ∈ Charge.trace u, j < i) :
    (table m).val u < score (m+i) := by
  induction p with
  | low h q => exact ((low_iff h).mp q).trans_le (increase.monotone (Nat.le_add_right _ _))
  | @tree j u v _ _ _ _ iu iv =>
    change ∀ k ∈ j :: (Charge.trace u ++ Charge.trace v), k < i at cap
    have r := iu (fun k q => cap k (by simp [q]))
    have b := iv (fun k q => cap k (by simp [q]))
    have g : IsPrincipal (· + ·) (score (m+i)) := (epsilon _ ) ▸ isPrincipal_add_omega0_opow _
    have w := g (increase (Nat.add_lt_add_left (cap j (by simp)) m)) r
    exact g (((isNormal_opow one_lt_omega0).strictMono w).trans_eq (epsilon _)) b

/-- 按原循环积累孩子的 J 列表，暂不与低尾合并。 -/
noncomputable def packet (m : ℕ) : Layer → List Label × Label
  | .low l => ([],sized (number l))
  | .tree i u v =>
    let kids := packet m u
    let rest := packet m v
    (step (m+i) kids.1 kids.2 :: rest.1, rest.2)

noncomputable def write (m : ℕ) (u : Layer) :=
  let w := packet m u
  Sized.collect (w.1 ++ pieces w.2)

theorem Valid.sequence (p : Valid m u) : parts (promote m u).term =
    (packet m u).1.map Sized.term ++ parts (packet m u).2.term := by
  induction p with
  | low => rw [promote,packet]; rfl
  | @tree i u v pu _ _ _ iu iv =>
    rw [tree_eq,parts_put,iv,packet]
    simp only [List.map_cons,List.cons_append,step_prefix (m+i) _ _ _ iu pu.spec.1]

theorem Valid.written (p : Valid m u) : (write m u).term = (promote m u).term := by
  simp only [write,Sized.form,List.map_append,term_parts,← p.sequence,p.spec.1.rebuild]

theorem Valid.skip_eq (p : Valid m u) (cap : ∀ j ∈ Charge.trace u, j ≤ i) :
    skip (m+i) (pieces (promote m u)) = Charge.dropHead i u := by
  apply Bool.eq_iff_iff.mpr
  have q := p.spec.1
  cases p with
  | @low l h b =>
    rw [skip_iff q]
    have w : val score (promote m (.low l)).term < score m := by
      rw [promote];exact (low_iff h).mp b
    refine iff_of_false ?_ (by simp [Charge.dropHead])
    rintro ⟨e,r,k⟩
    have le := (right_le_opow _ one_lt_omega0).trans (q.member r).2
    exact (increase.monotone (Nat.le_add_right m i)).not_gt ((k.trans_le le).trans w)
  | @tree j t v pt _ c _ =>
    have h := (term_parts (promote m (.tree j t v))).trans
      ((congrArg parts (tree_eq m j t v)).trans (parts_put _ _))
    obtain ⟨he,b⟩ := prefix_spec (m+j) pt.spec.1
    rw [skip_cons h he,b,pt.spec.2.1]
    have le := cap j List.mem_cons_self
    rcases le.eq_or_lt with rfl|lt
    · by_cases z : t = .low []
      · subst t
        change score (m+j) < score (m+j) + 0 ↔ false = true
        simp
      refine iff_of_true (lt_add_of_pos_right _ ((table m).val_positive z)) ?_
      cases t with
      | tree => simp [Charge.dropHead]
      | low l => cases l <;> simp_all only [Charge.dropHead,not_true_eq_false,beq_self_eq_true]
    have w := pt.bound (i:=i) (fun k a => (c k a).trans_lt lt)
    have g : IsPrincipal (· + ·) (score (m+i)) := (epsilon _) ▸ isPrincipal_add_omega0_opow _
    refine iff_of_false (g (increase (Nat.add_lt_add_left lt m)) w).not_gt ?_
    intro h
    obtain ⟨_,_,e,_⟩ := Charge.Table.drop_witness h
    exact lt.ne (Charge.Layer.tree.inj e).1

noncomputable def render (m : ℕ) : Code → Term :=
  Charge.Code.rec (motive:=fun _ => Term) number (fun i => atom (m+i)) (fun _ _ => put)

theorem render_put (m : ℕ) (c d : Code) :
    render m (Charge.put c d) = put (render m c) (render m d) := by
  unfold Charge.put
  split <;> rfl

theorem Valid.render_pack (p : Valid m u) : (promote m u).term = render m (Charge.pack u) := by
  induction p with
  | low => rw [promote]; rfl
  | @tree i u v pu _ c _ iu iv =>
    rw [tree_eq,prefix_eq _ pu.spec.1,pu.skip_eq c,Charge.dropHead_eq,iu,iv,
      Charge.pack_tree,render_put,Charge.charge]
    split
    · rfl
    rw [render_put];rfl

noncomputable def layerCost (u : Layer) : ℕ := letI : SizeOf Term := instSizeOfDefault _; sizeOf u
noncomputable def codeCost (c : Code) : ℕ := letI : SizeOf Term := instSizeOfDefault _; sizeOf c

theorem Valid.encode (p : Valid m u) (b : layerCost u ≤ n) :
    (write m u).term = render m (Charge.encode n u) := by
  rw [Charge.encode_ok b,p.written,p.render_pack]

end R5Z.ChargeLabel
