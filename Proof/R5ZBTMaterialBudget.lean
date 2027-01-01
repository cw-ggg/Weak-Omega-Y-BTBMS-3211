import R5ZBTMaterialUpper

/-! 原生核截取的长度预算，包含附高内结束的情形。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {F G E : Forest} {i j n k : ℕ} {c : ColAddr} {rd : RootData}

theorem trim_row (a : Column) (i : ℕ) (u : 0 < k) :
    ((spCol k a).1.drop i = [] ∧ (spCol k a).2 = 0) ∨
    ∃ l, 0 < l ∧ ((spCol k a).1.drop i, (spCol k a).2) = spCol l (a.drop i) := by
  induction i generalizing a k with
  | zero => exact .inr ⟨k,u,rfl⟩
  | succ i ih =>
    cases a with
    | nil => exact .inr ⟨k,u,rfl⟩
    | cons x a =>
      cases x with
      | mk p H =>
        rw [spCol,List.drop_succ_cons,List.drop_succ_cons]
        generalize (spF _ _).2 = l
        cases a with
        | nil => exact .inr ⟨l+1,by omega,by simp [spLater,spCol]⟩
        | cons y a =>
          obtain ⟨q,G⟩ := y
          rcases Nat.eq_zero_or_pos l with rfl|l
          · exact .inl ⟨by simp [spLater],rfl⟩
          rw [show spLater _ ((q,G)::a) = spCol _ ((q,G)::a) from by
            rw [spLater,if_neg l.ne'];rfl]
          exact ih _ l

theorem drop_budget (ds : List Column) (i j : ℕ) :
    let trim := fun cs : List Column => Tree.node (((cs[i]?).getD []).drop j :: cs.drop (i+1))
    trim (spCols k ds).1 = rootBT ∨ ∃ n, trim (spCols k ds).1 = safePrefix (trim ds) n := by
  dsimp only
  induction i generalizing ds k with
  | succ i ih =>
    cases ds with
    | nil => exact .inl (by simp [spCols,rootBT])
    | cons c ds =>
      rw [spCols];split
      · exact .inl (by simp [rootBT])
      simp only [List.getElem?_cons_succ,List.drop_succ_cons];exact ih _
  | zero =>
    cases ds with
    | nil => exact .inl (by simp [spCols,rootBT])
    | cons c ds =>
      rw [spCols];split
      · exact .inl (by simp [rootBT])
      next l =>
        simp only [List.getElem?_cons_zero,Option.getD_some,List.drop_succ_cons,List.drop_zero]
        rcases trim_row c j (Nat.pos_of_ne_zero l) with ⟨a,b⟩|⟨n,h,t⟩
        · rw [a,b,spx_spCols_zero];exact .inl rfl
        refine .inr ⟨n,?_⟩
        change _ = Tree.node (spCols n (c.drop j :: ds)).1
        rw [spCols,if_neg h.ne',← t]

theorem clip_root (E : Forest) (rd : RootData) (idx : rd.idx = rd.col.col) (k j : ℕ) :
    rootTail (safePrefix E k) rd j = rootBT ∨
    ∃ n, rootTail (safePrefix E k) rd j = safePrefix (rootTail E rd j) n := by
  rw [rootTail,rootTail,Tree.colAt,Tree.colAt,idx]
  cases a : (safePrefix E k).forestAt rd.col.path with
  | none => left;simp [Tree.empty,Tree.cols,rootBT]
  | some G =>
    obtain ⟨⟨ds⟩,i,b,rfl⟩ := forestAt_spF _ _ _ _ a
    rw [b];exact drop_budget (k:=i) ds rd.col.col j

def cost (Q : Column) := if Q = [] then 0 else (wordCol 0 Q).length

theorem diamond_bounds (Q : Column) (t : F.cols ≠ []) :
    cost Q + mu F ≤ mu (diamond Q F) + 1 ∧ mu (diamond Q F) ≤ cost Q + mu F := by
  obtain ⟨ds⟩ := F
  cases ds with
  | nil => contradiction
  | cons c ds =>
    by_cases h : c = []
    · subst c
      by_cases e : Q = []
      · subst Q;simp [cost,diamond]
      simp only [diamond,List.append_nil,mu_node_E2,wordCols,wordCol.eq_1,List.length_append,
        cost,if_neg e,List.length_singleton];omega
    have y : mu (diamond Q (.node (c::ds))) = cost Q + mu (.node (c::ds)) :=
      length_word_diamond_G7 Q c h ds
    rw [y];omega

theorem clip_le {a b : List WordAtom} (l : a ≤ b) (h : a.length ≤ n) : a ≤ b.take n := by
  induction a generalizing b n with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons x a ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      cases b with
      | nil => exact l
      | cons y b =>
        rw [List.take_succ_cons]
        rcases cons_cases l with g|⟨rfl,g⟩
        · exact le_of_lt (List.Lex.rel g)
        exact List.cons_le_cons _ (ih g (Nat.succ_le_succ_iff.mp h))

theorem clip_lt {Q : Column} {T : Forest} (l : F ≤ G) (f : F.cols ≠ []) (t : T.cols ≠ [])
    (a : T = rootBT ∨ ∃ n, T = safePrefix G n)
    (u : mu (diamond Q F) < mu (diamond Q T)) : F < T := by
  have v := (diamond_bounds Q f).1
  have w := (diamond_bounds Q t).2
  have lt : mu F ≤ mu T := by omega
  rcases a with rfl|⟨n,rfl⟩
  ·
    have z : mu (diamond Q rootBT) ≤ mu (diamond Q F) := by
      obtain ⟨ds⟩ := F
      cases ds with
      | nil => contradiction
      | cons c ds =>
        by_cases h : Q = []
        · subst Q;exact mu_pos_E2 f
        simp only [rootBT,diamond,List.append_nil,mu_node_E2,wordCols,wordCol_append_of_ne_nil _ h,
          List.length_append];omega
    exact (u.not_ge z).elim
  apply lt_of_le_of_ne _ (fun eq => u.ne (by rw [eq]))
  rw [← not_lt,← word_lt_iff,not_lt,word_safePrefix]
  unfold mu at lt
  rw [word_safePrefix,List.length_take] at lt
  rw [← not_lt,← word_lt_iff,not_lt] at l
  exact clip_le l (by omega)
end R5ZBTMaterial
