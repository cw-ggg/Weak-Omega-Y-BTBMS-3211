import R5ZChargeOrd
/-! §11.1 指定一组高名。实际低片与其幂和各自截到第一次命中的高叶。 -/
set_option autoImplicit false
namespace R5Z.Charge
variable {α : Type} (p : Nat → Bool)

def trimStep (h : Nat) (u : Layer α) (a b : Option (Layer α)) : Option (Layer α) :=
  if p h then some (.tree h (.low []) (.low [])) else
    match a with
    | some t => some (.tree h t (.low []))
    | none => b.map (.tree h u)

noncomputable def trim : Layer α → Option (Layer α) :=
  Layer.rec (motive := fun _ => Option (Layer α)) (fun _ => none)
    (fun h u _ a b => trimStep p h u a b)

def stop (e : Code α) (a b : Option (Code α)) : Option (Code α) :=
  match a with
  | some t => some (put t (.low []))
  | none => b.map (put e)

noncomputable def clip : Code α → Option (Code α) :=
  Code.rec (motive := fun _ => Option (Code α)) (fun _ => none)
    (fun h => if p h then some (.atom h) else none) (fun e _ a b => stop e a b)

theorem trim_tree (h : Nat) (u v : Layer α) :
    trim p (.tree h u v) = trimStep p h u (trim p u) (trim p v) := rfl

theorem clip_put (e v : Code α) : clip p (put e v) = stop e (clip p e) (clip p v) := by
  cases e with
  | low | plus => rfl
  | atom h =>
    cases v with
    | low l => cases l with
      | nil =>
        change (if p h then some (Code.atom h) else none) =
          stop (.atom h) (if p h then some (Code.atom h) else none) none
        cases p h <;> rfl
      | cons => rfl
    | atom | plus => rfl

theorem trimmed_nonempty {t s : Layer α} (a : trim p t = some s) : s ≠ .low [] := by
  cases t with
  | low => contradiction
  | tree h u v =>
    rw [trim_tree,trimStep.eq_def] at a
    split at a
    · cases a;exact fun b => by contradiction
    split at a
    · cases a;exact fun b => by contradiction
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp a
    exact fun b => by contradiction

theorem drop_const (h i : Nat) (t u : Layer α) (a : t ≠ .low []) :
    dropHead h (.tree i t u) = (i == h) := by
  cases t with
  | tree => rfl
  | low l => cases l with
    | nil => contradiction
    | cons => rfl

theorem drop_stable {h : Nat} (e : p h = false) {u v : Layer α} (a : trim p u = some v) :
    dropHead h v = dropHead h u := by
  cases u with
  | low => contradiction
  | tree i t s =>
    rw [trim_tree,trimStep.eq_def] at a
    split at a
    · next g =>
      cases a
      have n : i ≠ h := fun z => by rw [z,e] at g;contradiction
      cases t with
      | low l => cases l <;> simp [dropHead,n]
      | tree => simp [dropHead,n]
    split at a
    · next w r =>
      cases a
      have z : t ≠ .low [] := by intro j;subst t;contradiction
      rw [drop_const _ _ _ _ (trimmed_nonempty p r),drop_const _ _ _ _ z]
    obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp a
    cases t with
    | low l => cases l <;> rfl
    | tree => rfl

theorem clip_atom (h : Nat) : clip (α:=α) p (.atom h) = if p h then some (.atom h) else none := rfl

theorem stamp (h : Nat) (u : Layer α) :
    charge h (pack u) = if dropHead h u then pack u else put (.atom h) (pack u) := by
  rw [dropHead_eq];rfl

theorem clip_charge (h : Nat) (u : Layer α) (ih : clip p (pack u) = (trim p u).map pack) :
    clip p (charge h (pack u)) = if p h then some (.atom h) else
      (trim p u).map (fun v => charge h (pack v)) := by
  rw [stamp]
  cases e : p h with
  | true =>
    cases d : dropHead h u with
    | false => rw [if_neg (by decide : ¬ false = true),clip_put,clip_atom,e]; rfl
    | true =>
      obtain ⟨t,v,rfl,_⟩ := Table.drop_witness d
      rw [if_pos rfl,ih,trim_tree,trimStep.eq_def,e];rfl
  | false =>
    cases d : dropHead h u <;> simp only [Bool.false_eq_true,↓reduceIte,clip_put,clip_atom,e,stop,ih]
    all_goals
      cases w : trim p u with
      | none => rfl
      | some t => simp [stamp,drop_stable p e w,d]

/-- 在低片实树中第一次看到指定头时删掉其孩子与全部右文，
恰好等于在正规式中截到首次出现的同一高名。 -/
theorem clip_pack (u : Layer α) : clip p (pack u) = (trim p u).map pack := by
  induction u with
  | low => rfl
  | tree h u v iu iv =>
    rw [pack_tree,clip_put,clip_charge p h u iu,iv,trim_tree,trimStep.eq_def]
    cases p h <;> cases trim p u <;> cases trim p v <;> rfl

theorem read_clip (u : Layer α) : (clip p (pack u)).map read = trim p u := by
  rw [clip_pack]
  cases trim p u <;> simp

theorem trim_read {c : Code α} (a : Reduced c) :
    trim p (read c) = (clip p c).map read := by rw [← read_clip,pack_read a]

/-- 准许截口不存在。命中时回传实际截去右文的片。 -/
def runTrim : ℕ → Layer α → Option (Layer α) :=
  Nat.rec (motive := fun _ => Layer α → Option (Layer α)) (fun _ => none)
    (fun _ f t => match t with
    | .low _ => none
    | .tree h u v => trimStep p h u (f u) (f v))

def runClip : ℕ → Code α → Option (Code α) :=
  Nat.rec (motive := fun _ => Code α → Option (Code α)) (fun _ => none)
    (fun _ f c => match c with
    | .low _ => none
    | .atom h => if p h then some (.atom h) else none
    | .plus e v => stop e (f e) (f v))

theorem runTrim_eq {n : Nat} {t : Layer α} (b : sizeOf t ≤ n) : runTrim p n t = trim p t := by
  induction t generalizing n with
  | low => cases n <;> rfl
  | tree h u v iu iv =>
    rw [Layer.tree.sizeOf_spec] at b
    cases n with
    | zero => omega
    | succ n =>
      change trimStep p h u (runTrim p n u) (runTrim p n v) = _
      rw [iu (by omega),iv (by omega)];rfl

theorem runClip_eq {n : Nat} {c : Code α} (b : sizeOf c ≤ n) : runClip p n c = clip p c := by
  induction c generalizing n with
  | low => cases n <;> rfl
  | atom => cases n with
    | zero => simp at b
    | succ => rfl
  | plus e v ie iv =>
    rw [Code.plus.sizeOf_spec] at b
    cases n with
    | zero => omega
    | succ n =>
      change stop e (runClip p n e) (runClip p n v) = _
      rw [ie (by omega),iv (by omega)];rfl

theorem runClip_encode {n : Nat} {t : Layer α} (b : sizeOf t ≤ n) :
    runClip p (3*n) (encode n t) = (runTrim p n t).map pack := by
  rw [encode_ok b,runTrim_eq p b,runClip_eq p ((size_pack t).trans (Nat.mul_le_mul_left _ b)),clip_pack]

theorem trim_size {u v : Layer α} (a : trim p u = some v) : sizeOf v ≤ sizeOf u := by
  have lo : ∀ t : Layer α, sizeOf (Layer.low (α:=α) []) ≤ sizeOf t := by
    intro t
    induction t with
    | low l => cases l <;> simp; omega
    | tree => rw [Layer.tree.sizeOf_spec];omega
  induction u generalizing v with
  | low => contradiction
  | tree i t s it is =>
    rw [trim_tree,trimStep.eq_def] at a
    split at a
    · cases a;have := lo t;have h := lo s;simp only [Layer.tree.sizeOf_spec];omega
    split at a
    · next w r => cases a;have := it r;have h := lo s;simp only [Layer.tree.sizeOf_spec];omega
    obtain ⟨q,u,rfl⟩ := Option.map_eq_some_iff.mp a
    have := is u
    simp only [Layer.tree.sizeOf_spec];omega

theorem run_first {n : Nat} {t : Layer α} (b : sizeOf t ≤ n) :
    runClip p (3*n) (encode n t) = (runTrim p n t).map (encode n) := by
  rw [runClip_encode p b,runTrim_eq p b]
  cases w : trim p t with
  | none => rfl
  | some q => simp [encode_ok ((trim_size p w).trans b)]

end R5Z.Charge
