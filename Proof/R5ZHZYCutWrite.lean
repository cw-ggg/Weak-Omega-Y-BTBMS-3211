import R5ZHZYCutGreedy
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
open KCheck.UnderK.Second (bare)
open R4Prefix (generated)
variable {B : Expr} {C : Column}

theorem start (h : e < a) (x : ℕ) : R4Lower.Starts (height x a) (x+1) := by
  cases a using WithBot.recBotCoe with
  | bot => exact (not_lt_bot h).elim
  | coe l =>
    change R4Lower.Starts (LetterHeight.height x l) _
    rw [R4Lower.Starts,LetterHeight.height_cols]
    cases l using WithBot.recBotCoe with
    | bot => exact ⟨_,[],.nil,[],rfl,rfl⟩
    | coe z =>
      change ∃ c cs h es, LetterHeight.cols x (LetterHeight.atom (ofLex z).1 (ofLex z).2) = _ ∧ _
      rw [LetterHeight.cols_atom,LetterHeight.stack]
      cases (ofLex z).1 with
      | zero => exact ⟨_,[],.nil,[_],rfl,rfl⟩
      | succ k => rw [List.replicate_succ,List.cons_append]; exact ⟨_,_,.nil,[_],rfl,rfl⟩

theorem first_of (f : Front x s) (hx : 0 < x) : R4Lower.First (physical x s) x := by
  obtain rfl|⟨p,a,t,rfl,rfl,lt⟩ := f
  · omega
  exact ⟨_,_,by rw [entries_physical];rfl,start lt _⟩

theorem donors (sh : Shape B) (len : B.columns.length = x) (hx : 0 < x)
    (fr : Front x (P ++ [(p,a)])) : R4Lower.Donors ⟨B,physical x P,p+1⟩ x := by
  refine ⟨len,hx,?_,?_,?_⟩
  · have z := List.getElem?_eq_getElem (show 0 < B.columns.length by omega)
    obtain ⟨s,r,h⟩ := sh _ _ z
    change B.columns[0]? = _
    rw [z,h]
    cases s with
    | nil => rfl
    | cons b t => exact (Nat.not_lt_zero _ (r.good b List.mem_cons_self).1).elim
  · intro i hi l
    have z := List.getElem?_eq_getElem (show i < B.columns.length by omega)
    obtain ⟨s,r,h⟩ := sh _ _ z
    exact ⟨_,z,by rw [h];exact first_of r.front hi⟩
  · rcases fr with eq|⟨j,l,t,h,hj,hl⟩
    · omega
    cases P with
    | nil => simp at h; exact .inl ⟨rfl,h.1.1.symm ▸ hj⟩
    | cons b s => exact .inr (first_of (.inr ⟨_,_,s,by rw [(List.cons.inj h).1],hj,hl⟩) hx)
def put (x p : ℕ) (C : Column) (v : Word) := v.foldl (fun D z => D.snoc (p+1) (height x z)) C

theorem put_snoc (x p : ℕ) (C : Column) (v : Word) (a : Letter) :
    put x p C (v ++ [a]) = (put x p C v).snoc (p+1) (height x a) := by
  rw [put,List.foldl_append];rfl

theorem phys_put (x p : ℕ) (P : Row) (v : Word) :
    physical x (P ++ v.map (Prod.mk p)) = put x p (physical x P) v := by
  induction v using List.reverseRecOn with
  | nil => rw [List.map_nil,List.append_nil];rfl
  | append_singleton v a ih => rw [List.map_append,← List.append_assoc,List.map_singleton,snoc,ih,put_snoc]

theorem multi (don : R4Lower.Donors ⟨B,C,p+1⟩ x)
    (g : Generated (B.snoc (C.snoc (p+1) (height x a)))) (ha : Valid x a)
    (hl : Valid x l) (lt : l < a) (hk : 0 < k) :
    R4Prefix.Path (B.snoc (put x p C (List.replicate k l))) (B.snoc (C.snoc (p+1) (height x a))) := by
  have eq : put x p C (List.replicate k l) = TBMS.Floor.refine C (p+1) (List.replicate k (height x l)) := by
    rw [← List.map_replicate,TBMS.Floor.refine,List.foldl_map];rfl
  rw [eq]
  cases a using WithBot.recBotCoe with
  | bot => exact (not_lt_bot lt).elim
  | coe z =>
    cases l using WithBot.recBotCoe with
    | coe y => exact (R4Lower.split (l:=z) (m:=y) don (R4Prefix.Archive.cap g _) ha.2 hl.2
        (WithBot.coe_lt_coe.mp lt) hk).to_reflTransGen
    | bot =>
      have path : R4Prefix.Path (B.snoc (C.snoc (p+1) (.snoc .nil (bare (x+1)))))
          (B.snoc (C.snoc (p+1) (height x ↑z))) :=
        R4Prefix.Archive.atom g (.inside (R4Prefix.fragment (R4Lower.Starts.cut (start lt _))))
      have step := LetterHeight.special B C p .nil k hk
      rw [show B.columns.length = x from don.len] at step
      exact .head ⟨by simp,_,step⟩ path
theorem putDon (don : R4Lower.Donors ⟨B,C,p+1⟩ x) (hl : e < l) (m : ℕ) :
    R4Lower.Donors ⟨B,put x p C (List.replicate m l),p+1⟩ x := by
  induction m with
  | zero => exact don
  | succ m ih =>
    rw [List.replicate_succ',put_snoc]
    refine ⟨don.len,don.pos,don.zero,don.early,.inr ?_⟩
    rcases ih.last with ⟨h,r⟩|h
    · change put x p C (List.replicate m l) = .nil at h
      change p+1 = x at r
      exact ⟨_,[],by rw [h,r];rfl,start hl _⟩
    exact h.snoc _ _

/-- 同字连续段只需一次拆分，严格降字处另留一头。 -/
theorem writeRun (don : R4Lower.Donors ⟨B,C,p+1⟩ x)
    (g : Generated (B.snoc (C.snoc (p+1) (height x a)))) (ha : Valid x a)
    (hl : Valid x l) (lt : l < a) (hd : Desc (l::v)) (hv : ∀ z ∈ v, Valid x z)
    (k : ℕ) (hk : 0 < k) : R4Prefix.Path (B.snoc (put x p C (List.replicate k l ++ v)))
      (B.snoc (C.snoc (p+1) (height x a))) := by
  induction v generalizing C a l k with
  | nil => rw [List.append_nil]; exact multi don g ha hl lt hk
  | cons z v ih =>
    obtain ⟨le,desc⟩ := List.pairwise_cons.mp hd
    have ok := hv z List.mem_cons_self
    have rest := fun u (hu : u ∈ v) => hv u (List.mem_cons_of_mem _ hu)
    rcases (le z List.mem_cons_self).eq_or_lt with rfl|lower
    · have path := ih don g ha ok lt desc rest (k+1) (Nat.succ_pos _)
      rw [List.replicate_succ',List.append_assoc,List.singleton_append] at path
      exact path
    · have path := multi don g ha hl lt (Nat.succ_pos k)
      rw [List.replicate_succ',put_snoc] at path
      have h := ih (putDon don (lt_of_le_of_lt (show e ≤ z from bot_le) lower) k)
        (generated g path) hl ok lower desc rest 1 (by decide)
      rw [put,List.foldl_append]
      exact h.trans path

theorem write (don : R4Lower.Donors ⟨B,C,p+1⟩ x)
    (g : Generated (B.snoc (C.snoc (p+1) (height x a)))) (ha : Valid x a)
    (hd : Desc v) (hv : ∀ z ∈ v, Valid x z ∧ z < a) :
    R4Prefix.Path (B.snoc ((put x p C v).snoc (p+1) .nil)) (B.snoc (C.snoc (p+1) (height x a))) := by
  cases v with
  | nil => exact R4Prefix.to_bare g
  | cons l v =>
    have h := hv l List.mem_cons_self
    have hd' : Desc (l::(v ++ [e])) := by
      rw [← List.cons_append,Desc,List.pairwise_append]
      exact ⟨hd,List.pairwise_singleton ..,fun _ _ z hz => (List.mem_singleton.mp hz).symm ▸ bot_le⟩
    have run := writeRun don g ha h.1 h.2 hd' (by
      intro z hz
      rcases List.mem_append.mp hz with hm|hm
      · exact (hv _ (List.mem_cons_of_mem _ hm)).1
      exact (List.mem_singleton.mp hm).symm ▸ validE _) 1 (by decide)
    rw [List.replicate_one,List.singleton_append,← List.cons_append,put_snoc] at run
    exact run
end R5ZHZYCut
