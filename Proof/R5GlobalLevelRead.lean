import R5GlobalLevelOrd

/-! 区间内的幂式像在标准输入上的纯语法判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Global.Level
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Power (Window WindowB liftY Can)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5TriProbe (R node)
open R5WReselectReview (Cut)
open R5Translator (EqualRank)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut}

theorem threshold (a : Window K s.val.val) :
    root K ≤ wt 2 (board s) ↔ [1,K+4,2,K+6] ≤ s.val.val := by
  let t := OmegaY.PTO.root (K+2)
  have h : Window K t.val.val := by
    have e : Power.tag (stamp K).1 = K := by change K+4-4 = K;omega
    have f := Power.seed_window K;unfold Can at f;rw [e] at f;exact f
  obtain ⟨u,r,d⟩ := Power.weak h
  have eq : liftY t.val.val = [1,K+4,2,K+6] := rfl
  rw [← eq,← r,← le,d,← R5Series.core s,(slice a).rank,
    (isNormal_mul_right (pos K)).strictMono.le_iff_le,(isNormal_opow one_lt_omega0).strictMono.le_iff_le]
  rfl

theorem start (a : Window K s.val.val) (l : root K ≤ wt 2 (board s)) :
    ∃ t : GeneratedExpr, Window K t.val.val ∧ rho t ≤ wt 2 (board s) ∧ wt 2 (board s) < rho t * ω := by
  obtain ⟨y,e,_⟩ := OmegaY.PTO.below (bounded a)
  obtain ⟨t,z,h⟩ := factor (y:=y) (fun p => (pos K).not_ge
    (l.trans_eq (e.symm.trans (OmegaY.PTO.rho_empty p))))
  have v := h.left.trans_eq e
  have w := e.symm.trans_lt h.top
  have k : root K ≤ rho t := by
    by_contra! u
    have q : IsPrincipal (· + ·) (root K) := by
      rw [root,← fixed (by omega : 1 ≤ K+2)];exact isPrincipal_add_omega0_opow _
    exact w.not_ge ((Ordinary.principal_le u q).trans l)
  exact ⟨t,Power.test.mpr ⟨h.atom,k,v.trans_lt (bounded a)⟩,v,w⟩

theorem grow (h : Window K t.val.val) : ∃ u : GeneratedExpr, Window K u.val.val ∧
    rho u = rho t * ω ∧ liftY u.val.val = liftY t.val.val ++ [3] := by
  obtain ⟨u,a⟩ := atom_room h.1
  have k := (Power.test.mp h).2.1
  have e : IsPrincipal (· + ·) (J K) := by
    rw [J,entry_rank (by omega : 1 ≤ K+2),← OneY.PairPTO.epsilonAbove_fixed];exact isPrincipal_add_omega0_opow _
  have m : rho t * ω ≤ J K := Ordinary.principal_le (Power.test.mp h).2.2 e
  have v : rho t * ω < J K := m.lt_of_ne fun q => by
    have i : u = R5PointWeak.Seam.entry (K+2) := (typein_inj OmegaY.PTO.Before).mp (a.rank.trans q)
    have p := a.raw
    rw [i,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)] at p
    have d := congrArg List.getLast? p;simp [R5PointWeak.A] at d
  refine ⟨u,Power.test.mpr ⟨(atom_iff _).mpr ?_,?_,a.rank.trans_lt v⟩,a.rank,?_⟩
  · rw [a.rank];exact ⟨mul_pos (positive h.1.1) omega0_pos,cap_principal _ (positive h.1.1)⟩
  · rw [a.rank];exact k.trans (Ordinal.le_mul_left _ omega0_pos)
  have b := Power.lengthY (show EqualRank t.val.val (R5WEquality.iso t).val.val from
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso t).symm⟩) h
  rw [a.raw,liftY,liftY,List.take_append_of_le_length b,List.drop_append_of_le_length b,
    List.getElem?_append_left (by omega : 1 < t.val.val.length),List.map_append,List.append_assoc]
  simp [List.append_assoc]

theorem between {u v : List ℕ} (l : u < v) (b : v < u ++ [3]) :
    ∃ k z, v = u ++ k :: z ∧ k < 3 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (lt_irrefl _ l).elim
    | cons k z =>
      refine ⟨k,z,rfl,?_⟩
      change List.Lex (· < ·) (k :: z) [3] at b
      cases b with
      | rel h => exact h
      | cons h => cases h
  | cons i u ih =>
    cases v with
    | nil => cases l
    | cons j v =>
      have e : i = j := by
        rcases lt_trichotomy i j with a|a|a
        · exact (b.asymm (List.Lex.rel a)).elim
        · exact a
        exact (l.asymm (List.Lex.rel a)).elim
      subst j
      obtain ⟨k,z,r,w⟩ := ih (List.lex_cons_iff.mp l) (List.lex_cons_iff.mp b)
      exact ⟨k,z,by rw [r];rfl,w⟩

theorem first_block (a : Window K s.val.val) (l : root K ≤ wt 2 (board s)) :
    ∃ t : GeneratedExpr, Window K t.val.val ∧ rho t ≤ wt 2 (board s) ∧ wt 2 (board s) < rho t * ω ∧
      (s.val.val = liftY t.val.val ∨ ∃ z, s.val.val = liftY t.val.val ++ 2 :: z) := by
  obtain ⟨t,h,m,n⟩ := start a l
  refine ⟨t,h,m,n,?_⟩
  obtain ⟨u,d,b,v⟩ := grow h
  obtain ⟨y,r,e⟩ := Power.weak h
  obtain ⟨z,k,f⟩ := Power.weak d
  have i : liftY t.val.val ≤ s.val.val := by
    rw [← r,← le,e,← R5Series.core s,(slice a).rank]
    exact (isNormal_mul_right (pos K)).monotone ((isNormal_opow one_lt_omega0).monotone m)
  have j : s.val.val < liftY t.val.val ++ [3] := by
    rw [← v,← k,← less,f,b,← R5Series.core s,(slice a).rank]
    exact (isNormal_mul_right (pos K)).strictMono ((isNormal_opow one_lt_omega0).strictMono n)
  rcases i.eq_or_lt with q|q
  · exact .inl q.symm
  obtain ⟨o,w,g,p⟩ := between q j
  have no : o ∈ s.val.val.tail := by
    rw [g,List.tail_append_of_ne_nil (by simp [liftY])];simp
  have non : o ≠ 1 := fun e => a.1.2 (e ▸ no)
  obtain ⟨rest,g0,good⟩ := s.val.property.resolve_left a.1.1
  rw [g0,List.tail_cons] at no
  have := good _ no
  exact .inr ⟨w,by rw [g,show o = 2 by omega]⟩

def Detect (K : ℕ) (w : List ℕ) := [1,K+4,2,K+6] ≤ w ∧ 2 ∉ w.drop 3

instance (K : ℕ) (w : List ℕ) : Decidable (Detect K w) := by unfold Detect;infer_instance

theorem no_two (a : Window K t.val.val) : 2 ∉ (liftY t.val.val).drop 3 := by
  obtain ⟨_,v⟩ := Power.span a
  have u := (Power.header v).2
  have j : t.val.val[1]? = some (K+4) := by rw [← List.getElem?_take_of_lt (by decide : 1<2),u];rfl
  have no : 1 ∉ t.val.val.drop 2 := by
    rw [show (2:ℕ) = 1+1 by rfl,← List.drop_drop,List.drop_one (l:=t.val.val)]
    exact fun i => a.1.2 (List.mem_of_mem_drop i)
  rw [liftY,u,j]
  change 2 ∉ (K+6) :: List.map Nat.succ (t.val.val.drop 2)
  rw [List.mem_cons,List.mem_map];rintro (h|⟨o,i,h⟩)
  · omega
  exact no ((show o = 1 by omega) ▸ i)

theorem detect (a : Window K s.val.val) : Power.Image s.val.val ↔ Detect K s.val.val := by
  constructor
  · intro h
    refine ⟨(threshold a).mp ((image a).mp h).1,?_⟩
    obtain ⟨t,c,e⟩ := h
    rw [e];exact no_two c
  intro d
  obtain ⟨t,h,_,_,u⟩ := first_block a ((threshold a).mpr d.1)
  rcases u with e|⟨z,e⟩
  · exact ⟨t,by unfold Can Power.tag;rw [Power.tier h];exact h,e⟩
  have k := d.2
  have m : 3 ≤ (liftY t.val.val).length := by
    obtain ⟨_,v⟩ := Power.span h
    rw [liftY,(Power.header v).2];simp
  rw [e,List.drop_append_of_le_length m] at k
  exact (k (List.mem_append_right _ List.mem_cons_self)).elim

theorem global (s : GeneratedExpr) : Power.Image s.val.val ↔
    Power.Can s.val.val ∧ Detect (Power.tag s.val.val) s.val.val := by
  refine ⟨fun h => ?_,fun ⟨a,u⟩ => (detect a).mpr u⟩
  have w : Power.Can s.val.val := by
    obtain ⟨t,c,e⟩ := h
    have z := Power.sound (p:=(t.val.val,(R5WEquality.iso t).val.val))
      ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso t).symm⟩ c
    have q : Window (Power.tag t.val.val) s.val.val := by rw [e];exact z.2
    unfold Can Power.tag;rw [Power.tier q];exact q
  exact ⟨w,(detect w).mp h⟩

open R5Series.Figure (tierB)
open R5PointAnchor (code)
open BTBMS (Forest)
open TBMS.Native

theorem tier (a : WindowB K y) : tierB y.val.val = K := by
  obtain ⟨x,_,e,_⟩ := all a
  rw [tierB,e,code_place,R5PointAnchor.Move.transplant,Ord.node_eq]
  exact Program.ok_slot K

def RawClean (f : Forest) := (R4Validity.enc f).columns.head? = some .nil ∧
    .nil ∉ (R4Validity.enc f).columns.tail

instance (f : Forest) : Decidable (RawClean f) := by unfold RawClean;infer_instance

theorem clean : RawClean x.val.val ↔ Ordinary.Clean x := by
  rw [Ordinary.Clean,RawClean]
  change (code x).columns.head? = some .nil ∧ _ ↔ _
  refine and_congr ?_ Iff.rfl
  cases h : (code x).columns <;> simp

def DetectB (K : ℕ) (f : Forest) := RawClean f ∧ (stamp K).2 ≤ f ∧ f < (Figure.seed K 0).2 ∧
    (stamp K).2 ≤ unplace f ∧ RawClean (unplace f)

instance (K : ℕ) (f : Forest) : Decidable (DetectB K f) := by unfold DetectB;infer_instance

theorem testB : WindowB K y ↔ RawClean y.val.val ∧ (stamp K).2 ≤ y.val.val ∧
    y.val.val < (Figure.seed K 0).2 := by
  rw [clean,Figure.raw_seed,Ord.Vstart];rfl

theorem detectB (a : WindowB K y) : Power.ImageB y.val.val ↔ DetectB K y.val.val := by
  obtain ⟨x,_,_,e,_⟩ := all a
  obtain ⟨h,u,v⟩ := testB.mp a
  rw [imageB a e,DetectB,e,clean (x:=x),Ordinary.clean_iff]
  have r : (stamp K).2 ≤ x.val.val ↔ root K ≤ R x := by
    change (node (K+1)).val.val ≤ x.val.val ↔ _
    rw [← not_lt,← R5TriProbe.compare,not_lt,base_eq]
  rw [r]
  exact ⟨fun ⟨b,c⟩ => ⟨h,u,v,b,(pos K).trans_le b,c⟩,fun ⟨_,_,_,b,_,c⟩ => ⟨b,c⟩⟩

theorem globalB (y : Cut) : Power.ImageB y.val.val ↔ DetectB (tierB y.val.val) y.val.val := by
  constructor
  · intro h
    obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective y
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    have u := (global s).mp ((Power.image_iff e).mpr h)
    have w := (Power.window_iff e).mp u.1
    rw [tier w];exact (detectB w).mp h
  intro d
  exact (detectB (testB.mpr ⟨d.1,d.2.1,d.2.2.1⟩)).mpr d

end R5Global.Level
