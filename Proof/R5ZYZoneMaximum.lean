import R5ZYZoneMaterial
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem zone_strong (h : InZone w t) : Strong t ∧ Relative t := by
  obtain ⟨_,_,_,_,_,k⟩ := h;exact ⟨k.bound.1,k.bound.2.1⟩

theorem base_min (v : Strong s) : [1,2] < s.val := by
  obtain ⟨l,e⟩ := v.start
  have z := v.wide;rw [len,e] at z
  rw [e];cases l with
  | nil => contradiction
  | cons => exact List.Lex.cons (List.Lex.cons List.Lex.nil)

theorem no_cut (p : ∀ t, InZone w t → t.val ≤ [1,2]) :
    IsGreatest {v | UsedCut w v} [] := by
  refine ⟨.inl rfl,?_⟩
  rintro _ (rfl|⟨t,_,h,_⟩)
  · exact le_rfl
  exact ((p t h).not_gt (base_min (zone_strong h).1)).elim

theorem upper_cut (u : Strong s) (k : Letters s bs) (h : InZone w t)
    (g : Letters t cs) (p : t.val ≤ s.val) : above w cs ≤ above w bs := by
  apply above_mono
  obtain ⟨a,b⟩ := zone_strong h
  rcases p.eq_or_lt with e|e
  · obtain rfl := Subtype.ext e;exact ((letters_total u).unique g k).le
  exact le_of_lt (letters_strict a b u g k e)

theorem dominated (u : Strong s) (k : Letters s bs)
    (p : ∀ t, InZone w t → t.val ≤ s.val) :
    ∀ v, UsedCut w v → v ≤ above w bs := by
  rintro _ (rfl|⟨t,_,h,g,rfl⟩)
  · exact nil_low _
  exact upper_cut u k h g (p t h)

theorem maximum (p : Permitted w) :
    ∃ s cs, s.val = best w [1,2] ∧ Code s cs ∧ IsGreatest {v | UsedCut w v} (above w cs) := by
  obtain ⟨h,k⟩ := material_max p
  rcases h with h|⟨s,a,b⟩
  · exact ⟨(OmegaY.PTO.root 0).val,[],h.symm,.inl ⟨rfl,rfl⟩,
      no_cut (fun _ m => (k (.inr ⟨_,m,rfl⟩)).trans_eq h)⟩
  obtain ⟨u,q⟩ := zone_strong a
  obtain ⟨cs,f,_⟩ := letters_total u
  exact ⟨s,cs,b,.inr ⟨u,q,f⟩,.inr ⟨_,_,a,f,rfl⟩,
    fun _ => dominated u f (fun _ m => (k (.inr ⟨_,m,rfl⟩)).trans_eq b.symm) _⟩

def ActualCut (w : Word) (cs : Blocks) := cs = [] ∨
  ∃ z, Actual w z ∧ above w (LetterRun.entry z) = cs

theorem cuts (p : Permitted w) : {v | ActualCut w v} = {v | UsedCut w v} := by
  ext v
  change ActualCut w v ↔ UsedCut w v
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨z,m,rfl⟩
    obtain ⟨t,h,rfl⟩ := (actual_iff p).mp m
    exact ⟨_,_,h,actual_entry h,rfl⟩
  rintro ⟨t,cs,h,k,rfl⟩
  refine ⟨_,(actual_iff p).mpr ⟨_,h,rfl⟩,?_⟩
  rw [(letters_total (zone_strong h).1).unique k (actual_entry h)]

theorem maximum_actual (p : Permitted w) :
    ∃ s cs, s.val = best w [1,2] ∧ Code s cs ∧ IsGreatest {v | ActualCut w v} (above w cs) := by
  rw [cuts p];exact maximum p

def MaxTest (bs : Blocks) := ∀ ⦃left w right⦄, bs = left ++ w :: right →
  ∀ v, IsGreatest {u | ActualCut w u} v → v ≤ left

theorem max_test (p : ∀ w ∈ bs, Permitted w) (q : Sorted bs) : MaxTest bs ↔ Strict bs := by
  rw [strict_iff p,←test_iff q]
  constructor
  · rintro a left w right rfl s cs h k
    have u := p w (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_,_,_,_,m⟩ := maximum u
    exact (m.2 (.inr ⟨_,_,h,k,rfl⟩)).trans (a rfl _ (by rw [cuts u];exact m))
  rintro a left w right rfl v h
  rw [cuts (p w (List.mem_append_right _ List.mem_cons_self))] at h
  rcases h.1 with rfl|⟨_,_,k,g,rfl⟩
  · exact nil_low _
  exact a rfl k g

end R5ZYZone
