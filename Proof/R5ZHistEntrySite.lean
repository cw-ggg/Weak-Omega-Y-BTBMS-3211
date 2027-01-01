import R5ZHistEntryInput
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

/-- 第二项在公用根的两端。直接取实地址处的首列和最低回复。 -/
def Ends (E : Forest) : Prop := ∀ r S l, StackAt E r S → E.colAt r = some l →
    Public (S ++ [l]) S.length → ActualCap S.length l (Phys.body E r) ∧ Next S l (Phys.body E r).cols

/-- 仅处理以一裸开头的附高，内列不回用宿主以前的名字。 -/
def Plain (E : Forest) : Prop := ∀ r S l, StackAt E r S → E.colAt r = some l →
    ∀ p F, (p,F) ∈ l → F.cols.head? = some [(S.length,Tree.empty)] →
      ∀ B c H, Place (S.length+1) F B c H → ∀ q G, (q,G) ∈ c → S.length ≤ q

theorem nestedAt (path : Roads E) (plain : Plain E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Nested (A.length+1) (Phys.body E o) := by
  rw [show A.length+1=(A ++ [b]).length by simp]
  rintro P a H v ⟨p,F⟩ m
  obtain ⟨y,f,g,_⟩ := actual_place st get (List.prefix_refl _) v
  rw [← List.length_append]
  exact ⟨inner_frame path.2.1 f g m,fun e => letter_lower _ _ (plain _ _ _ f g _ _ m e) 0⟩

theorem segmentSmall (l : x ≤ z) (T : Stack) :
    PhysBT.body z (T.takeWhile (PhysBT.below x)) = PhysBT.body z T := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    rw [PhysBT.body,List.takeWhile_cons]
    split
    · rw [List.takeWhile_cons,PhysBT.body,List.takeWhile_cons]
      split
      · exact congrArg (fun U => forest (a::U)) (Tree.node.inj ih)
      rfl
    rename_i off
    have y : ¬ PhysBT.below z a = true := by
      cases a with
      | nil => simp [PhysBT.below]
      | cons p a => simp only [PhysBT.below,decide_eq_true_eq] at off ⊢;omega
    rw [PhysBT.body,List.takeWhile_cons,if_neg y];rfl

theorem cutSegment (e : R.takeWhile (PhysBT.below x) = P ++ c::T) :
    ∃ U, R = P ++ c::U ∧ T = U.takeWhile (PhysBT.below x) := by
  induction P generalizing R with
  | nil =>
    cases R with
    | nil => contradiction
    | cons a R =>
      rw [List.takeWhile_cons] at e
      split at e
      · obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact ⟨_,rfl,rfl⟩
      contradiction
  | cons a P ih =>
    cases R with
    | nil => contradiction
    | cons b R =>
      rw [List.takeWhile_cons] at e
      split at e
      · obtain ⟨rfl,h⟩ := List.cons.inj e
        obtain ⟨U,rfl,y⟩ := ih h;exact ⟨U,rfl,y⟩
      contradiction

theorem atSite (st : StackAt E o A) (get : E.colAt o = some b)
    (e : (Phys.body E o).cols = P ++ c::T) :
    ∃ r, StackAt E r (A ++ [b] ++ P) ∧ E.colAt r = some c ∧
      Phys.body E r = PhysBT.body (A ++ [b] ++ P).length T := by
  have eq : stays A.length = PhysBT.below A.length := by
    funext a;cases a with
    | nil => rfl
    | cons a R => cases a;rfl
  rw [Phys.body,segment,← st.len,eq,Tree.cols] at e
  obtain ⟨U,u,rfl⟩ := cutSegment e
  obtain ⟨r,y,g,_,f⟩ := follow_place st get u
  exact ⟨_,y,g,by rw [segmentSmall (by simp),List.length_append,f]⟩

theorem trimCap (cap : ActualCap x b (PhysBT.body x T)) : ActualCap x b (forest T) := by
  intro i mark c h
  change T.head? = some c at h
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp h
  by_cases y : paysFirst c x
  · exact cap i mark _ (by rw [PhysBT.body,List.takeWhile_cons,if_pos (payBelow y)];rfl)
  cases c with
  | nil => exact nil_le_list _
  | cons a c =>
    have l : a.1 ≠ x := fun t => y (congrArg some t)
    rw [firstBill,priceRow,List.map_cons,List.takeWhile_cons,if_neg (by simp [l])]
    exact nil_le_list _

theorem trimNext (m : Next A c (PhysBT.body A.length T).cols) : Next A c T := by
  intro a u y
  obtain ⟨r,U,h,l⟩ := m _ u y
  obtain ⟨V,v⟩ := show (PhysBT.body A.length T).cols <+: T from List.takeWhile_prefix _
  rw [h,List.cons_append] at v;exact ⟨r,_,v.symm,l⟩

theorem sealSites (h : ∀ P c T, R = P ++ c::T → Slots (A ++ P) c ∧ Next (A ++ P) c T) :
    Sealed A (forest R) := by
  induction R generalizing A with
  | nil => exact seal_empty _
  | cons c R ih =>
    have e := h [] c R rfl
    rw [List.append_nil] at e
    refine seal_cons.mpr ⟨e.1,e.2,ih ?_⟩
    intro P a T y
    rw [List.append_assoc];exact h (c::P) a T (by rw [y];rfl)

theorem siteEntry (path : Roads E) (sorted : Ordered E) (sib : SameFather E) (after : AfterFirst E)
    (st : StackAt E o A) (get : E.colAt o = some b) (pub : Public (A ++ [b]) A.length)
    (slots : ∀ r S l, StackAt E r S → E.colAt r = some l → Slots S l) (ends : Ends E) (plain : Plain E)
    (inner : Interior (A.length+1) (Phys.body E o))
    (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    InitialAt A b (Phys.body E o) := by
  obtain ⟨cap,low⟩ := ends _ _ _ st get pub
  apply entry path sorted sib after st get pub _ cap _ (nestedAt path plain st get) inner surface
  · refine seal_cons.mpr ⟨slots _ _ _ st get,low,sealSites ?_⟩
    intro P c T e
    obtain ⟨r,y,g,f⟩ := atSite st get e
    refine ⟨slots _ _ _ y g,fun a u m => ?_⟩
    have n := (ends _ _ _ y g u).2
    rw [f] at n;exact trimNext n a u m
  intro P c T e u
  obtain ⟨r,y,g,f⟩ := atSite st get e
  have n := (ends _ _ _ y g u).1
  rw [f] at n;exact trimCap n
end R5Z.HistEntry
